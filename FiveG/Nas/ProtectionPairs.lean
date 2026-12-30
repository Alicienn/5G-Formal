import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.SecurityContexts
import FiveG.Nas.ContextTransfer
import FiveG.Nas.SecureExchange
import FiveG.Nas.NasCount
import FiveG.Nas.IntegrityChecking
import FiveG.Nas.Ciphering

/-! The pairs of rules of NAS security (24.501 4.4) that meet, or never meet. -/
namespace FiveG.Nas

theorem deletesKsiForInvalidKausf_or_registrationUses5gContext : Apart deletesKsiForInvalidKausf registrationUses5gContext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem partialReplacesCurrent_or_recordsTakeNewContext : Apart partialReplacesCurrent recordsTakeNewContext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem partialReplacesCurrent_or_nativeReplacesMapped : Apart partialReplacesCurrent nativeReplacesMapped := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfDropsPreviousCurrent_or_nativeReplacesMapped : Apart amfDropsPreviousCurrent nativeReplacesMapped := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem recordsTakeNewContext_or_nativeReplacesMapped : Apart recordsTakeNewContext nativeReplacesMapped := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullContextNotStored_or_storesWhenDeregistered : Apart nullContextNotStored storesWhenDeregistered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def nullContextNotStored_with_storesBothOnlyTogether : Agree nullContextNotStored storesBothOnlyTogether := ⟨{ facts := [(currentIsNullEmergency, true), (bothAccessCapable, true), (samePlmnOverBoth, true), (changeOverBoth, false)], deed := storesBothValid, done := false }, by decide +kernel⟩

theorem storesWhenDeregistered_or_storesBothOnlyTogether : Apart storesWhenDeregistered storesBothOnlyTogether := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mappedKeepsNative_or_mappedSparesNative : Apart mappedKeepsNative mappedSparesNative := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem newMappedReplacesMapped_or_mappedCountsZero : Apart newMappedReplacesMapped mappedCountsZero := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem marksStoredInvalid_or_storesOnlyWhenDeregistered : Apart marksStoredInvalid storesOnlyWhenDeregistered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfMapsFromEps_or_amfNullForEmergency : Apart amfMapsFromEps amfNullForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfMapsFromEps_or_integrityCoversContainerFromS1 : Apart amfMapsFromEps integrityCoversContainerFromS1 := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfMapsFromEps_or_countsAfterS1Container : Apart amfMapsFromEps countsAfterS1Container := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfNullForEmergency_or_integrityCoversContainerFromS1 : Apart amfNullForEmergency integrityCoversContainerFromS1 := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfNullForEmergency_or_countsAfterS1Container : Apart amfNullForEmergency countsAfterS1Container := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueMapsFromEps_or_ueRejectsBadMapping : Apart ueMapsFromEps ueRejectsBadMapping := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueMapsFromEps_or_ueNullForEmergency : Apart ueMapsFromEps ueNullForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueRejectsBadMapping_or_ueNullForEmergency : Apart ueRejectsBadMapping ueNullForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem targetMayDerive_or_targetFillsContainer : Apart targetMayDerive targetFillsContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem targetMayDerive_or_newKamfZeroesCounts : Apart targetMayDerive newKamfZeroesCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem targetMayDerive_or_integrityCoversContainerAtHandover : Apart targetMayDerive integrityCoversContainerAtHandover := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem targetFillsContainer_or_newKamfZeroesCounts : Apart targetFillsContainer newKamfZeroesCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem targetFillsContainer_or_integrityCoversContainerAtHandover : Apart targetFillsContainer integrityCoversContainerAtHandover := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem newKamfZeroesCounts_or_integrityCoversContainerAtHandover : Apart newKamfZeroesCounts integrityCoversContainerAtHandover := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueDerivesAtHandover_or_ueRejectsBadHandover : Apart ueDerivesAtHandover ueRejectsBadHandover := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem activatesForNon3gpp_or_mayReactivateNative : Apart activatesForNon3gpp mayReactivateNative := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem activatesForNon3gpp_or_zeroesNon3gppCounts : Apart activatesForNon3gpp zeroesNon3gppCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem activatesForNon3gpp_or_keepsNon3gppCounts : Apart activatesForNon3gpp keepsNon3gppCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayReactivateNative_or_zeroesNon3gppCounts : Apart mayReactivateNative zeroesNon3gppCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayReactivateNative_or_keepsNon3gppCounts : Apart mayReactivateNative keepsNon3gppCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem zeroesNon3gppCounts_or_keepsNon3gppCounts : Apart zeroesNon3gppCounts keepsNon3gppCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem commandsOtherAccess_or_zeroesConnectedNon3gpp : Apart commandsOtherAccess zeroesConnectedNon3gpp := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem commandsOtherAccess_or_keepsConnectedNon3gppCounts : Apart commandsOtherAccess keepsConnectedNon3gppCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem zeroesConnectedNon3gpp_or_keepsConnectedNon3gppCounts : Apart zeroesConnectedNon3gpp keepsConnectedNon3gppCounts := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueMapsToEps_or_ueRejectsBadEpsCount : Apart ueMapsToEps ueRejectsBadEpsCount := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueProtectsAll_or_ueCiphersAll : Apart ueProtectsAll ueCiphersAll := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def ueProtectsAll_with_reauthenticationProtected : Agree ueProtectsAll reauthenticationProtected := ⟨{ facts := [(contextInUse, true), (inReauthentication, true), (holdsCurrent, true), (messageIs securityCompleteName, false)], deed := protects withCurrentContext, done := true }, by decide +kernel⟩

def ueProtectsAll_with_currentUntilCommand : Agree ueProtectsAll currentUntilCommand := ⟨{ facts := [(contextInUse, true), (newContextWaiting, true), (holdsCurrent, true), (messageIs securityCompleteName, false), (messageIs securityCommandName, false)], deed := protects withCurrentContext, done := true }, by decide +kernel⟩

theorem ueProtectsAll_or_sendsSequenceNumber : Apart ueProtectsAll sendsSequenceNumber := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueProtectsAll_or_integrityCoversMessage : Apart ueProtectsAll integrityCoversMessage := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueProtectsAll_or_keyStreamOfOthers : Apart ueProtectsAll keyStreamOfOthers := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueProtectsAll_or_headerWhateverAlgorithm : Apart ueProtectsAll headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueProtectsAll_or_ciphersBeforeMac : Apart ueProtectsAll ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueProtectsAll_or_noProtectionOf5gsmAlone : Apart ueProtectsAll noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueProtectsAll_or_ciphersPlainPart : Apart ueProtectsAll ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProtectsAll_or_amfCiphersAll : Apart amfProtectsAll amfCiphersAll := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def amfProtectsAll_with_reauthenticationProtected : Agree amfProtectsAll reauthenticationProtected := ⟨{ facts := [(secureExchange, true), (inReauthentication, true), (holdsCurrent, true), (messageIs securityCommandName, false)], deed := protects withCurrentContext, done := true }, by decide +kernel⟩

def amfProtectsAll_with_currentUntilCommand : Agree amfProtectsAll currentUntilCommand := ⟨{ facts := [(secureExchange, true), (newContextWaiting, true), (holdsCurrent, true), (messageIs securityCommandName, false), (messageIs securityCompleteName, false)], deed := protects withCurrentContext, done := true }, by decide +kernel⟩

theorem amfProtectsAll_or_sendsSequenceNumber : Apart amfProtectsAll sendsSequenceNumber := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProtectsAll_or_integrityCoversMessage : Apart amfProtectsAll integrityCoversMessage := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProtectsAll_or_keyStreamOfOthers : Apart amfProtectsAll keyStreamOfOthers := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProtectsAll_or_headerWhateverAlgorithm : Apart amfProtectsAll headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProtectsAll_or_ciphersBeforeMac : Apart amfProtectsAll ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProtectsAll_or_noProtectionOf5gsmAlone : Apart amfProtectsAll noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProtectsAll_or_ciphersPlainPart : Apart amfProtectsAll ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def ueCiphersAll_with_reauthenticationProtected : Agree ueCiphersAll reauthenticationProtected := ⟨{ facts := [(secureExchange, true), (inReauthentication, true), (holdsCurrent, true), (allowedUnciphered, false), (messageIs securityCompleteName, false)], deed := protects cipheringCurrent, done := true }, by decide +kernel⟩

theorem ueCiphersAll_or_currentUntilCommand : Apart ueCiphersAll currentUntilCommand := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueCiphersAll_or_sendsSequenceNumber : Apart ueCiphersAll sendsSequenceNumber := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueCiphersAll_or_integrityCoversMessage : Apart ueCiphersAll integrityCoversMessage := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueCiphersAll_or_keyStreamOfOthers : Apart ueCiphersAll keyStreamOfOthers := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueCiphersAll_or_headerWhateverAlgorithm : Apart ueCiphersAll headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueCiphersAll_or_ciphersBeforeMac : Apart ueCiphersAll ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueCiphersAll_or_noProtectionOf5gsmAlone : Apart ueCiphersAll noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueCiphersAll_or_ciphersPlainPart : Apart ueCiphersAll ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def amfCiphersAll_with_reauthenticationProtected : Agree amfCiphersAll reauthenticationProtected := ⟨{ facts := [(secureExchange, true), (inReauthentication, true), (holdsCurrent, true), (messageIs securityCommandName, false)], deed := protects cipheringCurrent, done := true }, by decide +kernel⟩

theorem amfCiphersAll_or_currentUntilCommand : Apart amfCiphersAll currentUntilCommand := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfCiphersAll_or_sendsSequenceNumber : Apart amfCiphersAll sendsSequenceNumber := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfCiphersAll_or_integrityCoversMessage : Apart amfCiphersAll integrityCoversMessage := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfCiphersAll_or_keyStreamOfOthers : Apart amfCiphersAll keyStreamOfOthers := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfCiphersAll_or_headerWhateverAlgorithm : Apart amfCiphersAll headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfCiphersAll_or_ciphersBeforeMac : Apart amfCiphersAll ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfCiphersAll_or_noProtectionOf5gsmAlone : Apart amfCiphersAll noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfCiphersAll_or_ciphersPlainPart : Apart amfCiphersAll ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def reauthenticationProtected_with_currentUntilCommand : Agree reauthenticationProtected currentUntilCommand := ⟨{ facts := [(inReauthentication, true), (holdsCurrent, true), (newContextWaiting, true), (messageIs securityCommandName, false), (messageIs securityCompleteName, false)], deed := protects withCurrentContext, done := true }, by decide +kernel⟩

theorem reauthenticationProtected_or_sendsSequenceNumber : Apart reauthenticationProtected sendsSequenceNumber := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem reauthenticationProtected_or_integrityCoversMessage : Apart reauthenticationProtected integrityCoversMessage := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem reauthenticationProtected_or_keyStreamOfOthers : Apart reauthenticationProtected keyStreamOfOthers := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem reauthenticationProtected_or_headerWhateverAlgorithm : Apart reauthenticationProtected headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem reauthenticationProtected_or_ciphersBeforeMac : Apart reauthenticationProtected ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem reauthenticationProtected_or_noProtectionOf5gsmAlone : Apart reauthenticationProtected noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem reauthenticationProtected_or_ciphersPlainPart : Apart reauthenticationProtected ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem currentUntilCommand_or_sendsSequenceNumber : Apart currentUntilCommand sendsSequenceNumber := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem currentUntilCommand_or_integrityCoversMessage : Apart currentUntilCommand integrityCoversMessage := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem currentUntilCommand_or_keyStreamOfOthers : Apart currentUntilCommand keyStreamOfOthers := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem currentUntilCommand_or_headerWhateverAlgorithm : Apart currentUntilCommand headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem currentUntilCommand_or_ciphersBeforeMac : Apart currentUntilCommand ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem currentUntilCommand_or_noProtectionOf5gsmAlone : Apart currentUntilCommand noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem currentUntilCommand_or_ciphersPlainPart : Apart currentUntilCommand ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem idleRequestWithNative_or_initialWithCurrent : Apart idleRequestWithNative initialWithCurrent := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem idleRequestWithNative_or_keyStreamOfInitial : Apart idleRequestWithNative keyStreamOfInitial := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem idleRequestWithNative_or_initialAsIn446 : Apart idleRequestWithNative initialAsIn446 := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem idleRequestWithNative_or_cleartextWithoutContext : Apart idleRequestWithNative cleartextWithoutContext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem idleRequestWithNative_or_containerCarriesNonCleartext : Apart idleRequestWithNative containerCarriesNonCleartext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem idleRequestWithNative_or_noContainerWithoutNeed : Apart idleRequestWithNative noContainerWithoutNeed := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem idleRequestWithNative_or_headerWithContainer : Apart idleRequestWithNative headerWithContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem initialWithCurrent_or_keyStreamOfInitial : Apart initialWithCurrent keyStreamOfInitial := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def initialWithCurrent_with_initialAsIn446 : Agree initialWithCurrent initialAsIn446 := ⟨{ facts := [(hasValidContext, true), (fromS1Idle, false)], deed := handlesAsIn "4.4.6", done := true }, by decide +kernel⟩

theorem initialWithCurrent_or_cleartextWithoutContext : Apart initialWithCurrent cleartextWithoutContext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem initialWithCurrent_or_containerCarriesNonCleartext : Apart initialWithCurrent containerCarriesNonCleartext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem initialWithCurrent_or_noContainerWithoutNeed : Apart initialWithCurrent noContainerWithoutNeed := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem initialWithCurrent_or_headerWithContainer : Apart initialWithCurrent headerWithContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfChecksInitial_or_amfResecuresFromS1 : Apart amfChecksInitial amfResecuresFromS1 := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfChecksInitial_or_amfMayResecure : Apart amfChecksInitial amfMayResecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfChecksInitial_or_amfAnswersUnprotected : Apart amfChecksInitial amfAnswersUnprotected := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfChecksInitial_or_amfOpensContainer : Apart amfChecksInitial amfOpensContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfResecuresFromS1_or_amfMayResecure : Apart amfResecuresFromS1 amfMayResecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfResecuresFromS1_or_amfAnswersUnprotected : Apart amfResecuresFromS1 amfAnswersUnprotected := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfResecuresFromS1_or_amfOpensContainer : Apart amfResecuresFromS1 amfOpensContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfMayResecure_or_amfAnswersUnprotected : Apart amfMayResecure amfAnswersUnprotected := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfMayResecure_or_amfOpensContainer : Apart amfMayResecure amfOpensContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfAnswersUnprotected_or_amfOpensContainer : Apart amfAnswersUnprotected amfOpensContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem integrityCoversContainerFromS1_or_countsAfterS1Container : Apart integrityCoversContainerFromS1 countsAfterS1Container := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem sendsSequenceNumber_or_integrityCoversMessage : Apart sendsSequenceNumber integrityCoversMessage := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem sendsSequenceNumber_or_keyStreamOfOthers : Apart sendsSequenceNumber keyStreamOfOthers := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem sendsSequenceNumber_or_headerWhateverAlgorithm : Apart sendsSequenceNumber headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem sendsSequenceNumber_or_ciphersBeforeMac : Apart sendsSequenceNumber ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem sendsSequenceNumber_or_noProtectionOf5gsmAlone : Apart sendsSequenceNumber noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem sendsSequenceNumber_or_ciphersPlainPart : Apart sendsSequenceNumber ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem integrityCoversMessage_or_keyStreamOfOthers : Apart integrityCoversMessage keyStreamOfOthers := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem integrityCoversMessage_or_headerWhateverAlgorithm : Apart integrityCoversMessage headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem integrityCoversMessage_or_ciphersBeforeMac : Apart integrityCoversMessage ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem integrityCoversMessage_or_noProtectionOf5gsmAlone : Apart integrityCoversMessage noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem integrityCoversMessage_or_ciphersPlainPart : Apart integrityCoversMessage ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfOthers_or_headerWhateverAlgorithm : Apart keyStreamOfOthers headerWhateverAlgorithm := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfOthers_or_ciphersBeforeMac : Apart keyStreamOfOthers ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfOthers_or_noProtectionOf5gsmAlone : Apart keyStreamOfOthers noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfOthers_or_ciphersPlainPart : Apart keyStreamOfOthers ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfInitial_or_initialAsIn446 : Apart keyStreamOfInitial initialAsIn446 := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfInitial_or_cleartextWithoutContext : Apart keyStreamOfInitial cleartextWithoutContext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfInitial_or_containerCarriesNonCleartext : Apart keyStreamOfInitial containerCarriesNonCleartext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfInitial_or_noContainerWithoutNeed : Apart keyStreamOfInitial noContainerWithoutNeed := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keyStreamOfInitial_or_headerWithContainer : Apart keyStreamOfInitial headerWithContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem countsEachSent_or_noCountAfterRrcFailure : Apart countsEachSent noCountAfterRrcFailure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_estimatesFromSequence : Apart replayAsIn estimatesFromSequence := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_mayEstimateLower : Apart replayAsIn mayEstimateLower := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_estimatesHigherOtherwise : Apart replayAsIn estimatesHigherOtherwise := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_acceptsCountOnce : Apart replayAsIn acceptsCountOnce := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_updatesAfterCheck : Apart replayAsIn updatesAfterCheck := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_nullCountsAsProtection : Apart replayAsIn nullCountsAsProtection := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_ueWaitsForSecurity : Apart replayAsIn ueWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_amfWaitsForSecurity : Apart replayAsIn amfWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_amfProcessesDespiteMac : Apart replayAsIn amfProcessesDespiteMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_onlyCheckedOnceSecure : Apart replayAsIn onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_discardsFailedOnceSecure : Apart replayAsIn discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_failedCommandAsIn : Apart replayAsIn failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_authenticatesFailedRegistration : Apart replayAsIn authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_emergencyRegistrationAsIn : Apart replayAsIn emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_mayMapFailedUpdate : Apart replayAsIn mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_authenticatesFailedUpdate : Apart replayAsIn authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_securesFailedUpdate : Apart replayAsIn securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_shouldAuthenticateDeregistration : Apart replayAsIn shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_mayIgnoreDeregistration : Apart replayAsIn mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_rejectsFailedService : Apart replayAsIn rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_maySkipAuthenticationForEmergency : Apart replayAsIn maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem replayAsIn_or_discardsUnciphered : Apart replayAsIn discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_mayEstimateLower : Apart estimatesFromSequence mayEstimateLower := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_estimatesHigherOtherwise : Apart estimatesFromSequence estimatesHigherOtherwise := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_acceptsCountOnce : Apart estimatesFromSequence acceptsCountOnce := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_updatesAfterCheck : Apart estimatesFromSequence updatesAfterCheck := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_nullCountsAsProtection : Apart estimatesFromSequence nullCountsAsProtection := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_ueWaitsForSecurity : Apart estimatesFromSequence ueWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_amfWaitsForSecurity : Apart estimatesFromSequence amfWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_amfProcessesDespiteMac : Apart estimatesFromSequence amfProcessesDespiteMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_onlyCheckedOnceSecure : Apart estimatesFromSequence onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_discardsFailedOnceSecure : Apart estimatesFromSequence discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_failedCommandAsIn : Apart estimatesFromSequence failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_authenticatesFailedRegistration : Apart estimatesFromSequence authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_emergencyRegistrationAsIn : Apart estimatesFromSequence emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_mayMapFailedUpdate : Apart estimatesFromSequence mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_authenticatesFailedUpdate : Apart estimatesFromSequence authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_securesFailedUpdate : Apart estimatesFromSequence securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_shouldAuthenticateDeregistration : Apart estimatesFromSequence shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_mayIgnoreDeregistration : Apart estimatesFromSequence mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_rejectsFailedService : Apart estimatesFromSequence rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_maySkipAuthenticationForEmergency : Apart estimatesFromSequence maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesFromSequence_or_discardsUnciphered : Apart estimatesFromSequence discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_estimatesHigherOtherwise : Apart mayEstimateLower estimatesHigherOtherwise := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_acceptsCountOnce : Apart mayEstimateLower acceptsCountOnce := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_updatesAfterCheck : Apart mayEstimateLower updatesAfterCheck := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_nullCountsAsProtection : Apart mayEstimateLower nullCountsAsProtection := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_ueWaitsForSecurity : Apart mayEstimateLower ueWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_amfWaitsForSecurity : Apart mayEstimateLower amfWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_amfProcessesDespiteMac : Apart mayEstimateLower amfProcessesDespiteMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_onlyCheckedOnceSecure : Apart mayEstimateLower onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_discardsFailedOnceSecure : Apart mayEstimateLower discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_failedCommandAsIn : Apart mayEstimateLower failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_authenticatesFailedRegistration : Apart mayEstimateLower authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_emergencyRegistrationAsIn : Apart mayEstimateLower emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_mayMapFailedUpdate : Apart mayEstimateLower mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_authenticatesFailedUpdate : Apart mayEstimateLower authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_securesFailedUpdate : Apart mayEstimateLower securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_shouldAuthenticateDeregistration : Apart mayEstimateLower shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_mayIgnoreDeregistration : Apart mayEstimateLower mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_rejectsFailedService : Apart mayEstimateLower rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_maySkipAuthenticationForEmergency : Apart mayEstimateLower maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayEstimateLower_or_discardsUnciphered : Apart mayEstimateLower discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_acceptsCountOnce : Apart estimatesHigherOtherwise acceptsCountOnce := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_updatesAfterCheck : Apart estimatesHigherOtherwise updatesAfterCheck := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_nullCountsAsProtection : Apart estimatesHigherOtherwise nullCountsAsProtection := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_ueWaitsForSecurity : Apart estimatesHigherOtherwise ueWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_amfWaitsForSecurity : Apart estimatesHigherOtherwise amfWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_amfProcessesDespiteMac : Apart estimatesHigherOtherwise amfProcessesDespiteMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_onlyCheckedOnceSecure : Apart estimatesHigherOtherwise onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_discardsFailedOnceSecure : Apart estimatesHigherOtherwise discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_failedCommandAsIn : Apart estimatesHigherOtherwise failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_authenticatesFailedRegistration : Apart estimatesHigherOtherwise authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_emergencyRegistrationAsIn : Apart estimatesHigherOtherwise emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_mayMapFailedUpdate : Apart estimatesHigherOtherwise mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_authenticatesFailedUpdate : Apart estimatesHigherOtherwise authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_securesFailedUpdate : Apart estimatesHigherOtherwise securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_shouldAuthenticateDeregistration : Apart estimatesHigherOtherwise shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_mayIgnoreDeregistration : Apart estimatesHigherOtherwise mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_rejectsFailedService : Apart estimatesHigherOtherwise rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_maySkipAuthenticationForEmergency : Apart estimatesHigherOtherwise maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem estimatesHigherOtherwise_or_discardsUnciphered : Apart estimatesHigherOtherwise discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_updatesAfterCheck : Apart acceptsCountOnce updatesAfterCheck := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_nullCountsAsProtection : Apart acceptsCountOnce nullCountsAsProtection := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_ueWaitsForSecurity : Apart acceptsCountOnce ueWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_amfWaitsForSecurity : Apart acceptsCountOnce amfWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_amfProcessesDespiteMac : Apart acceptsCountOnce amfProcessesDespiteMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_onlyCheckedOnceSecure : Apart acceptsCountOnce onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_discardsFailedOnceSecure : Apart acceptsCountOnce discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_failedCommandAsIn : Apart acceptsCountOnce failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_authenticatesFailedRegistration : Apart acceptsCountOnce authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_emergencyRegistrationAsIn : Apart acceptsCountOnce emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_mayMapFailedUpdate : Apart acceptsCountOnce mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_authenticatesFailedUpdate : Apart acceptsCountOnce authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_securesFailedUpdate : Apart acceptsCountOnce securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_shouldAuthenticateDeregistration : Apart acceptsCountOnce shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_mayIgnoreDeregistration : Apart acceptsCountOnce mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_rejectsFailedService : Apart acceptsCountOnce rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_maySkipAuthenticationForEmergency : Apart acceptsCountOnce maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem acceptsCountOnce_or_discardsUnciphered : Apart acceptsCountOnce discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_nullCountsAsProtection : Apart updatesAfterCheck nullCountsAsProtection := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_ueWaitsForSecurity : Apart updatesAfterCheck ueWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_amfWaitsForSecurity : Apart updatesAfterCheck amfWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_amfProcessesDespiteMac : Apart updatesAfterCheck amfProcessesDespiteMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_onlyCheckedOnceSecure : Apart updatesAfterCheck onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_discardsFailedOnceSecure : Apart updatesAfterCheck discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_failedCommandAsIn : Apart updatesAfterCheck failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_authenticatesFailedRegistration : Apart updatesAfterCheck authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_emergencyRegistrationAsIn : Apart updatesAfterCheck emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_mayMapFailedUpdate : Apart updatesAfterCheck mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_authenticatesFailedUpdate : Apart updatesAfterCheck authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_securesFailedUpdate : Apart updatesAfterCheck securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_shouldAuthenticateDeregistration : Apart updatesAfterCheck shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_mayIgnoreDeregistration : Apart updatesAfterCheck mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_rejectsFailedService : Apart updatesAfterCheck rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_maySkipAuthenticationForEmergency : Apart updatesAfterCheck maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem updatesAfterCheck_or_discardsUnciphered : Apart updatesAfterCheck discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesNearWrap_or_activatesOrAuthenticatesNearWrap : Apart authenticatesNearWrap activatesOrAuthenticatesNearWrap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem releasesAtWrap_or_doesNotSendAtWrap : Apart releasesAtWrap doesNotSendAtWrap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem releasesAtWrap_or_deletesKsiAtWrap : Apart releasesAtWrap deletesKsiAtWrap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem releasesAtWrap_or_wrapsWithNullIntegrity : Apart releasesAtWrap wrapsWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem releasesAtWrap_or_amfCalmWithNullIntegrity : Apart releasesAtWrap amfCalmWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem releasesAtWrap_or_ueCalmWithNullIntegrity : Apart releasesAtWrap ueCalmWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem doesNotSendAtWrap_or_deletesKsiAtWrap : Apart doesNotSendAtWrap deletesKsiAtWrap := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem doesNotSendAtWrap_or_wrapsWithNullIntegrity : Apart doesNotSendAtWrap wrapsWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem doesNotSendAtWrap_or_amfCalmWithNullIntegrity : Apart doesNotSendAtWrap amfCalmWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem doesNotSendAtWrap_or_ueCalmWithNullIntegrity : Apart doesNotSendAtWrap ueCalmWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem deletesKsiAtWrap_or_wrapsWithNullIntegrity : Apart deletesKsiAtWrap wrapsWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem deletesKsiAtWrap_or_ueCalmWithNullIntegrity : Apart deletesKsiAtWrap ueCalmWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem wrapsWithNullIntegrity_or_amfCalmWithNullIntegrity : Apart wrapsWithNullIntegrity amfCalmWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem wrapsWithNullIntegrity_or_ueCalmWithNullIntegrity : Apart wrapsWithNullIntegrity ueCalmWithNullIntegrity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem headerWhateverAlgorithm_or_ciphersBeforeMac : Apart headerWhateverAlgorithm ciphersBeforeMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem headerWhateverAlgorithm_or_noProtectionOf5gsmAlone : Apart headerWhateverAlgorithm noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem headerWhateverAlgorithm_or_ciphersPlainPart : Apart headerWhateverAlgorithm ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ciphersBeforeMac_or_noProtectionOf5gsmAlone : Apart ciphersBeforeMac noProtectionOf5gsmAlone := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ciphersBeforeMac_or_ciphersPlainPart : Apart ciphersBeforeMac ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem noProtectionOf5gsmAlone_or_ciphersPlainPart : Apart noProtectionOf5gsmAlone ciphersPlainPart := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_ueWaitsForSecurity : Apart nullCountsAsProtection ueWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_amfWaitsForSecurity : Apart nullCountsAsProtection amfWaitsForSecurity := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_amfProcessesDespiteMac : Apart nullCountsAsProtection amfProcessesDespiteMac := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_onlyCheckedOnceSecure : Apart nullCountsAsProtection onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_discardsFailedOnceSecure : Apart nullCountsAsProtection discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_failedCommandAsIn : Apart nullCountsAsProtection failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_authenticatesFailedRegistration : Apart nullCountsAsProtection authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_emergencyRegistrationAsIn : Apart nullCountsAsProtection emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_mayMapFailedUpdate : Apart nullCountsAsProtection mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_authenticatesFailedUpdate : Apart nullCountsAsProtection authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_securesFailedUpdate : Apart nullCountsAsProtection securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_shouldAuthenticateDeregistration : Apart nullCountsAsProtection shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_mayIgnoreDeregistration : Apart nullCountsAsProtection mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_rejectsFailedService : Apart nullCountsAsProtection rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_maySkipAuthenticationForEmergency : Apart nullCountsAsProtection maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullCountsAsProtection_or_discardsUnciphered : Apart nullCountsAsProtection discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueWaitsForSecurity_or_onlyCheckedOnceSecure : Apart ueWaitsForSecurity onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueWaitsForSecurity_or_discardsFailedOnceSecure : Apart ueWaitsForSecurity discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueWaitsForSecurity_or_failedCommandAsIn : Apart ueWaitsForSecurity failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem ueWaitsForSecurity_or_discardsUnciphered : Apart ueWaitsForSecurity discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

/-- Before the secure exchange of NAS messages, 4.4.4.3 lets the AMF process none but seven kinds of messages, and asks it, once a current context exists, to process nine, among them SERVICE REQUEST and CONTROL PLANE SERVICE REQUEST: for these two, both cannot be respected. -/
def amfWaitsForSecurity_against_amfProcessesDespiteMac : Clash amfWaitsForSecurity amfProcessesDespiteMac where
  situation := { facts := [(holdsCurrent, true), (messageIs serviceRequestName, true), (secureExchange, false), (messageIs registrationRequestName, false), (messageIs identityResponseForSuci, false), (messageIs authenticationResponseName, false), (messageIs authenticationFailureName, false), (messageIs securityRejectName, false), (messageIs deregistrationRequestKind, false), (messageIs deregistrationAcceptKind, false)], deed := processesMessage, done := true }
  meet := by decide +kernel
  never := fun x _ _ => by simp_all

theorem amfWaitsForSecurity_or_onlyCheckedOnceSecure : Apart amfWaitsForSecurity onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_discardsFailedOnceSecure : Apart amfWaitsForSecurity discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_authenticatesFailedRegistration : Apart amfWaitsForSecurity authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_emergencyRegistrationAsIn : Apart amfWaitsForSecurity emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_mayMapFailedUpdate : Apart amfWaitsForSecurity mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_authenticatesFailedUpdate : Apart amfWaitsForSecurity authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_securesFailedUpdate : Apart amfWaitsForSecurity securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_shouldAuthenticateDeregistration : Apart amfWaitsForSecurity shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_mayIgnoreDeregistration : Apart amfWaitsForSecurity mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_rejectsFailedService : Apart amfWaitsForSecurity rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_maySkipAuthenticationForEmergency : Apart amfWaitsForSecurity maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfWaitsForSecurity_or_discardsUnciphered : Apart amfWaitsForSecurity discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_onlyCheckedOnceSecure : Apart amfProcessesDespiteMac onlyCheckedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_discardsFailedOnceSecure : Apart amfProcessesDespiteMac discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_authenticatesFailedRegistration : Apart amfProcessesDespiteMac authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_emergencyRegistrationAsIn : Apart amfProcessesDespiteMac emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_mayMapFailedUpdate : Apart amfProcessesDespiteMac mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_authenticatesFailedUpdate : Apart amfProcessesDespiteMac authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_securesFailedUpdate : Apart amfProcessesDespiteMac securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_shouldAuthenticateDeregistration : Apart amfProcessesDespiteMac shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_mayIgnoreDeregistration : Apart amfProcessesDespiteMac mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_rejectsFailedService : Apart amfProcessesDespiteMac rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_maySkipAuthenticationForEmergency : Apart amfProcessesDespiteMac maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem amfProcessesDespiteMac_or_discardsUnciphered : Apart amfProcessesDespiteMac discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_discardsFailedOnceSecure : Apart onlyCheckedOnceSecure discardsFailedOnceSecure := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_failedCommandAsIn : Apart onlyCheckedOnceSecure failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_authenticatesFailedRegistration : Apart onlyCheckedOnceSecure authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_emergencyRegistrationAsIn : Apart onlyCheckedOnceSecure emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_mayMapFailedUpdate : Apart onlyCheckedOnceSecure mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_authenticatesFailedUpdate : Apart onlyCheckedOnceSecure authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_securesFailedUpdate : Apart onlyCheckedOnceSecure securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_shouldAuthenticateDeregistration : Apart onlyCheckedOnceSecure shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_mayIgnoreDeregistration : Apart onlyCheckedOnceSecure mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_rejectsFailedService : Apart onlyCheckedOnceSecure rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_maySkipAuthenticationForEmergency : Apart onlyCheckedOnceSecure maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem onlyCheckedOnceSecure_or_discardsUnciphered : Apart onlyCheckedOnceSecure discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_failedCommandAsIn : Apart discardsFailedOnceSecure failedCommandAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_authenticatesFailedRegistration : Apart discardsFailedOnceSecure authenticatesFailedRegistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_emergencyRegistrationAsIn : Apart discardsFailedOnceSecure emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_mayMapFailedUpdate : Apart discardsFailedOnceSecure mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_authenticatesFailedUpdate : Apart discardsFailedOnceSecure authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_securesFailedUpdate : Apart discardsFailedOnceSecure securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_shouldAuthenticateDeregistration : Apart discardsFailedOnceSecure shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_mayIgnoreDeregistration : Apart discardsFailedOnceSecure mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_rejectsFailedService : Apart discardsFailedOnceSecure rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem discardsFailedOnceSecure_or_maySkipAuthenticationForEmergency : Apart discardsFailedOnceSecure maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def discardsFailedOnceSecure_with_discardsUnciphered : Agree discardsFailedOnceSecure discardsUnciphered := ⟨{ facts := [(secureExchange, true), (failsIntegrity, true), (cipheringStarted, true), (unduly, true), (messageIs securityCommandName, false)], deed := discardsMessage, done := true }, by decide +kernel⟩

theorem failedCommandAsIn_or_discardsUnciphered : Apart failedCommandAsIn discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedRegistration_or_emergencyRegistrationAsIn : Apart authenticatesFailedRegistration emergencyRegistrationAsIn := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedRegistration_or_mayMapFailedUpdate : Apart authenticatesFailedRegistration mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedRegistration_or_authenticatesFailedUpdate : Apart authenticatesFailedRegistration authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

def authenticatesFailedRegistration_with_securesFailedUpdate : Agree authenticatesFailedRegistration securesFailedUpdate := ⟨{ facts := [(messageIs initialRegistrationKind, true), (failsIntegrity, true), (messageIs updatingKind, true), (forEmergencyServices, false), (withEmergencySession, false)], deed := runsSmc, done := true }, by decide +kernel⟩

def authenticatesFailedRegistration_with_shouldAuthenticateDeregistration : Agree authenticatesFailedRegistration shouldAuthenticateDeregistration := ⟨{ facts := [(messageIs initialRegistrationKind, true), (failsIntegrity, true), (messageIs deregistrationRequestKind, true), (canAuthenticate, true), (forEmergencyServices, false), (forSwitchOff, false)], deed := authenticatesFirst, done := true }, by decide +kernel⟩

theorem authenticatesFailedRegistration_or_mayIgnoreDeregistration : Apart authenticatesFailedRegistration mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedRegistration_or_rejectsFailedService : Apart authenticatesFailedRegistration rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedRegistration_or_maySkipAuthenticationForEmergency : Apart authenticatesFailedRegistration maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedRegistration_or_discardsUnciphered : Apart authenticatesFailedRegistration discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem emergencyRegistrationAsIn_or_mayMapFailedUpdate : Apart emergencyRegistrationAsIn mayMapFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem emergencyRegistrationAsIn_or_authenticatesFailedUpdate : Apart emergencyRegistrationAsIn authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem emergencyRegistrationAsIn_or_securesFailedUpdate : Apart emergencyRegistrationAsIn securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem emergencyRegistrationAsIn_or_shouldAuthenticateDeregistration : Apart emergencyRegistrationAsIn shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem emergencyRegistrationAsIn_or_mayIgnoreDeregistration : Apart emergencyRegistrationAsIn mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem emergencyRegistrationAsIn_or_rejectsFailedService : Apart emergencyRegistrationAsIn rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem emergencyRegistrationAsIn_or_maySkipAuthenticationForEmergency : Apart emergencyRegistrationAsIn maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem emergencyRegistrationAsIn_or_discardsUnciphered : Apart emergencyRegistrationAsIn discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayMapFailedUpdate_or_authenticatesFailedUpdate : Apart mayMapFailedUpdate authenticatesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayMapFailedUpdate_or_securesFailedUpdate : Apart mayMapFailedUpdate securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayMapFailedUpdate_or_shouldAuthenticateDeregistration : Apart mayMapFailedUpdate shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayMapFailedUpdate_or_mayIgnoreDeregistration : Apart mayMapFailedUpdate mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayMapFailedUpdate_or_rejectsFailedService : Apart mayMapFailedUpdate rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayMapFailedUpdate_or_maySkipAuthenticationForEmergency : Apart mayMapFailedUpdate maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayMapFailedUpdate_or_discardsUnciphered : Apart mayMapFailedUpdate discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedUpdate_or_securesFailedUpdate : Apart authenticatesFailedUpdate securesFailedUpdate := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedUpdate_or_shouldAuthenticateDeregistration : Apart authenticatesFailedUpdate shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedUpdate_or_mayIgnoreDeregistration : Apart authenticatesFailedUpdate mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedUpdate_or_rejectsFailedService : Apart authenticatesFailedUpdate rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedUpdate_or_maySkipAuthenticationForEmergency : Apart authenticatesFailedUpdate maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem authenticatesFailedUpdate_or_discardsUnciphered : Apart authenticatesFailedUpdate discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem securesFailedUpdate_or_shouldAuthenticateDeregistration : Apart securesFailedUpdate shouldAuthenticateDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem securesFailedUpdate_or_mayIgnoreDeregistration : Apart securesFailedUpdate mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem securesFailedUpdate_or_rejectsFailedService : Apart securesFailedUpdate rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem securesFailedUpdate_or_maySkipAuthenticationForEmergency : Apart securesFailedUpdate maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem securesFailedUpdate_or_discardsUnciphered : Apart securesFailedUpdate discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem shouldAuthenticateDeregistration_or_mayIgnoreDeregistration : Apart shouldAuthenticateDeregistration mayIgnoreDeregistration := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem shouldAuthenticateDeregistration_or_rejectsFailedService : Apart shouldAuthenticateDeregistration rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem shouldAuthenticateDeregistration_or_maySkipAuthenticationForEmergency : Apart shouldAuthenticateDeregistration maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem shouldAuthenticateDeregistration_or_discardsUnciphered : Apart shouldAuthenticateDeregistration discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayIgnoreDeregistration_or_rejectsFailedService : Apart mayIgnoreDeregistration rejectsFailedService := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayIgnoreDeregistration_or_maySkipAuthenticationForEmergency : Apart mayIgnoreDeregistration maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem mayIgnoreDeregistration_or_discardsUnciphered : Apart mayIgnoreDeregistration discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem rejectsFailedService_or_maySkipAuthenticationForEmergency : Apart rejectsFailedService maySkipAuthenticationForEmergency := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem rejectsFailedService_or_discardsUnciphered : Apart rejectsFailedService discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem maySkipAuthenticationForEmergency_or_discardsUnciphered : Apart maySkipAuthenticationForEmergency discardsUnciphered := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem nullIntegrityOnlyFor_or_nullCipheringWhenOff : Apart nullIntegrityOnlyFor nullCipheringWhenOff := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem keepsOnlyEmergencySession_or_spareEmergencySession : Apart keepsOnlyEmergencySession spareEmergencySession := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem initialAsIn446_or_cleartextWithoutContext : Apart initialAsIn446 cleartextWithoutContext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem initialAsIn446_or_containerCarriesNonCleartext : Apart initialAsIn446 containerCarriesNonCleartext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem initialAsIn446_or_noContainerWithoutNeed : Apart initialAsIn446 noContainerWithoutNeed := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem initialAsIn446_or_headerWithContainer : Apart initialAsIn446 headerWithContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem cleartextWithoutContext_or_containerCarriesNonCleartext : Apart cleartextWithoutContext containerCarriesNonCleartext := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem cleartextWithoutContext_or_noContainerWithoutNeed : Apart cleartextWithoutContext noContainerWithoutNeed := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem cleartextWithoutContext_or_headerWithContainer : Apart cleartextWithoutContext headerWithContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem containerCarriesNonCleartext_or_noContainerWithoutNeed : Apart containerCarriesNonCleartext noContainerWithoutNeed := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem containerCarriesNonCleartext_or_headerWithContainer : Apart containerCarriesNonCleartext headerWithContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

theorem noContainerWithoutNeed_or_headerWithContainer : Apart noContainerWithoutNeed headerWithContainer := ⟨fun x h k => by exact Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
