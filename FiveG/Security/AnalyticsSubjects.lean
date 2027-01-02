import FiveG.Security.AnalyticsAccess
import FiveG.Security.ModelSharing
import FiveG.Security.VerticalLearning
import FiveG.Security.InitialAttach

/-! The rules on network automation (33.501 X) and on the initial attach to EPS (33.501 8.5.3): those on the same occasion compared two by two, and all of them put together by subject. -/
namespace FiveG.Security

theorem nrfGivesTheTokenForTheProxy_or_nrfGivesNoTokenForTheProxy : Apart nrfGivesTheTokenForTheProxy nrfGivesNoTokenForTheProxy := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem dccfChecksTheConsumer_or_dccfServesNoInvalidToken : Apart dccfChecksTheConsumer dccfServesNoInvalidToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfChecksBoth_or_nrfGivesNoTokenUnverified : Apart nrfChecksBoth nrfGivesNoTokenUnverified := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem producerChecksBoth_or_producerServesNobodyUnchecked : Apart producerChecksBoth producerServesNobodyUnchecked := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nwdafReachesTheAf_or_outerAfIsNotReachedDirectly : Apart nwdafReachesTheAf outerAfIsNotReachedDirectly := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nwdafReachesTheAf_or_nwdafMayCollectFromTheAf : Apart nwdafReachesTheAf nwdafMayCollectFromTheAf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem outerAfIsNotReachedDirectly_or_nwdafMayCollectFromTheAf : Apart outerAfIsNotReachedDirectly nwdafMayCollectFromTheAf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem entryNwdafControlsWhatLeaves_or_entryNwdafMayHoldPolicies : Apart entryNwdafControlsWhatLeaves entryNwdafMayHoldPolicies := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem roamingConsumerAsks_or_roamingConsumerStaysInItsClaims : Apart roamingConsumerAsks roamingConsumerStaysInItsClaims := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem roamingConsumerAsks_or_roamingRequestMayNameTheAnalytics : Apart roamingConsumerAsks roamingRequestMayNameTheAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem roamingConsumerStaysInItsClaims_or_roamingRequestMayNameTheAnalytics : Apart roamingConsumerStaysInItsClaims roamingRequestMayNameTheAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfsOfBothNetworksAct_or_nrfIssuesNoTokenForOtherAnalytics : Apart nrfsOfBothNetworksAct nrfIssuesNoTokenForOtherAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfsOfBothNetworksAct_or_roamingTokenMayNameTheAnalytics : Apart nrfsOfBothNetworksAct roamingTokenMayNameTheAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfIssuesNoTokenForOtherAnalytics_or_roamingTokenMayNameTheAnalytics : Apart nrfIssuesNoTokenForOtherAnalytics roamingTokenMayNameTheAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem entryNwdafVerifiesAndProcesses_or_entryNwdafRefusesOtherAnalytics : Apart entryNwdafVerifiesAndProcesses entryNwdafRefusesOtherAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem flServerSelectsWithAToken_or_flRequestMayNameTheAnalytics : Apart flServerSelectsWithAToken flRequestMayNameTheAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfAnswersTheFlDiscovery_or_nrfAuthorizesTheFlServer : Apart nrfAnswersTheFlDiscovery nrfAuthorizesTheFlServer := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfAnswersTheFlDiscovery_or_nrfGivesNoTokenToOtherVendors : Apart nrfAnswersTheFlDiscovery nrfGivesNoTokenToOtherVendors := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfAnswersTheFlDiscovery_or_flTokenMayNameTheAnalytics : Apart nrfAnswersTheFlDiscovery flTokenMayNameTheAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfAuthorizesTheFlServer_or_nrfGivesNoTokenToOtherVendors : Apart nrfAuthorizesTheFlServer nrfGivesNoTokenToOtherVendors := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfAuthorizesTheFlServer_or_flTokenMayNameTheAnalytics : Apart nrfAuthorizesTheFlServer flTokenMayNameTheAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfGivesNoTokenToOtherVendors_or_flTokenMayNameTheAnalytics : Apart nrfGivesNoTokenToOtherVendors flTokenMayNameTheAnalytics := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem flClientVerifiesTheToken_or_flClientAcceptsNoOtherToken : Apart flClientVerifiesTheToken flClientAcceptsNoOtherToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem learningStartsAfterTheSuccess_or_learningWaitsForTheSuccess : Apart learningStartsAfterTheSuccess learningWaitsForTheSuccess := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem modelsAreStoredEncrypted_or_mtlfStoresInTheAdrf : Apart modelsAreStoredEncrypted mtlfStoresInTheAdrf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem modelsAreStoredEncrypted_or_storageMayListTheAllowed : Apart modelsAreStoredEncrypted storageMayListTheAllowed := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mtlfStoresInTheAdrf_or_storageMayListTheAllowed : Apart mtlfStoresInTheAdrf storageMayListTheAllowed := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfChecksTheVendors_or_nrfGrantsNoModelToOthers : Apart nrfChecksTheVendors nrfGrantsNoModelToOthers := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mtlfChecksAndShares_or_mtlfSharesWithNobodyElse : Apart mtlfChecksAndShares mtlfSharesWithNobodyElse := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mtlfChecksAndShares_or_mtlfUpdatesTheAdrf : Apart mtlfChecksAndShares mtlfUpdatesTheAdrf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem mtlfSharesWithNobodyElse_or_mtlfUpdatesTheAdrf : Apart mtlfSharesWithNobodyElse mtlfUpdatesTheAdrf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem adrfUpdatesForTheOwner_or_adrfUpdatesForNobodyElse : Apart adrfUpdatesForTheOwner adrfUpdatesForNobodyElse := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem consumerRetrievesTheModel_or_addressSparesTheRetrieval : Apart consumerRetrievesTheModel addressSparesTheRetrieval := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfGrantsTheRetrieval_or_nrfGrantsNoOtherRetrieval : Apart nrfGrantsTheRetrieval nrfGrantsNoOtherRetrieval := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem adrfChecksTheRetrieval_or_adrfGivesNoModelToOthers : Apart adrfChecksTheRetrieval adrfGivesNoModelToOthers := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem lmfEnforcesTheConsent_or_locationNeedsThePrivacyProfileOnly : Apart lmfEnforcesTheConsent locationNeedsThePrivacyProfileOnly := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflServerDiscovers_or_afServerTakesNoAf : Apart vflServerDiscovers afServerTakesNoAf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefChecksTheDiscovery_or_nefDiscoversNothingForOthers : Apart nefChecksTheDiscovery nefDiscoversNothingForOthers := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflTokenIsRequested_or_vflTokenRequestMayHaveTheIndicator : Apart vflTokenIsRequested vflTokenRequestMayHaveTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfAuthorizesTheVflServer_or_nrfIssuesNoOtherVflToken : Apart nrfAuthorizesTheVflServer nrfIssuesNoOtherVflToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfAuthorizesTheVflServer_or_nrfMayUseTheIndicator : Apart nrfAuthorizesTheVflServer nrfMayUseTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nrfIssuesNoOtherVflToken_or_nrfMayUseTheIndicator : Apart nrfIssuesNoOtherVflToken nrfMayUseTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflRequestHasItsToken_or_vflRequestMayHaveTheIndicator : Apart vflRequestHasItsToken vflRequestMayHaveTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefVerifiesTheVflToken_or_vflClientVerifiesTheToken : Apart nefVerifiesTheVflToken vflClientVerifiesTheToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefVerifiesTheVflToken_or_vflRequestPassesToTheAf : Apart nefVerifiesTheVflToken vflRequestPassesToTheAf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefVerifiesTheVflToken_or_vflRequestMayPassTheIndicator : Apart nefVerifiesTheVflToken vflRequestMayPassTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefVerifiesTheVflToken_or_vflClientAnswers : Apart nefVerifiesTheVflToken vflClientAnswers := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefVerifiesTheVflToken_or_vflServesNoOtherToken : Apart nefVerifiesTheVflToken vflServesNoOtherToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflClientVerifiesTheToken_or_vflRequestPassesToTheAf : Apart vflClientVerifiesTheToken vflRequestPassesToTheAf := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflClientVerifiesTheToken_or_vflRequestMayPassTheIndicator : Apart vflClientVerifiesTheToken vflRequestMayPassTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflClientVerifiesTheToken_or_vflClientAnswers : Apart vflClientVerifiesTheToken vflClientAnswers := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflClientVerifiesTheToken_or_vflServesNoOtherToken : Apart vflClientVerifiesTheToken vflServesNoOtherToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflRequestPassesToTheAf_or_vflRequestMayPassTheIndicator : Apart vflRequestPassesToTheAf vflRequestMayPassTheIndicator := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflRequestPassesToTheAf_or_vflClientAnswers : Apart vflRequestPassesToTheAf vflClientAnswers := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflRequestPassesToTheAf_or_vflServesNoOtherToken : Apart vflRequestPassesToTheAf vflServesNoOtherToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflRequestMayPassTheIndicator_or_vflClientAnswers : Apart vflRequestMayPassTheIndicator vflClientAnswers := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflRequestMayPassTheIndicator_or_vflServesNoOtherToken : Apart vflRequestMayPassTheIndicator vflServesNoOtherToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem vflClientAnswers_or_vflServesNoOtherToken : Apart vflClientAnswers vflServesNoOtherToken := ⟨fun _ => casesApart (by decide +kernel)⟩
theorem nefHidesTheInstances_or_nefMayMapTheUsers : Apart nefHidesTheInstances nefMayMapTheUsers := ⟨fun _ => casesApart (by decide +kernel)⟩

def proxyAccessSubject : Subject where
  title := "5G security: data by way of the DCCF and the MFAF (33.501 X.2, X.3)"
  members := [⟨consumerAsksTheDccf.watch⟩, ⟨nrfGivesTheTokenForTheProxy.watch⟩, ⟨nrfGivesNoTokenForTheProxy.watch⟩, ⟨dccfChecksTheConsumer.watch⟩, ⟨dccfServesNoInvalidToken.watch⟩,
    ⟨dccfDeterminesTheProducers.watch⟩, ⟨dccfAsksATokenForTwo.watch⟩, ⟨nrfChecksBoth.watch⟩, ⟨nrfGivesNoTokenUnverified.watch⟩, ⟨dccfAsksTheProducer.watch⟩, ⟨producerChecksBoth.watch⟩,
    ⟨producerServesNobodyUnchecked.watch⟩, ⟨producerGivesTheData.watch⟩, ⟨proxyForwardsTheData.watch⟩, ⟨dccfConfiguresTheMfaf.watch⟩]
  scenario := securityCourse 1 consumerAsksTheDccf.respected ++ securityCourse 2 nrfGivesTheTokenForTheProxy.respected ++ securityCourse 3 nrfGivesNoTokenForTheProxy.respected ++
    securityCourse 4 dccfChecksTheConsumer.respected ++ securityCourse 5 dccfServesNoInvalidToken.respected ++ securityCourse 6 dccfDeterminesTheProducers.respected ++
    securityCourse 7 dccfAsksATokenForTwo.respected ++ securityCourse 8 nrfChecksBoth.respected ++ securityCourse 9 nrfGivesNoTokenUnverified.respected ++
    securityCourse 10 dccfAsksTheProducer.respected ++ securityCourse 11 producerChecksBoth.respected ++ securityCourse 12 producerServesNobodyUnchecked.respected ++
    securityCourse 13 producerGivesTheData.respected ++ securityCourse 14 proxyForwardsTheData.respected ++ securityCourse 15 dccfConfiguresTheMfaf.respected
  together := Or.inr (by decide +kernel)

def analyticsProtectionSubject : Subject where
  title := "5G security: protection of the data for analytics, and user consent (33.501 X.4 to X.7)"
  members := [⟨messagingFrameworkIsProtected.watch⟩, ⟨mfafInterfacesSupportProtection.watch⟩, ⟨nwdafReachesTheAf.watch⟩, ⟨outerAfIsNotReachedDirectly.watch⟩, ⟨nwdafMayCollectFromTheAf.watch⟩,
    ⟨functionsUseTls.watch⟩, ⟨analyticsNeedAToken.watch⟩, ⟨analyticsRespectConsent.watch⟩]
  scenario := securityCourse 1 messagingFrameworkIsProtected.respected ++ securityCourse 2 mfafInterfacesSupportProtection.respected ++ securityCourse 3 nwdafReachesTheAf.respected ++
    securityCourse 4 outerAfIsNotReachedDirectly.respected ++ securityCourse 5 nwdafMayCollectFromTheAf.respected ++ securityCourse 6 functionsUseTls.respected ++
    securityCourse 7 analyticsNeedAToken.respected ++ securityCourse 8 analyticsRespectConsent.respected
  together := Or.inr (by decide +kernel)

def roamingAnalyticsSubject : Subject where
  title := "5G security: analytics between two networks (33.501 X.8)"
  members := [⟨entryNwdafControlsWhatLeaves.watch⟩, ⟨entryNwdafMayHoldPolicies.watch⟩, ⟨entryNwdafIsConfigured.watch⟩, ⟨roamingConsumerAsks.watch⟩, ⟨roamingConsumerStaysInItsClaims.watch⟩,
    ⟨roamingRequestMayNameTheAnalytics.watch⟩, ⟨nrfsOfBothNetworksAct.watch⟩, ⟨nrfIssuesNoTokenForOtherAnalytics.watch⟩, ⟨roamingTokenMayNameTheAnalytics.watch⟩,
    ⟨entryNwdafVerifiesAndProcesses.watch⟩, ⟨entryNwdafRefusesOtherAnalytics.watch⟩]
  scenario := securityCourse 1 entryNwdafControlsWhatLeaves.respected ++ securityCourse 2 entryNwdafMayHoldPolicies.respected ++ securityCourse 3 entryNwdafIsConfigured.respected ++
    securityCourse 4 roamingConsumerAsks.respected ++ securityCourse 5 roamingConsumerStaysInItsClaims.respected ++ securityCourse 6 roamingRequestMayNameTheAnalytics.respected ++
    securityCourse 7 nrfsOfBothNetworksAct.respected ++ securityCourse 8 nrfIssuesNoTokenForOtherAnalytics.respected ++ securityCourse 9 roamingTokenMayNameTheAnalytics.respected ++
    securityCourse 10 entryNwdafVerifiesAndProcesses.respected ++ securityCourse 11 entryNwdafRefusesOtherAnalytics.respected
  together := Or.inr (by decide +kernel)

def federatedLearningSubject : Subject where
  title := "5G security: the members of a federated learning group (33.501 X.9)"
  members := [⟨learnersRegister.watch⟩, ⟨flServerSelectsWithAToken.watch⟩, ⟨flRequestMayNameTheAnalytics.watch⟩, ⟨nrfAnswersTheFlDiscovery.watch⟩, ⟨nrfAuthorizesTheFlServer.watch⟩,
    ⟨nrfGivesNoTokenToOtherVendors.watch⟩, ⟨flTokenMayNameTheAnalytics.watch⟩, ⟨flClientVerifiesTheToken.watch⟩, ⟨flClientAcceptsNoOtherToken.watch⟩, ⟨learningStartsAfterTheSuccess.watch⟩,
    ⟨learningWaitsForTheSuccess.watch⟩, ⟨flClientJoinsOnlyWhenSelected.watch⟩]
  scenario := securityCourse 1 learnersRegister.respected ++ securityCourse 2 flServerSelectsWithAToken.respected ++ securityCourse 3 flRequestMayNameTheAnalytics.respected ++
    securityCourse 4 nrfAnswersTheFlDiscovery.respected ++ securityCourse 5 nrfAuthorizesTheFlServer.respected ++ securityCourse 6 nrfGivesNoTokenToOtherVendors.respected ++
    securityCourse 7 flTokenMayNameTheAnalytics.respected ++ securityCourse 8 flClientVerifiesTheToken.respected ++ securityCourse 9 flClientAcceptsNoOtherToken.respected ++
    securityCourse 10 learningStartsAfterTheSuccess.respected ++ securityCourse 11 learningWaitsForTheSuccess.respected ++ securityCourse 12 flClientJoinsOnlyWhenSelected.respected
  together := Or.inr (by decide +kernel)

def modelStorageSubject : Subject where
  title := "5G security: storage of ML models and the request for one (33.501 X.10)"
  members := [⟨modelFunctionsRegister.watch⟩, ⟨modelsAreStoredEncrypted.watch⟩, ⟨mtlfStoresInTheAdrf.watch⟩, ⟨storageMayListTheAllowed.watch⟩, ⟨modelConsumerAsksByAnother.watch⟩,
    ⟨modelConsumerAsksWithItsVendor.watch⟩, ⟨nrfChecksTheVendors.watch⟩, ⟨nrfGrantsNoModelToOthers.watch⟩]
  scenario := securityCourse 1 modelFunctionsRegister.respected ++ securityCourse 2 modelsAreStoredEncrypted.respected ++ securityCourse 3 mtlfStoresInTheAdrf.respected ++
    securityCourse 4 storageMayListTheAllowed.respected ++ securityCourse 5 modelConsumerAsksByAnother.respected ++ securityCourse 6 modelConsumerAsksWithItsVendor.respected ++
    securityCourse 7 nrfChecksTheVendors.respected ++ securityCourse 8 nrfGrantsNoModelToOthers.respected
  together := Or.inr (by decide +kernel)

def modelRetrievalSubject : Subject where
  title := "5G security: the sharing of ML models and their retrieval (33.501 X.10)"
  members := [⟨mtlfChecksAndShares.watch⟩, ⟨mtlfSharesWithNobodyElse.watch⟩, ⟨mtlfUpdatesTheAdrf.watch⟩, ⟨adrfUpdatesForTheOwner.watch⟩, ⟨adrfUpdatesForNobodyElse.watch⟩,
    ⟨consumerRetrievesTheModel.watch⟩, ⟨addressSparesTheRetrieval.watch⟩, ⟨nrfGrantsTheRetrieval.watch⟩, ⟨nrfGrantsNoOtherRetrieval.watch⟩, ⟨adrfChecksTheRetrieval.watch⟩,
    ⟨adrfGivesNoModelToOthers.watch⟩]
  scenario := securityCourse 1 mtlfChecksAndShares.respected ++ securityCourse 2 mtlfSharesWithNobodyElse.respected ++ securityCourse 3 mtlfUpdatesTheAdrf.respected ++
    securityCourse 4 adrfUpdatesForTheOwner.respected ++ securityCourse 5 adrfUpdatesForNobodyElse.respected ++ securityCourse 6 consumerRetrievesTheModel.respected ++
    securityCourse 7 addressSparesTheRetrieval.respected ++ securityCourse 8 nrfGrantsTheRetrieval.respected ++ securityCourse 9 nrfGrantsNoOtherRetrieval.respected ++
    securityCourse 10 adrfChecksTheRetrieval.respected ++ securityCourse 11 adrfGivesNoModelToOthers.respected
  together := Or.inr (by decide +kernel)

def modelPositioningSubject : Subject where
  title := "5G security: positioning with an ML model at the LMF (33.501 X.11)"
  members := [⟨lmfEnforcesTheConsent.watch⟩, ⟨locationNeedsThePrivacyProfileOnly.watch⟩, ⟨lmfRetrievesModelsAsX10Says.watch⟩, ⟨positioningFunctionsRegister.watch⟩]
  scenario := securityCourse 1 lmfEnforcesTheConsent.respected ++ securityCourse 2 locationNeedsThePrivacyProfileOnly.respected ++ securityCourse 3 lmfRetrievesModelsAsX10Says.respected ++
    securityCourse 4 positioningFunctionsRegister.respected
  together := Or.inr (by decide +kernel)

def vflAuthorizationSubject : Subject where
  title := "5G security: registration, discovery and tokens in vertical federated learning (33.501 X.12)"
  members := [⟨vflMembersRegister.watch⟩, ⟨vflServerDiscovers.watch⟩, ⟨afServerTakesNoAf.watch⟩, ⟨nefChecksTheDiscovery.watch⟩, ⟨nefDiscoversNothingForOthers.watch⟩, ⟨vflTokenIsRequested.watch⟩,
    ⟨vflTokenRequestMayHaveTheIndicator.watch⟩, ⟨nrfAuthorizesTheVflServer.watch⟩, ⟨nrfIssuesNoOtherVflToken.watch⟩, ⟨nrfMayUseTheIndicator.watch⟩]
  scenario := securityCourse 1 vflMembersRegister.respected ++ securityCourse 2 vflServerDiscovers.respected ++ securityCourse 3 afServerTakesNoAf.respected ++
    securityCourse 4 nefChecksTheDiscovery.respected ++ securityCourse 5 nefDiscoversNothingForOthers.respected ++ securityCourse 6 vflTokenIsRequested.respected ++
    securityCourse 7 vflTokenRequestMayHaveTheIndicator.respected ++ securityCourse 8 nrfAuthorizesTheVflServer.respected ++ securityCourse 9 nrfIssuesNoOtherVflToken.respected ++
    securityCourse 10 nrfMayUseTheIndicator.respected
  together := Or.inr (by decide +kernel)

def vflServiceSubject : Subject where
  title := "5G security: requests and their protection in vertical federated learning (33.501 X.12)"
  members := [⟨vflRequestHasItsToken.watch⟩, ⟨vflRequestMayHaveTheIndicator.watch⟩, ⟨vflServerMayAsk.watch⟩, ⟨nefVerifiesTheVflToken.watch⟩, ⟨vflClientVerifiesTheToken.watch⟩,
    ⟨vflRequestPassesToTheAf.watch⟩, ⟨vflRequestMayPassTheIndicator.watch⟩, ⟨vflClientAnswers.watch⟩, ⟨vflServesNoOtherToken.watch⟩, ⟨externalAfAuthorizesTheRequest.watch⟩,
    ⟨nefForwardsTheVflResponse.watch⟩, ⟨vflUsesTheSbaMechanisms.watch⟩, ⟨nefHidesTheInstances.watch⟩, ⟨nefMayMapTheUsers.watch⟩]
  scenario := securityCourse 1 vflRequestHasItsToken.respected ++ securityCourse 2 vflRequestMayHaveTheIndicator.respected ++ securityCourse 3 vflServerMayAsk.respected ++
    securityCourse 4 nefVerifiesTheVflToken.respected ++ securityCourse 5 vflClientVerifiesTheToken.respected ++ securityCourse 6 vflRequestPassesToTheAf.respected ++
    securityCourse 7 vflRequestMayPassTheIndicator.respected ++ securityCourse 8 vflClientAnswers.respected ++ securityCourse 9 vflServesNoOtherToken.respected ++
    securityCourse 10 externalAfAuthorizesTheRequest.respected ++ securityCourse 11 nefForwardsTheVflResponse.respected ++ securityCourse 12 vflUsesTheSbaMechanisms.respected ++
    securityCourse 13 nefHidesTheInstances.respected ++ securityCourse 14 nefMayMapTheUsers.respected
  together := Or.inr (by decide +kernel)

def initialAttachSubject : Subject where
  title := "5G security: initial attach to EPS from the 5G system (33.501 8.5.3)"
  members := [⟨initialAttachUsesTheTauSecurity.watch⟩]
  scenario := securityCourse 1 initialAttachUsesTheTauSecurity.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
