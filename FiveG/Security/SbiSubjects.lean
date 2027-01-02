import FiveG.Security.NetworkTransport
import FiveG.Security.BorderConnections
import FiveG.Security.ProtectionPolicies
import FiveG.Security.PrinsMessages
import FiveG.Security.TokenGrants
import FiveG.Security.IndirectAccess

/-! The rules on the security of the service based interfaces (33.501 13) put together by subject. In each scenario every rule meets the first case of its table, and is followed: a node for each rule. -/
namespace FiveG.Security

def networkTransportSubject1 : Subject where
  title := "5G security: TLS between the functions of a network (33.501 13.1.0)"
  members := [⟨functionsSupportTls.watch⟩, ⟨certificateIdentitiesAreUsed.watch⟩, ⟨tlsFollowsItsProfiles.watch⟩, ⟨clientNamesTheServer.watch⟩, ⟨tlsProtectsTheNetwork.watch⟩, ⟨otherMeansMayReplaceTls.watch⟩, ⟨tokensNeedTransportProtection.watch⟩]
  scenario := securityCourse 1 functionsSupportTls.respected ++
    securityCourse 2 certificateIdentitiesAreUsed.respected ++
    securityCourse 3 tlsFollowsItsProfiles.respected ++
    securityCourse 4 clientNamesTheServer.respected ++
    securityCourse 5 tlsProtectsTheNetwork.respected ++
    securityCourse 6 otherMeansMayReplaceTls.respected ++
    securityCourse 7 tokensNeedTransportProtection.respected
  together := Or.inr (by decide +kernel)

def networkTransportSubject2 : Subject where
  title := "5G security: The SEPP and the functions of its network: telescopic FQDNs and 3gpp-Sbi-Target-apiRoot (33.501 13.1.1)"
  members := [⟨seppSupportsBothWaysToNameTheTarget.watch⟩, ⟨foreignFqdnsBecomeTelescopic.watch⟩, ⟨rewrittenMessageGoesToItsTarget.watch⟩, ⟨telescopicFqdnHasItsForm.watch⟩, ⟨telescopicFqdnIsTheAddress.watch⟩, ⟨seppShowsItsWildcardCertificate.watch⟩, ⟨telescopicFqdnIsUndone.watch⟩, ⟨headerNamesTheTarget.watch⟩, ⟨prinsConsumesTheHeader.watch⟩, ⟨tlsReplacesTheAuthority.watch⟩, ⟨tlsKeepsTheHeader.watch⟩]
  scenario := securityCourse 1 seppSupportsBothWaysToNameTheTarget.respected ++
    securityCourse 2 foreignFqdnsBecomeTelescopic.respected ++
    securityCourse 3 rewrittenMessageGoesToItsTarget.respected ++
    securityCourse 4 telescopicFqdnHasItsForm.respected ++
    securityCourse 5 telescopicFqdnIsTheAddress.respected ++
    securityCourse 6 seppShowsItsWildcardCertificate.respected ++
    securityCourse 7 telescopicFqdnIsUndone.respected ++
    securityCourse 8 headerNamesTheTarget.respected ++
    securityCourse 9 prinsConsumesTheHeader.respected ++
    securityCourse 10 tlsReplacesTheAuthority.respected ++
    securityCourse 11 tlsKeepsTheHeader.respected
  together := Or.inr (by decide +kernel)

def networkTransportSubject3 : Subject where
  title := "5G security: Static authorization, discovery and unauthenticated peers (33.501 13.3.0 to 13.3.2.4)"
  members := [⟨staticAuthorizationMayBeUsed.watch⟩, ⟨staticAuthorizationDoesNotReplaceTokens.watch⟩, ⟨producerChecksItsPolicy.watch⟩, ⟨authorizedConsumerGetsAccess.watch⟩, ⟨unauthorizedConsumerGetsNoAccess.watch⟩, ⟨nrfDecidesOnTheFunction.watch⟩, ⟨nrfAuthorizesTheDiscovery.watch⟩, ⟨onlyAllowedProducersAreReturned.watch⟩, ⟨refusedDiscoveryIsHandled.watch⟩, ⟨refusedDiscoveryMayBeAnswered.watch⟩, ⟨unauthenticatedPeerIsHandled.watch⟩, ⟨unauthenticatedPeerMayBeAnswered.watch⟩, ⟨nrfServicesMayGoWithoutTokens.watch⟩]
  scenario := securityCourse 1 staticAuthorizationMayBeUsed.respected ++
    securityCourse 2 staticAuthorizationDoesNotReplaceTokens.respected ++
    securityCourse 3 producerChecksItsPolicy.respected ++
    securityCourse 4 authorizedConsumerGetsAccess.respected ++
    securityCourse 5 unauthorizedConsumerGetsNoAccess.respected ++
    securityCourse 6 nrfDecidesOnTheFunction.respected ++
    securityCourse 7 nrfAuthorizesTheDiscovery.respected ++
    securityCourse 8 onlyAllowedProducersAreReturned.respected ++
    securityCourse 9 refusedDiscoveryIsHandled.respected ++
    securityCourse 10 refusedDiscoveryMayBeAnswered.respected ++
    securityCourse 11 unauthenticatedPeerIsHandled.respected ++
    securityCourse 12 unauthenticatedPeerMayBeAnswered.respected ++
    securityCourse 13 nrfServicesMayGoWithoutTokens.respected
  together := Or.inr (by decide +kernel)

def networkTransportSubject4 : Subject where
  title := "5G security: Authentication of NFs, NRF, SCP and SEPP inside a network (33.501 13.3.1 to 13.3.7)"
  members := [⟨peersAuthenticateAtTheTransport.watch⟩, ⟨authenticationMayBeImplicit.watch⟩, ⟨implicitAuthenticationHasItsCase.watch⟩, ⟨colocationMayAuthenticate.watch⟩, ⟨colocationIsNeededForThat.watch⟩, ⟨nrfAndFunctionsAuthenticate.watch⟩, ⟨indirectPeersOfTheNrfAuthenticate.watch⟩, ⟨indirectFunctionsRelyOnEachHop.watch⟩, ⟨assertionAddsAuthentication.watch⟩, ⟨assertionIsOptional.watch⟩, ⟨assertionFollowsThePolicy.watch⟩, ⟨unauthenticatedPeersAreNotServed.watch⟩, ⟨seppsAuthenticateByTheirOwnClause.watch⟩, ⟨scpAuthorizationIsLocal.watch⟩]
  scenario := securityCourse 1 peersAuthenticateAtTheTransport.respected ++
    securityCourse 2 authenticationMayBeImplicit.respected ++
    securityCourse 3 implicitAuthenticationHasItsCase.respected ++
    securityCourse 4 colocationMayAuthenticate.respected ++
    securityCourse 5 colocationIsNeededForThat.respected ++
    securityCourse 6 nrfAndFunctionsAuthenticate.respected ++
    securityCourse 7 indirectPeersOfTheNrfAuthenticate.respected ++
    securityCourse 8 indirectFunctionsRelyOnEachHop.respected ++
    securityCourse 9 assertionAddsAuthentication.respected ++
    securityCourse 10 assertionIsOptional.respected ++
    securityCourse 11 assertionFollowsThePolicy.respected ++
    securityCourse 12 unauthenticatedPeersAreNotServed.respected ++
    securityCourse 13 seppsAuthenticateByTheirOwnClause.respected ++
    securityCourse 14 scpAuthorizationIsLocal.respected
  together := Or.inr (by decide +kernel)

def borderConnectionsSubject1 : Subject where
  title := "5G security: Choice of the mechanism of N32-f between two SEPPs (33.501 13.5)"
  members := [⟨nothingPassesBeforeTheAgreement.watch⟩, ⟨capabilitiesAreNegotiated.watch⟩, ⟨negotiationIsProtected.watch⟩, ⟨initiatorOffersItsMechanisms.watch⟩, ⟨responderSelectsAMechanism.watch⟩, ⟨unsharedMechanismIsNotSelected.watch⟩, ⟨selectedMechanismIsApplied.watch⟩, ⟨unknownMechanismEndsTheConnection.watch⟩]
  scenario := securityCourse 1 nothingPassesBeforeTheAgreement.respected ++
    securityCourse 2 capabilitiesAreNegotiated.respected ++
    securityCourse 3 negotiationIsProtected.respected ++
    securityCourse 4 initiatorOffersItsMechanisms.respected ++
    securityCourse 5 responderSelectsAMechanism.respected ++
    securityCourse 6 unsharedMechanismIsNotSelected.respected ++
    securityCourse 7 selectedMechanismIsApplied.respected ++
    securityCourse 8 unknownMechanismEndsTheConnection.respected
  together := Or.inr (by decide +kernel)

def borderConnectionsSubject2 : Subject where
  title := "5G security: Trust anchors of a SEPP and the certificates of its peers (33.501 13.1.2)"
  members := [⟨seppHasTrustAnchors.watch⟩, ⟨prinsAnchorMayNameIntermediaries.watch⟩, ⟨identifierHasOneAnchor.watch⟩, ⟨certificateFindsItsAnchor.watch⟩, ⟨otherRootsAreNotTrusted.watch⟩, ⟨certificateOfSeveralAnchorsIsRejected.watch⟩, ⟨intermediaryFindsItsAnchor.watch⟩, ⟨otherRootsOfAnIntermediaryAreNotTrusted.watch⟩, ⟨intermediaryOfSeveralAnchorsIsRejected.watch⟩]
  scenario := securityCourse 1 seppHasTrustAnchors.respected ++
    securityCourse 2 prinsAnchorMayNameIntermediaries.respected ++
    securityCourse 3 identifierHasOneAnchor.respected ++
    securityCourse 4 certificateFindsItsAnchor.respected ++
    securityCourse 5 otherRootsAreNotTrusted.respected ++
    securityCourse 6 certificateOfSeveralAnchorsIsRejected.respected ++
    securityCourse 7 intermediaryFindsItsAnchor.respected ++
    securityCourse 8 otherRootsOfAnIntermediaryAreNotTrusted.respected ++
    securityCourse 9 intermediaryOfSeveralAnchorsIsRejected.respected
  together := Or.inr (by decide +kernel)

def borderConnectionsSubject3 : Subject where
  title := "5G security: Protection of N32-c and N32-f between SEPPs (33.501 13.1.2)"
  members := [⟨controlConnectionUsesTls.watch⟩, ⟨directSeppsUseTls.watch⟩, ⟨routingIntermediariesLeaveTheChoice.watch⟩, ⟨servingIntermediariesNeedPrins.watch⟩, ⟨connectionsAreDistinct.watch⟩, ⟨forwardingGoesWithItsControl.watch⟩, ⟨widerCertificateIsRejected.watch⟩, ⟨plmnOfMessagesIsChecked.watch⟩, ⟨checkUsesTheRightAnchor.watch⟩, ⟨mismatchesCanBeLogged.watch⟩, ⟨prinsHasATransportProtection.watch⟩, ⟨prinsTransportFollowsTheProfiles.watch⟩]
  scenario := securityCourse 1 controlConnectionUsesTls.respected ++
    securityCourse 2 directSeppsUseTls.respected ++
    securityCourse 3 routingIntermediariesLeaveTheChoice.respected ++
    securityCourse 4 servingIntermediariesNeedPrins.respected ++
    securityCourse 5 connectionsAreDistinct.respected ++
    securityCourse 6 forwardingGoesWithItsControl.respected ++
    securityCourse 7 widerCertificateIsRejected.respected ++
    securityCourse 8 plmnOfMessagesIsChecked.respected ++
    securityCourse 9 checkUsesTheRightAnchor.respected ++
    securityCourse 10 mismatchesCanBeLogged.respected ++
    securityCourse 11 prinsHasATransportProtection.respected ++
    securityCourse 12 prinsTransportFollowsTheProfiles.respected
  together := Or.inr (by decide +kernel)

def borderConnectionsSubject4 : Subject where
  title := "5G security: Negotiation of the parameters of PRINS over N32-c (33.501 13.2.2.1, 13.2.2.2)"
  members := [⟨controlConnectionCarriesTheParameters.watch⟩, ⟨parametersMayBeExchanged.watch⟩, ⟨initiatorOffersItsSuites.watch⟩, ⟨responderSelectsASuite.watch⟩, ⟨unsharedSuiteIsNotSelected.watch⟩, ⟨policiesGoBothWays.watch⟩, ⟨profileMayReplaceThePolicies.watch⟩, ⟨policiesOfThePeerAreStored.watch⟩, ⟨modificationPoliciesAreExchanged.watch⟩, ⟨intermediaryListsAreExchanged.watch⟩, ⟨signallingFollowsTheNegotiation.watch⟩, ⟨controlConnectionMayComeBack.watch⟩, ⟨responderOpensASecondConnection.watch⟩]
  scenario := securityCourse 1 controlConnectionCarriesTheParameters.respected ++
    securityCourse 2 parametersMayBeExchanged.respected ++
    securityCourse 3 initiatorOffersItsSuites.respected ++
    securityCourse 4 responderSelectsASuite.respected ++
    securityCourse 5 unsharedSuiteIsNotSelected.respected ++
    securityCourse 6 policiesGoBothWays.respected ++
    securityCourse 7 profileMayReplaceThePolicies.respected ++
    securityCourse 8 policiesOfThePeerAreStored.respected ++
    securityCourse 9 modificationPoliciesAreExchanged.respected ++
    securityCourse 10 intermediaryListsAreExchanged.respected ++
    securityCourse 11 signallingFollowsTheNegotiation.respected ++
    securityCourse 12 controlConnectionMayComeBack.respected ++
    securityCourse 13 responderOpensASecondConnection.respected
  together := Or.inr (by decide +kernel)

def borderConnectionsSubject5 : Subject where
  title := "5G security: Errors that a SEPP tells its peer (33.501 13.2.2.3)"
  members := [⟨errorIsToldToThePeer.watch⟩, ⟨errorGoesOverTheControlConnection.watch⟩, ⟨errorForIntermediariesGoesWithTheMessages.watch⟩, ⟨errorNamesTheMessages.watch⟩]
  scenario := securityCourse 1 errorIsToldToThePeer.respected ++
    securityCourse 2 errorGoesOverTheControlConnection.respected ++
    securityCourse 3 errorForIntermediariesGoesWithTheMessages.respected ++
    securityCourse 4 errorNamesTheMessages.respected
  together := Or.inr (by decide +kernel)

def borderConnectionsSubject6 : Subject where
  title := "5G security: The N32-f context (33.501 13.2.2.4)"
  members := [⟨contextHasItsParts.watch⟩, ⟨contextIdIsRandom.watch⟩, ⟨contextKnowsThePeer.watch⟩, ⟨contextHasItsSecurity.watch⟩, ⟨contextHasItsInformation.watch⟩, ⟨contextIdIdentifiesThePeer.watch⟩]
  scenario := securityCourse 1 contextHasItsParts.respected ++
    securityCourse 2 contextIdIsRandom.respected ++
    securityCourse 3 contextKnowsThePeer.respected ++
    securityCourse 4 contextHasItsSecurity.respected ++
    securityCourse 5 contextHasItsInformation.respected ++
    securityCourse 6 contextIdIdentifiesThePeer.respected
  together := Or.inr (by decide +kernel)

def protectionPoliciesSubject1 : Subject where
  title := "5G security: Protection policies: encryption by type of data, placement and modification (33.501 13.2.3)"
  members := [⟨policiesAreApplied.watch⟩, ⟨encryptionPolicyIsKept.watch⟩, ⟨encryptionPolicyHasItsTypes.watch⟩, ⟨partnersEncryptAlike.watch⟩, ⟨mappingTellsWhereTheDataAre.watch⟩, ⟨mappingNamesItsApi.watch⟩, ⟨mappingIsInTheSepp.watch⟩, ⟨modificationPolicyIsKept.watch⟩, ⟨modifiableElementsAreListed.watch⟩, ⟨pathsMayHaveWildcards.watch⟩]
  scenario := securityCourse 1 policiesAreApplied.respected ++
    securityCourse 2 encryptionPolicyIsKept.respected ++
    securityCourse 3 encryptionPolicyHasItsTypes.respected ++
    securityCourse 4 partnersEncryptAlike.respected ++
    securityCourse 5 mappingTellsWhereTheDataAre.respected ++
    securityCourse 6 mappingNamesItsApi.respected ++
    securityCourse 7 mappingIsInTheSepp.respected ++
    securityCourse 8 modificationPolicyIsKept.respected ++
    securityCourse 9 modifiableElementsAreListed.respected ++
    securityCourse 10 pathsMayHaveWildcards.respected
  together := Or.inr (by decide +kernel)

def protectionPoliciesSubject2 : Subject where
  title := "5G security: Protection policies: storage, precedence and comparison with those of a partner (33.501 13.2.3.4 to 13.2.3.6)"
  members := [⟨receivingPolicyCanBeStored.watch⟩, ⟨policiesCanBeConfigured.watch⟩, ⟨outgoingPoliciesAreSupported.watch⟩, ⟨incomingPoliciesAreSupported.watch⟩, ⟨partnerPolicyComesFirst.watch⟩, ⟨configuredPoliciesComeOverTheDefault.watch⟩, ⟨receivedPolicyIsCompared.watch⟩, ⟨mismatchOfPoliciesIsTold.watch⟩, ⟨matchingPolicyIsNoError.watch⟩]
  scenario := securityCourse 1 receivingPolicyCanBeStored.respected ++
    securityCourse 2 policiesCanBeConfigured.respected ++
    securityCourse 3 outgoingPoliciesAreSupported.respected ++
    securityCourse 4 incomingPoliciesAreSupported.respected ++
    securityCourse 5 partnerPolicyComesFirst.respected ++
    securityCourse 6 configuredPoliciesComeOverTheDefault.respected ++
    securityCourse 7 receivedPolicyIsCompared.respected ++
    securityCourse 8 mismatchOfPoliciesIsTold.respected ++
    securityCourse 9 matchingPolicyIsNoError.respected
  together := Or.inr (by decide +kernel)

def prinsMessagesSubject1 : Subject where
  title := "5G security: PRINS: the way of a message through the sending SEPP (33.501 13.2.4.1, 13.2.4.4.0, 13.2.4.8)"
  members := [⟨messageIsPreparedForN32.watch⟩, ⟨encryptionIsEndToEnd.watch⟩, ⟨encryptedElementsAreNowhereInClear.watch⟩]
  scenario := securityCourse 1 messageIsPreparedForN32.respected ++
    securityCourse 2 encryptionIsEndToEnd.respected ++
    securityCourse 3 encryptedElementsAreNowhereInClear.respected
  together := Or.inr (by decide +kernel)

def prinsMessagesSubject2 : Subject where
  title := "5G security: PRINS: the reformatted message (33.501 13.2.4.2, 13.2.4.3)"
  members := [⟨messageBecomesTwoObjects.watch⟩, ⟨clearPartHasNoSecret.watch⟩, ⟨clearPartHasItsObjects.watch⟩, ⟨pathIsSplit.watch⟩, ⟨secretValuesMove.watch⟩, ⟨metadataAreGiven.watch⟩, ⟨authorizedIntermediaryIsNamed.watch⟩, ⟨messageIdIsOfTheTransaction.watch⟩]
  scenario := securityCourse 1 messageBecomesTwoObjects.respected ++
    securityCourse 2 clearPartHasNoSecret.respected ++
    securityCourse 3 clearPartHasItsObjects.respected ++
    securityCourse 4 pathIsSplit.respected ++
    securityCourse 5 secretValuesMove.respected ++
    securityCourse 6 metadataAreGiven.respected ++
    securityCourse 7 authorizedIntermediaryIsNamed.respected ++
    securityCourse 8 messageIdIsOfTheTransaction.respected
  together := Or.inr (by decide +kernel)

def prinsMessagesSubject3 : Subject where
  title := "5G security: PRINS: JWE, the N32-f keys and the nonces (33.501 13.2.4.4, 13.2.2.2, 13.2.4.9)"
  members := [⟨jweHasItsInputs.watch⟩, ⟨jweHasItsForm.watch⟩, ⟨jweFollowsItsProfile.watch⟩, ⟨masterKeyIsExported.watch⟩, ⟨exporterHasItsArguments.watch⟩, ⟨twoPairsOfKeysAreDerived.watch⟩, ⟨onlyTheExpansionIsUsed.watch⟩, ⟨labelsFollowTheClient.watch⟩, ⟨otherLabelsAreNotUsed.watch⟩, ⟨reusedSecretNeedsANewContext.watch⟩, ⟨countersAreKept.watch⟩]
  scenario := securityCourse 1 jweHasItsInputs.respected ++
    securityCourse 2 jweHasItsForm.respected ++
    securityCourse 3 jweFollowsItsProfile.respected ++
    securityCourse 4 masterKeyIsExported.respected ++
    securityCourse 5 exporterHasItsArguments.respected ++
    securityCourse 6 twoPairsOfKeysAreDerived.respected ++
    securityCourse 7 onlyTheExpansionIsUsed.respected ++
    securityCourse 8 labelsFollowTheClient.respected ++
    securityCourse 9 otherLabelsAreNotUsed.respected ++
    securityCourse 10 reusedSecretNeedsANewContext.respected ++
    securityCourse 11 countersAreKept.respected
  together := Or.inr (by decide +kernel)

def prinsMessagesSubject4 : Subject where
  title := "5G security: PRINS: what a Roaming Intermediary adds to a message (33.501 13.2.3.4, 13.2.4.5, 13.2.4.6)"
  members := [⟨intermediaryMayModify.watch⟩, ⟨modificationsFollowThePolicy.watch⟩, ⟨onlyTwoIntermediariesModify.watch⟩, ⟨intermediariesHaveTheirOrder.watch⟩, ⟨encryptedElementsStayInPlace.watch⟩, ⟨firstIntermediaryRecordsItsChanges.watch⟩, ⟨secondIntermediaryBuildsOnTheFirst.watch⟩, ⟨recordIsMadeInEveryCase.watch⟩, ⟨recordIsSignedAndAppended.watch⟩, ⟨signatureHasItsForm.watch⟩, ⟨signatureFollowsItsProfile.watch⟩, ⟨signatureIsEs256.watch⟩, ⟨hubErrorHasItsElements.watch⟩, ⟨hubErrorHasNothingElse.watch⟩]
  scenario := securityCourse 1 intermediaryMayModify.respected ++
    securityCourse 2 modificationsFollowThePolicy.respected ++
    securityCourse 3 onlyTwoIntermediariesModify.respected ++
    securityCourse 4 intermediariesHaveTheirOrder.respected ++
    securityCourse 5 encryptedElementsStayInPlace.respected ++
    securityCourse 6 firstIntermediaryRecordsItsChanges.respected ++
    securityCourse 7 secondIntermediaryBuildsOnTheFirst.respected ++
    securityCourse 8 recordIsMadeInEveryCase.respected ++
    securityCourse 9 recordIsSignedAndAppended.respected ++
    securityCourse 10 signatureHasItsForm.respected ++
    securityCourse 11 signatureFollowsItsProfile.respected ++
    securityCourse 12 signatureIsEs256.respected ++
    securityCourse 13 hubErrorHasItsElements.respected ++
    securityCourse 14 hubErrorHasNothingElse.respected
  together := Or.inr (by decide +kernel)

def prinsMessagesSubject5 : Subject where
  title := "5G security: PRINS: what the receiving SEPP verifies (33.501 13.2.4.7, 13.2.4.8)"
  members := [⟨hubErrorIsRecognized.watch⟩, ⟨contextGivesTheKey.watch⟩, ⟨messageIsDecrypted.watch⟩, ⟨wrongTagGivesNoPlaintext.watch⟩, ⟨valuesArePutBack.watch⟩, ⟨signaturesAreVerified.watch⟩, ⟨onlyEs256IsAccepted.watch⟩, ⟨modificationsAreHeldAgainstThePolicies.watch⟩, ⟨permittedPatchesAreApplied.watch⟩, ⟨forbiddenPatchesAreNotApplied.watch⟩, ⟨basicRulesAlwaysHold.watch⟩, ⟨plmnOfTheMessageIsVerified.watch⟩, ⟨plmnIsHeldAgainstTheAnchor.watch⟩, ⟨messageIsDelivered.watch⟩, ⟨hubErrorIsVerified.watch⟩, ⟨requestMayBeSentAgain.watch⟩, ⟨requestChangesWithThePolicyOnly.watch⟩]
  scenario := securityCourse 1 hubErrorIsRecognized.respected ++
    securityCourse 2 contextGivesTheKey.respected ++
    securityCourse 3 messageIsDecrypted.respected ++
    securityCourse 4 wrongTagGivesNoPlaintext.respected ++
    securityCourse 5 valuesArePutBack.respected ++
    securityCourse 6 signaturesAreVerified.respected ++
    securityCourse 7 onlyEs256IsAccepted.respected ++
    securityCourse 8 modificationsAreHeldAgainstThePolicies.respected ++
    securityCourse 9 permittedPatchesAreApplied.respected ++
    securityCourse 10 forbiddenPatchesAreNotApplied.respected ++
    securityCourse 11 basicRulesAlwaysHold.respected ++
    securityCourse 12 plmnOfTheMessageIsVerified.respected ++
    securityCourse 13 plmnIsHeldAgainstTheAnchor.respected ++
    securityCourse 14 messageIsDelivered.respected ++
    securityCourse 15 hubErrorIsVerified.respected ++
    securityCourse 16 requestMayBeSentAgain.respected ++
    securityCourse 17 requestChangesWithThePolicyOnly.respected
  together := Or.inr (by decide +kernel)

def tokenGrantsSubject1 : Subject where
  title := "5G security: Access tokens: roles and registration (33.501 13.4.1.0, 13.4.1.1.1, 13.4.1.1A, 13.4.1.2.1)"
  members := [⟨tokensAreSupported.watch⟩, ⟨oauthHasItsRoles.watch⟩, ⟨notificationsNeedNoToken.watch⟩, ⟨clientMayRegisterByTheService.watch⟩, ⟨clientIdIsTheInstance.watch⟩, ⟨producerRegistersByTheService.watch⟩, ⟨producerMayGiveAdditionalScopes.watch⟩, ⟨registrationIsAnswered.watch⟩]
  scenario := securityCourse 1 tokensAreSupported.respected ++
    securityCourse 2 oauthHasItsRoles.respected ++
    securityCourse 3 notificationsNeedNoToken.respected ++
    securityCourse 4 clientMayRegisterByTheService.respected ++
    securityCourse 5 clientIdIsTheInstance.respected ++
    securityCourse 6 producerRegistersByTheService.respected ++
    securityCourse 7 producerMayGiveAdditionalScopes.respected ++
    securityCourse 8 registrationIsAnswered.respected
  together := Or.inr (by decide +kernel)

def tokenGrantsSubject2 : Subject where
  title := "5G security: Access tokens: the request of the consumer (33.501 13.4.1.1.2, 13.4.1.1.3, 13.4.1.1A, 13.4.1.2.2)"
  members := [⟨tokenIsRequestedFromTheOwnNrf.watch⟩, ⟨requestMayNarrowTheProducers.watch⟩, ⟨requestMayTellMoreOfTheConsumer.watch⟩, ⟨requestMayHaveAdditionalScopes.watch⟩, ⟨tokenMayBeStored.watch⟩, ⟨tokenIsNotReusedElsewhere.watch⟩]
  scenario := securityCourse 1 tokenIsRequestedFromTheOwnNrf.respected ++
    securityCourse 2 requestMayNarrowTheProducers.respected ++
    securityCourse 3 requestMayTellMoreOfTheConsumer.respected ++
    securityCourse 4 requestMayHaveAdditionalScopes.respected ++
    securityCourse 5 tokenMayBeStored.respected ++
    securityCourse 6 tokenIsNotReusedElsewhere.respected
  together := Or.inr (by decide +kernel)

def tokenGrantsSubject3 : Subject where
  title := "5G security: Access tokens: what the NRF verifies and grants (33.501 13.4.1.1.2, 13.4.1.2.2)"
  members := [⟨nrfVerifiesTheRequest.watch⟩, ⟨falseRequestStops.watch⟩, ⟨nrfChecksTheAuthorization.watch⟩, ⟨nrfLooksAtTheSlices.watch⟩, ⟨authorizedConsumerGetsAToken.watch⟩, ⟨unauthorizedConsumerGetsNoToken.watch⟩, ⟨refusalIsAnOauthError.watch⟩, ⟨tokenFollowsItsProfile.watch⟩, ⟨unregisteredClientCanGetAToken.watch⟩, ⟨claimsMayRestrictTheToken.watch⟩]
  scenario := securityCourse 1 nrfVerifiesTheRequest.respected ++
    securityCourse 2 falseRequestStops.respected ++
    securityCourse 3 nrfChecksTheAuthorization.respected ++
    securityCourse 4 nrfLooksAtTheSlices.respected ++
    securityCourse 5 authorizedConsumerGetsAToken.respected ++
    securityCourse 6 unauthorizedConsumerGetsNoToken.respected ++
    securityCourse 7 refusalIsAnOauthError.respected ++
    securityCourse 8 tokenFollowsItsProfile.respected ++
    securityCourse 9 unregisteredClientCanGetAToken.respected ++
    securityCourse 10 claimsMayRestrictTheToken.respected
  together := Or.inr (by decide +kernel)

def tokenGrantsSubject4 : Subject where
  title := "5G security: Access tokens: several NRFs, interconnection and roaming (33.501 13.4.1.1.3, 13.4.1.1A, 13.4.1.2.2)"
  members := [⟨consumerIsAuthenticatedByItsNrf.watch⟩, ⟨requestMayGoToAnotherNrf.watch⟩, ⟨requestIsNotForwardedUnverified.watch⟩, ⟨requestReachesTheNrfOfTheProducer.watch⟩, ⟨localNrfIssuesTheToken.watch⟩, ⟨forwardingNrfIsTrusted.watch⟩, ⟨requestGoesToTheOtherNetwork.watch⟩, ⟨answerGoesBackToTheConsumer.watch⟩]
  scenario := securityCourse 1 consumerIsAuthenticatedByItsNrf.respected ++
    securityCourse 2 requestMayGoToAnotherNrf.respected ++
    securityCourse 3 requestIsNotForwardedUnverified.respected ++
    securityCourse 4 requestReachesTheNrfOfTheProducer.respected ++
    securityCourse 5 localNrfIssuesTheToken.respected ++
    securityCourse 6 forwardingNrfIsTrusted.respected ++
    securityCourse 7 requestGoesToTheOtherNetwork.respected ++
    securityCourse 8 answerGoesBackToTheConsumer.respected
  together := Or.inr (by decide +kernel)

def tokenGrantsSubject5 : Subject where
  title := "5G security: Access tokens: the service request and the checks of the producer (33.501 13.4.1.1.2, 13.4.1.2.2)"
  members := [⟨serviceRequestHasTheToken.watch⟩, ⟨bothEndsAuthenticate.watch⟩, ⟨producerAuthenticatesTheConsumer.watch⟩, ⟨scopesMayBeDiscovered.watch⟩, ⟨issuerAndIntegrityAreVerified.watch⟩, ⟨claimsAreVerified.watch⟩, ⟨moreMayBeVerified.watch⟩, ⟨validTokenOpensTheService.watch⟩, ⟨invalidTokenIsRefused.watch⟩, ⟨invalidTokenOpensNothing.watch⟩, ⟨networkOfTheProducerIsVerified.watch⟩, ⟨networkOfTheConsumerIsVerified.watch⟩, ⟨contextMayServeForTheCheck.watch⟩]
  scenario := securityCourse 1 serviceRequestHasTheToken.respected ++
    securityCourse 2 bothEndsAuthenticate.respected ++
    securityCourse 3 producerAuthenticatesTheConsumer.respected ++
    securityCourse 4 scopesMayBeDiscovered.respected ++
    securityCourse 5 issuerAndIntegrityAreVerified.respected ++
    securityCourse 6 claimsAreVerified.respected ++
    securityCourse 7 moreMayBeVerified.respected ++
    securityCourse 8 validTokenOpensTheService.respected ++
    securityCourse 9 invalidTokenIsRefused.respected ++
    securityCourse 10 invalidTokenOpensNothing.respected ++
    securityCourse 11 networkOfTheProducerIsVerified.respected ++
    securityCourse 12 networkOfTheConsumerIsVerified.respected ++
    securityCourse 13 contextMayServeForTheCheck.respected
  together := Or.inr (by decide +kernel)

def indirectAccessSubject1 : Subject where
  title := "5G security: Client credentials assertions (33.501 13.3.8)"
  members := [⟨assertionHasItsSignature.watch⟩, ⟨assertionStaysInTheNetwork.watch⟩, ⟨receiverVerifiesTheAssertion.watch⟩, ⟨nrfVerifiesTheTimeOfIssue.watch⟩, ⟨producerMayVerifyTheTimeOfIssue.watch⟩]
  scenario := securityCourse 1 assertionHasItsSignature.respected ++
    securityCourse 2 assertionStaysInTheNetwork.respected ++
    securityCourse 3 receiverVerifiesTheAssertion.respected ++
    securityCourse 4 nrfVerifiesTheTimeOfIssue.respected ++
    securityCourse 5 producerMayVerifyTheTimeOfIssue.respected
  together := Or.inr (by decide +kernel)

def indirectAccessSubject2 : Subject where
  title := "5G security: Tokens in indirect communication without delegated discovery (33.501 13.4.1.3.1)"
  members := [⟨producerMayBeDiscoveredFirst.watch⟩, ⟨directTokenRequestFollowsItsProcedure.watch⟩, ⟨knownProducerMayBeNamed.watch⟩, ⟨tokenRequestGoesThroughTheScp.watch⟩, ⟨tokenRequestMayHaveAnAssertion.watch⟩, ⟨assertionForTheNrfNamesIt.watch⟩, ⟨producerIsDiscoveredThroughTheScp.watch⟩, ⟨indirectRequestHasTheToken.watch⟩, ⟨indirectRequestMayHaveAnAssertion.watch⟩, ⟨assertionNamesItsReaders.watch⟩]
  scenario := securityCourse 1 producerMayBeDiscoveredFirst.respected ++
    securityCourse 2 directTokenRequestFollowsItsProcedure.respected ++
    securityCourse 3 knownProducerMayBeNamed.respected ++
    securityCourse 4 tokenRequestGoesThroughTheScp.respected ++
    securityCourse 5 tokenRequestMayHaveAnAssertion.respected ++
    securityCourse 6 assertionForTheNrfNamesIt.respected ++
    securityCourse 7 producerIsDiscoveredThroughTheScp.respected ++
    securityCourse 8 indirectRequestHasTheToken.respected ++
    securityCourse 9 indirectRequestMayHaveAnAssertion.respected ++
    securityCourse 10 assertionNamesItsReaders.respected
  together := Or.inr (by decide +kernel)

def indirectAccessSubject3 : Subject where
  title := "5G security: Tokens in indirect communication with delegated discovery: the consumer (33.501 13.4.1.3.2)"
  members := [⟨delegatedRequestGoesToTheScp.watch⟩, ⟨delegatedRequestMayHaveMore.watch⟩, ⟨delegatedAssertionNamesBothReaders.watch⟩]
  scenario := securityCourse 1 delegatedRequestGoesToTheScp.respected ++
    securityCourse 2 delegatedRequestMayHaveMore.respected ++
    securityCourse 3 delegatedAssertionNamesBothReaders.respected
  together := Or.inr (by decide +kernel)

def indirectAccessSubject4 : Subject where
  title := "5G security: Tokens in indirect communication: the SCP (33.501 13.4.1.3)"
  members := [⟨scpForwardsTheTokenRequest.watch⟩, ⟨scpForwardsTheServiceRequest.watch⟩, ⟨scpMayDiscoverTheProducer.watch⟩, ⟨scpRequestsAToken.watch⟩, ⟨scpSendsTheTokenOn.watch⟩, ⟨scpMayPassTheAssertionOn.watch⟩, ⟨scpMayPassTheAssertionWithTheService.watch⟩, ⟨scpMayPassTheDelegatedAssertion.watch⟩, ⟨scpReturnsTheToken.watch⟩, ⟨scpReturnsTheResponse.watch⟩, ⟨scpMayGiveTheToken.watch⟩]
  scenario := securityCourse 1 scpForwardsTheTokenRequest.respected ++
    securityCourse 2 scpForwardsTheServiceRequest.respected ++
    securityCourse 3 scpMayDiscoverTheProducer.respected ++
    securityCourse 4 scpRequestsAToken.respected ++
    securityCourse 5 scpSendsTheTokenOn.respected ++
    securityCourse 6 scpMayPassTheAssertionOn.respected ++
    securityCourse 7 scpMayPassTheAssertionWithTheService.respected ++
    securityCourse 8 scpMayPassTheDelegatedAssertion.respected ++
    securityCourse 9 scpReturnsTheToken.respected ++
    securityCourse 10 scpReturnsTheResponse.respected ++
    securityCourse 11 scpMayGiveTheToken.respected
  together := Or.inr (by decide +kernel)

def indirectAccessSubject5 : Subject where
  title := "5G security: Tokens in indirect communication: the NRF and the producer (33.501 13.4.1.3)"
  members := [⟨nrfAuthenticatesThroughTheScp.watch⟩, ⟨nrfIssuesThroughTheScp.watch⟩, ⟨nrfNeedsBothConditions.watch⟩, ⟨producerAuthenticatesThroughTheScp.watch⟩, ⟨producerServesThroughTheScp.watch⟩, ⟨producerNeedsBothChecks.watch⟩]
  scenario := securityCourse 1 nrfAuthenticatesThroughTheScp.respected ++
    securityCourse 2 nrfIssuesThroughTheScp.respected ++
    securityCourse 3 nrfNeedsBothConditions.respected ++
    securityCourse 4 producerAuthenticatesThroughTheScp.respected ++
    securityCourse 5 producerServesThroughTheScp.respected ++
    securityCourse 6 producerNeedsBothChecks.respected
  together := Or.inr (by decide +kernel)

def indirectAccessSubject6 : Subject where
  title := "5G security: Tokens when subscriptions move between two AMFs or two NWDAFs (33.501 13.4.1.4)"
  members := [⟨subscriptionsMoveWithTheContext.watch⟩, ⟨tokenMayMoveWithTheSubscription.watch⟩, ⟨targetAuthorizesTheSubscription.watch⟩, ⟨targetMayUseTheToken.watch⟩]
  scenario := securityCourse 1 subscriptionsMoveWithTheContext.respected ++
    securityCourse 2 tokenMayMoveWithTheSubscription.respected ++
    securityCourse 3 targetAuthorizesTheSubscription.respected ++
    securityCourse 4 targetMayUseTheToken.respected
  together := Or.inr (by decide +kernel)

def indirectAccessSubject7 : Subject where
  title := "5G security: Tokens in indirect communication between networks (33.501 13.4.1.5)"
  members := [⟨sourceNrfForwardsTheRequest.watch⟩, ⟨sourceNrfDoesNotAuthorize.watch⟩, ⟨targetNrfAuthorizes.watch⟩, ⟨sourceScpReachesTheProducer.watch⟩, ⟨scpsPassTheRequestOn.watch⟩]
  scenario := securityCourse 1 sourceNrfForwardsTheRequest.respected ++
    securityCourse 2 sourceNrfDoesNotAuthorize.respected ++
    securityCourse 3 targetNrfAuthorizes.respected ++
    securityCourse 4 sourceScpReachesTheProducer.respected ++
    securityCourse 5 scpsPassTheRequestOn.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
