import FiveG.Amf.Meanings
import FiveG.Amf.ObjectNotes
import FiveG.Amf.MessageObjects
import FiveG.Amf.ContextObjects

/-! The subjects of the rules on the data types of the communication service of the AMF. Each subject has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Amf
open FiveG.Sbi

def flagsOfMessagesSubject : Subject where
  title := "5G AMF communication: meaning of the flags of messages"
  members := [⟨flagsOfMessagesAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfMessagesAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 flagsOfMessagesAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 flagsOfMessagesAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

def flagsOfContextsSubject : Subject where
  title := "5G AMF communication: meaning of the flags of a UE context"
  members := [⟨flagsOfContextsAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfContextsAreReadWithTheirMeaning.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 flagsOfContextsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 flagsOfContextsAreReadWithTheirMeaning.respected
  together := Or.inr (by decide +kernel)

def valuesOfMessagesSubject : Subject where
  title := "5G AMF communication: enumerations of messages"
  members := [⟨valuesOfMessagesAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfMessagesAreReadWithTheirMeaning.watch⟩, ⟨valuesOfMessagesAreInTheirTable.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfMessagesAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 valuesOfMessagesAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 valuesOfMessagesAreInTheirTable.respected
  together := Or.inr (by decide +kernel)

def valuesOfContextsSubject : Subject where
  title := "5G AMF communication: enumerations of a UE context"
  members := [⟨valuesOfContextsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfContextsAreReadWithTheirMeaning.watch⟩, ⟨valuesOfContextsAreInTheirTable.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfContextsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 valuesOfContextsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 valuesOfContextsAreInTheirTable.respected
  together := Or.inr (by decide +kernel)

def otherMeaningsSubject : Subject where
  title := "5G AMF communication: simple types, causes and absent attributes"
  members := [⟨absencesAndCausesAreWrittenWithTheirMeaning.watch⟩, ⟨absencesAndCausesAreReadWithTheirMeaning.watch⟩, ⟨simpleTypesHaveTheirForm.watch⟩, ⟨encodedElementsAreThoseOfTheirType.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 absencesAndCausesAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 absencesAndCausesAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 simpleTypesHaveTheirForm.respected ++ SmPolicy.courseOfPolicyValue 4 encodedElementsAreThoseOfTheirType.respected
  together := Or.inr (by decide +kernel)

def valuesInCasesSubject : Subject where
  title := "5G AMF communication: values that a case asks for"
  members := [⟨valuesDueInACaseAreGiven.watch⟩, ⟨synchronisedSubscriptionShouldSayTrue.watch⟩, ⟨indicationOfTheRanHasNoMessageNumbers.watch⟩, ⟨failureWithoutLocationHasADummyUri.watch⟩,
    ⟨throttlingLastsLessThanTenMinutes.watch⟩, ⟨registrationRequestHasItsClass.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesDueInACaseAreGiven.respected ++ SmPolicy.courseOfPolicyValue 2 synchronisedSubscriptionShouldSayTrue.respected ++ SmPolicy.courseOfPolicyValue 3
    indicationOfTheRanHasNoMessageNumbers.respected ++ SmPolicy.courseOfPolicyValue 4 failureWithoutLocationHasADummyUri.respected ++ SmPolicy.courseOfPolicyValue 5
    throttlingLastsLessThanTenMinutes.respected ++ SmPolicy.courseOfPolicyValue 6 registrationRequestHasItsClass.respected
  together := Or.inr (by decide +kernel)

def insideObjectsSubject : Subject where
  title := "5G AMF communication: bonds, exclusions and keys of maps"
  members := [⟨attributesOfCommObjectsKeepTheirBonds.watch⟩, ⟨innerObjectsLeaveOutWhatIsShutOut.watch⟩, ⟨commMapsAreKeyedByTheirEntries.watch⟩, ⟨nodesAreOfTheirKind.watch⟩, ⟨sameArpMayBeInBothLists.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 attributesOfCommObjectsKeepTheirBonds.respected ++ SmPolicy.courseOfPolicyValue 2 innerObjectsLeaveOutWhatIsShutOut.respected ++ SmPolicy.courseOfPolicyValue 3
    commMapsAreKeyedByTheirEntries.respected ++ SmPolicy.courseOfPolicyValue 4 nodesAreOfTheirKind.respected ++ SmPolicy.courseOfPolicyValue 5 sameArpMayBeInBothLists.respected
  together := Or.inr (by decide +kernel)

def n2ContentSubject : Subject where
  title := "5G AMF communication: content of N2 information"
  members := [⟨namedElementsAreInTheirAttribute.watch⟩, ⟨classesMayEncodeTheirElements.watch⟩, ⟨contentTellsItsKind.watch⟩, ⟨classesEncodeTheirMessages.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 namedElementsAreInTheirAttribute.respected ++ SmPolicy.courseOfPolicyValue 2 classesMayEncodeTheirElements.respected ++ SmPolicy.courseOfPolicyValue 3
    contentTellsItsKind.respected ++ SmPolicy.courseOfPolicyValue 4 classesEncodeTheirMessages.respected
  together := Or.inr (by decide +kernel)

def dataNetworksAndBindingsSubject : Subject where
  title := "5G AMF communication: data networks, SMF identities, bindings and absences"
  members := [⟨dnnOfAHomeRoutedSessionIsFull.watch⟩, ⟨otherDnnShouldBeFull.watch⟩, ⟨shortDnnBelongsToTheServingNetwork.watch⟩, ⟨sessionMessageNamesItsSmf.watch⟩, ⟨releaseInTheOldAccessNamesIt.watch⟩,
    ⟨bindingsAreWrittenAsInTheirHeader.watch⟩, ⟨accessTokenIsACompactJws.watch⟩, ⟨silenceOnASessionSaysNothing.watch⟩, ⟨subscriptionWithoutSourcesIsForAll.watch⟩,
    ⟨areaOfValidityJoinsBothLists.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 dnnOfAHomeRoutedSessionIsFull.respected ++ SmPolicy.courseOfPolicyValue 2 otherDnnShouldBeFull.respected ++ SmPolicy.courseOfPolicyConclusion 3
    shortDnnBelongsToTheServingNetwork.respected ++ SmPolicy.courseOfPolicyValue 4 sessionMessageNamesItsSmf.respected ++ SmPolicy.courseOfPolicyValue 5 releaseInTheOldAccessNamesIt.respected ++
    SmPolicy.courseOfPolicyValue 6 bindingsAreWrittenAsInTheirHeader.respected ++ SmPolicy.courseOfPolicyValue 7 accessTokenIsACompactJws.respected ++ SmPolicy.courseOfPolicyConclusion 8
    silenceOnASessionSaysNothing.respected ++ SmPolicy.courseOfPolicyConclusion 9 subscriptionWithoutSourcesIsForAll.respected ++ SmPolicy.courseOfPolicyConclusion 10
    areaOfValidityJoinsBothLists.respected
  together := Or.inr (by decide +kernel)

def noticesSubject : Subject where
  title := "5G AMF communication: types of subscriptions and notifications"
  members := [⟨objectsOfNoticesHaveTheirAttributes.watch⟩, ⟨neededAttributesOfNoticesAreGiven.watch⟩, ⟨attributesOfNoticesStayInTheirCase.watch⟩, ⟨attributesOfNoticesMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfNoticesMayBeGiven.watch⟩, ⟨recommendedAttributesOfNoticesAreGiven.watch⟩, ⟨attributesOfNoticesSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfNoticesHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfNoticesAreGiven.respected ++ SmPolicy.courseOfPolicyValue 3
    attributesOfNoticesStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfNoticesMayBeGivenInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 5
    optionalAttributesOfNoticesMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfNoticesAreGiven.respected ++ SmPolicy.courseOfPolicyValue 7
    attributesOfNoticesSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def transfersSubject : Subject where
  title := "5G AMF communication: types of message transfers"
  members := [⟨objectsOfTransfersHaveTheirAttributes.watch⟩, ⟨neededAttributesOfTransfersAreGiven.watch⟩, ⟨attributesOfTransfersStayInTheirCase.watch⟩, ⟨attributesOfTransfersMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfTransfersMayBeGiven.watch⟩, ⟨recommendedAttributesOfTransfersAreGiven.watch⟩, ⟨attributesOfTransfersSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfTransfersHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfTransfersAreGiven.respected ++ SmPolicy.courseOfPolicyValue
    3 attributesOfTransfersStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfTransfersMayBeGivenInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 5
    optionalAttributesOfTransfersMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfTransfersAreGiven.respected ++ SmPolicy.courseOfPolicyValue 7
    attributesOfTransfersSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def n2InformationSubject : Subject where
  title := "5G AMF communication: types of N2 information"
  members := [⟨objectsOfInformationHaveTheirAttributes.watch⟩, ⟨neededAttributesOfInformationAreGiven.watch⟩, ⟨attributesOfInformationStayInTheirCase.watch⟩,
    ⟨attributesOfInformationMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfInformationMayBeGiven.watch⟩, ⟨recommendedAttributesOfInformationAreGiven.watch⟩,
    ⟨attributesOfInformationSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfInformationHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfInformationAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfInformationStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfInformationMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfInformationMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfInformationAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfInformationSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def contextRequestsSubject : Subject where
  title := "5G AMF communication: types of requests on a context"
  members := [⟨objectsOfContextRequestsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfContextRequestsAreGiven.watch⟩, ⟨attributesOfContextRequestsStayInTheirCase.watch⟩,
    ⟨optionalAttributesOfContextRequestsMayBeGiven.watch⟩, ⟨attributesOfContextRequestsSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfContextRequestsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfContextRequestsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfContextRequestsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 optionalAttributesOfContextRequestsMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfContextRequestsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def ueContextsSubject : Subject where
  title := "5G AMF communication: types of the context of a UE"
  members := [⟨objectsOfUeContextsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfUeContextsAreGiven.watch⟩, ⟨attributesOfUeContextsStayInTheirCase.watch⟩,
    ⟨attributesOfUeContextsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfUeContextsMayBeGiven.watch⟩, ⟨recommendedAttributesOfUeContextsAreGiven.watch⟩,
    ⟨attributesOfUeContextsSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfUeContextsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfUeContextsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfUeContextsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfUeContextsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfUeContextsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfUeContextsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfUeContextsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def sessionContextsSubject : Subject where
  title := "5G AMF communication: types of mobility and session contexts"
  members := [⟨objectsOfSessionsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfSessionsAreGiven.watch⟩, ⟨attributesOfSessionsStayInTheirCase.watch⟩, ⟨attributesOfSessionsMayBeGivenInTheirCase.watch⟩,
    ⟨optionalAttributesOfSessionsMayBeGiven.watch⟩, ⟨attributesOfSessionsSayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfSessionsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfSessionsAreGiven.respected ++ SmPolicy.courseOfPolicyValue 3
    attributesOfSessionsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfSessionsMayBeGivenInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 5
    optionalAttributesOfSessionsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfSessionsSayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
