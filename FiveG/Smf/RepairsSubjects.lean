import FiveG.Smf.RepairsObjects
import FiveG.Smf.RepairsEncodings
import FiveG.Smf.RepairsMessages

/-! The subjects of the rules that the first readings of the PDU session service of the SMF asked for. Each subject has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfMessage courseOfAmfDeed)

def repairedPresenceSubject : Subject where
  title := "5G SMF PDU sessions: attributes free otherwise, true flags and causes"
  members := [⟨attributesMayBeThereOtherwise.watch⟩, ⟨tunnelMayHaveBothAddresses.watch⟩, ⟨amfMayTellThatEpsIsNotPossible.watch⟩, ⟨furtherNeededFlagsSayTrue.watch⟩, ⟨sessionErrorsGiveACause.watch⟩, ⟨missedSecurityIsNamed.watch⟩, ⟨ladnPresenceIsInOrOut.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 attributesMayBeThereOtherwise.respected ++ SmPolicy.courseOfPolicyValue 2 tunnelMayHaveBothAddresses.respected ++ SmPolicy.courseOfPolicyValue 3 amfMayTellThatEpsIsNotPossible.respected ++
    SmPolicy.courseOfPolicyValue 4 furtherNeededFlagsSayTrue.respected ++ SmPolicy.courseOfPolicyValue 5 sessionErrorsGiveACause.respected ++ SmPolicy.courseOfPolicyValue 6 missedSecurityIsNamed.respected ++
    SmPolicy.courseOfPolicyValue 7 ladnPresenceIsInOrOut.respected
  together := Or.inr (by decide +kernel)

def repairedValuesSubject : Subject where
  title := "5G SMF PDU sessions: values for a case"
  members := [⟨causeForTheUeIsTwoDigits.watch⟩, ⟨smfBindingIsWrittenAsInItsHeader.watch⟩, ⟨furtherAnchorsHaveTheirSets.watch⟩, ⟨otherPriorityLevelIsGiven.watch⟩, ⟨requestForMultiAccessBecomesAFlag.watch⟩, ⟨pairWithoutRsnGivesNone.watch⟩, ⟨unknownSupportStaysBetweenSmfs.watch⟩, ⟨updatedNeedsAFeature.watch⟩, ⟨decisionsStayWithinTheirCase.watch⟩, ⟨silenceOnBitRateChangesNothing.watch⟩, ⟨elementsForTheUeKeepTheirLayout.watch⟩, ⟨dnsSecurityIsALongContainer.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 causeForTheUeIsTwoDigits.respected ++ SmPolicy.courseOfPolicyValue 2 smfBindingIsWrittenAsInItsHeader.respected ++ SmPolicy.courseOfPolicyValue 3 furtherAnchorsHaveTheirSets.respected ++
    SmPolicy.courseOfPolicyValue 4 otherPriorityLevelIsGiven.respected ++ SmPolicy.courseOfPolicyValue 5 requestForMultiAccessBecomesAFlag.respected ++ SmPolicy.courseOfPolicyValue 6 pairWithoutRsnGivesNone.respected ++
    SmPolicy.courseOfPolicyValue 7 unknownSupportStaysBetweenSmfs.respected ++ SmPolicy.courseOfPolicyValue 8 updatedNeedsAFeature.respected ++ SmPolicy.courseOfPolicyValue 9 decisionsStayWithinTheirCase.respected ++
    SmPolicy.courseOfPolicyConclusion 10 silenceOnBitRateChangesNothing.respected ++ SmPolicy.courseOfPolicyValue 11 elementsForTheUeKeepTheirLayout.respected ++ SmPolicy.courseOfPolicyValue 12 dnsSecurityIsALongContainer.respected
  together := Or.inr (by decide +kernel)

def repairedMessagesSubject : Subject where
  title := "5G SMF PDU sessions: visited sessions, origins and timers"
  members := [⟨visitedSessionHasTwoOperations.watch⟩, ⟨newContextHasItsUriWithinTheNetwork.watch⟩, ⟨commonTypesComeFromTheirSpecification.watch⟩, ⟨visitedSmfMayUseTheseTimers.watch⟩]
  scenario := courseOfAmfMessage 1 visitedSessionHasTwoOperations.respected ++ courseOfAmfMessage 2 newContextHasItsUriWithinTheNetwork.respected ++ courseOfAmfDeed 3 commonTypesComeFromTheirSpecification.respected ++
    courseOfAmfDeed 4 visitedSmfMayUseTheseTimers.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
