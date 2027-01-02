import FiveG.SmPolicy.Deletion

/-! The subjects of `FiveG/SmPolicy/Deletion.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def deletionDeletionSubject : Subject where
  title := "5G session policies: deletion: deletion"
  members := [⟨deletionServesItsProcedures.watch⟩, ⟨endedPolicyIsDeleted.watch⟩, ⟨deletionIsAPostOnDelete.watch⟩, ⟨reportsOfTheDeletionAreTyped.watch⟩, ⟨deletionSaysWhatIsKnown.watch⟩,
    ⟨acceptedDeletionIsAnswered.watch⟩, ⟨deletedPolicyIsRemoved.watch⟩]
  scenario := courseOfPolicyDeed 1 deletionServesItsProcedures.respected ++ courseOfPolicyDeed 2 endedPolicyIsDeleted.respected ++ courseOfPolicyMessage 3 deletionIsAPostOnDelete.respected ++
    courseOfPolicyMessage 4 reportsOfTheDeletionAreTyped.respected ++ courseOfPolicyValue 5 deletionSaysWhatIsKnown.respected ++
    courseOfPolicyMessage 6 acceptedDeletionIsAnswered.respected ++ courseOfPolicyDeed 7 deletedPolicyIsRemoved.respected
  together := Or.inr (by decide +kernel)

def deletionReportsOfTheDeletionSubject : Subject where
  title := "5G session policies: deletion: reports of the deletion"
  members := [⟨usageOfEveryKeyIsReported.watch⟩, ⟨reportedUsageIsInTheDeletion.watch⟩, ⟨remainingUsageIsStored.watch⟩]
  scenario := courseOfPolicyDeed 1 usageOfEveryKeyIsReported.respected ++ courseOfPolicyValue 2 reportedUsageIsInTheDeletion.respected ++ courseOfPolicyDeed 3 remainingUsageIsStored.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
