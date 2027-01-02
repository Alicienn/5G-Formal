import FiveG.Nas.State.PolicyErrors
import FiveG.Nas.Story

/-! The subjects of: The handling of unknown, unforeseen and erroneous data of the UE policy delivery protocol (24.501 D.8). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def policyErrors0Scenario : List Event :=
  story 1000 "PolicyErrors0r0c0" (know [isUe] ++ on policyMessageComes [followsPrecedence] ++ ends)
  ++ story 1100 "PolicyErrors0r0n" (know [isPcf] ++ on policyMessageComes [followsPrecedence] ++ ends)
  ++ story 1200 "PolicyErrors0r1c0" (know [isUe, upTooShort] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 1300 "PolicyErrors0r1n" (know [isPcf, upTooShort] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 1400 "PolicyErrors0r2c0" (know [isPcf, answerPtiUnused] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 1500 "PolicyErrors0r2c1" (know [isPcf, ptiReserved] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 1600 "PolicyErrors0r3c0" (know [isUe, ptiReserved] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 1700 "PolicyErrors0r4c0" (know [isUe, upTypeUnknown] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 1800 "PolicyErrors0r4n" (know [isPcf, upTypeUnknown] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 1900 "PolicyErrors0r5c0" (know [isUe, stateMismatch] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 2000 "PolicyErrors0r6c0" (know [isUe, upImperativeError] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 2100 "PolicyErrors0r6c1" (know [isUe, mandatoryMissing] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 2200 "PolicyErrors0r6c2" (know [isUe, mandatoryBad] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 2300 "PolicyErrors0r6c3" (know [isUe, unknownRequired] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 2400 "PolicyErrors0r6c4" (know [isUe, orderRequired] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 2500 "PolicyErrors0r6c5" (know [isUe, conditionalBad] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 2600 "PolicyErrors0r7c0" (know [isPcf, upImperativeError] ++ on policyMessageComes [upTreatsOrIgnores] ++ ends)
  ++ story 2700 "PolicyErrors0r7c1" (know [isPcf, mandatoryMissing] ++ on policyMessageComes [upTreatsOrIgnores] ++ ends)
  ++ story 2800 "PolicyErrors0r7c2" (know [isPcf, mandatoryBad] ++ on policyMessageComes [upTreatsOrIgnores] ++ ends)
  ++ story 2900 "PolicyErrors0r7c3" (know [isPcf, unknownRequired] ++ on policyMessageComes [upTreatsOrIgnores] ++ ends)
  ++ story 3000 "PolicyErrors0r7c4" (know [isPcf, orderRequired] ++ on policyMessageComes [upTreatsOrIgnores] ++ ends)
  ++ story 3100 "PolicyErrors0r7c5" (know [isPcf, conditionalBad] ++ on policyMessageComes [upTreatsOrIgnores] ++ ends)
  ++ story 3200 "PolicyErrors0r8c0" (know [isUe, semanticBad, foreseenReaction] ++ on policyMessageComes [followsD2] ++ ends)
  ++ story 3300 "PolicyErrors0r8c1" (know [isUe, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 3400 "PolicyErrors0r9c0" (know [isPcf, semanticBad, foreseenReaction] ++ on policyMessageComes [followsD2] ++ ends)
  ++ story 3500 "PolicyErrors0r9c1" (know [isPcf, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 3600 "PolicyErrors0p1x2" (know [isPcf, upTooShort, answerPtiUnused] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 3700 "PolicyErrors0p1x3" (know [isUe, upTooShort, ptiReserved] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 3800 "PolicyErrors0p1x4" (know [isUe, upTooShort, upTypeUnknown] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 3900 "PolicyErrors0p1x5" (know [isUe, upTooShort, stateMismatch] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4000 "PolicyErrors0p1x6" (know [isUe, upTooShort, upImperativeError] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4100 "PolicyErrors0p1x8" (know [isUe, upTooShort, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4200 "PolicyErrors0p1x9" (know [isPcf, upTooShort, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4300 "PolicyErrors0p2x4" (know [isPcf, answerPtiUnused, upTypeUnknown] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4400 "PolicyErrors0p2x9" (know [isPcf, answerPtiUnused, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4500 "PolicyErrors0p3x4" (know [isUe, ptiReserved, upTypeUnknown] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4600 "PolicyErrors0p3x5" (know [isUe, ptiReserved, stateMismatch] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4700 "PolicyErrors0p3x6" (know [isUe, ptiReserved, upImperativeError] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4800 "PolicyErrors0p3x8" (know [isUe, ptiReserved, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 4900 "PolicyErrors0p4x5" (know [isUe, upTypeUnknown, stateMismatch] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 5000 "PolicyErrors0p4x6" (know [isUe, upTypeUnknown, upImperativeError] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 5100 "PolicyErrors0p4x8" (know [isUe, upTypeUnknown, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 5200 "PolicyErrors0p4x9" (know [isPcf, upTypeUnknown, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 5300 "PolicyErrors0p5x6" (know [isUe, stateMismatch, upImperativeError] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 5400 "PolicyErrors0p5x8" (know [isUe, stateMismatch, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)
  ++ story 5500 "PolicyErrors0p6x8" (know [isUe, upImperativeError, semanticBad] ++ lack [foreseenReaction] ++ on policyMessageComes [ignoresPolicyMessage] ++ ends)

def policyErrors0Subject : Subject where
  title := "The handling of unknown, unforeseen and erroneous data of the UE policy delivery protocol, part 1"
  members := [⟨errorsInOrder.watch⟩, ⟨shortIgnored.watch⟩, ⟨badPtiAtNetwork.watch⟩, ⟨badPtiAtUe.watch⟩, ⟨unknownTypeIgnored.watch⟩, ⟨mismatchIgnored.watch⟩, ⟨mandatoryAtUe.watch⟩, ⟨mandatoryAtNetwork.watch⟩, ⟨semanticAtUe.watch⟩, ⟨semanticAtNetwork.watch⟩]
  scenario := policyErrors0Scenario
  together := Or.inr (by decide +kernel)

def policyErrors1Scenario : List Event :=
  story 1000 "PolicyErrors1r0c0" (know [isUe, ieUnknown] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 1100 "PolicyErrors1r0n" (know [isPcf, ieUnknown] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 1200 "PolicyErrors1r1c0" (know [isUe, ieOutOfOrder] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 1300 "PolicyErrors1r2c0" (know [isPcf, ieOutOfOrder] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 1400 "PolicyErrors1r3c0" (know [isUe, ieFirst] ++ lack [ieRepeated] ++ on policyIeComes [handlesPolicyIe] ++ ends)
  ++ story 1500 "PolicyErrors1r3c1" (know [isUe, ieWithinLimit] ++ lack [ieBeyondLimit] ++ on policyIeComes [handlesPolicyIe] ++ ends)
  ++ story 1600 "PolicyErrors1r3c2" (know [isUe, ieRepeated] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 1700 "PolicyErrors1r3c3" (know [isUe, ieBeyondLimit] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 1800 "PolicyErrors1r4c0" (know [isPcf, ieFirst] ++ lack [ieRepeated] ++ on policyIeComes [handlesPolicyIe] ++ ends)
  ++ story 1900 "PolicyErrors1r4c1" (know [isPcf, ieWithinLimit] ++ lack [ieBeyondLimit] ++ on policyIeComes [handlesPolicyIe] ++ ends)
  ++ story 2000 "PolicyErrors1r4c2" (know [isPcf, ieRepeated] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 2100 "PolicyErrors1r4c3" (know [isPcf, ieBeyondLimit] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 2200 "PolicyErrors1r5c0" (know [isUe, optionalBad] ++ on policyIeComes [upTreatsAsAbsent] ++ ends)
  ++ story 2300 "PolicyErrors1r5n" (know [isPcf, optionalBad] ++ on policyIeComes [upTreatsAsAbsent] ++ ends)
  ++ story 2400 "PolicyErrors1p0x1" (know [isUe, ieUnknown, ieOutOfOrder] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 2500 "PolicyErrors1p0x2" (know [isPcf, ieUnknown, ieOutOfOrder] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 2600 "PolicyErrors1p0x3" (know [isUe, ieUnknown, ieRepeated] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 2700 "PolicyErrors1p0x4" (know [isPcf, ieUnknown, ieRepeated] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 2800 "PolicyErrors1p1x3" (know [isUe, ieOutOfOrder, ieRepeated] ++ on policyIeComes [ignoresPolicyIe] ++ ends)
  ++ story 2900 "PolicyErrors1p2x4" (know [isPcf, ieOutOfOrder, ieRepeated] ++ on policyIeComes [ignoresPolicyIe] ++ ends)

def policyErrors1Subject : Subject where
  title := "The handling of unknown, unforeseen and erroneous data of the UE policy delivery protocol, part 2"
  members := [⟨unknownIeIgnored.watch⟩, ⟨orderAtUe.watch⟩, ⟨orderAtNetwork.watch⟩, ⟨repeatsAtUe.watch⟩, ⟨repeatsAtNetwork.watch⟩, ⟨badOptionalAbsent.watch⟩]
  scenario := policyErrors1Scenario
  together := Or.inr (by decide +kernel)

theorem errorsInOrder_or_shortIgnored : Apart errorsInOrder shortIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem errorsInOrder_or_badPtiAtNetwork : Apart errorsInOrder badPtiAtNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem errorsInOrder_or_badPtiAtUe : Apart errorsInOrder badPtiAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem errorsInOrder_or_unknownTypeIgnored : Apart errorsInOrder unknownTypeIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem errorsInOrder_or_mismatchIgnored : Apart errorsInOrder mismatchIgnored := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem errorsInOrder_or_mandatoryAtUe : Apart errorsInOrder mandatoryAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem errorsInOrder_or_mandatoryAtNetwork : Apart errorsInOrder mandatoryAtNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem errorsInOrder_or_semanticAtUe : Apart errorsInOrder semanticAtUe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem errorsInOrder_or_semanticAtNetwork : Apart errorsInOrder semanticAtNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def shortIgnored_with_badPtiAtNetwork : Agree shortIgnored badPtiAtNetwork := ⟨{ facts := [(upTooShort, true), (answerPtiUnused, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def shortIgnored_with_badPtiAtUe : Agree shortIgnored badPtiAtUe := ⟨{ facts := [(upTooShort, true), (ptiReserved, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def shortIgnored_with_unknownTypeIgnored : Agree shortIgnored unknownTypeIgnored := ⟨{ facts := [(upTooShort, true), (upTypeUnknown, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def shortIgnored_with_mismatchIgnored : Agree shortIgnored mismatchIgnored := ⟨{ facts := [(upTooShort, true), (stateMismatch, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def shortIgnored_with_mandatoryAtUe : Agree shortIgnored mandatoryAtUe := ⟨{ facts := [(upTooShort, true), (upImperativeError, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
theorem shortIgnored_or_mandatoryAtNetwork : Apart shortIgnored mandatoryAtNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def shortIgnored_with_semanticAtUe : Agree shortIgnored semanticAtUe := ⟨{ facts := [(upTooShort, true), (semanticBad, true), (foreseenReaction, false)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def shortIgnored_with_semanticAtNetwork : Agree shortIgnored semanticAtNetwork := ⟨{ facts := [(upTooShort, true), (semanticBad, true), (foreseenReaction, false)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def badPtiAtNetwork_with_unknownTypeIgnored : Agree badPtiAtNetwork unknownTypeIgnored := ⟨{ facts := [(answerPtiUnused, true), (upTypeUnknown, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
theorem badPtiAtNetwork_or_mandatoryAtNetwork : Apart badPtiAtNetwork mandatoryAtNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def badPtiAtNetwork_with_semanticAtNetwork : Agree badPtiAtNetwork semanticAtNetwork := ⟨{ facts := [(answerPtiUnused, true), (semanticBad, true), (foreseenReaction, false)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def badPtiAtUe_with_unknownTypeIgnored : Agree badPtiAtUe unknownTypeIgnored := ⟨{ facts := [(ptiReserved, true), (upTypeUnknown, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def badPtiAtUe_with_mismatchIgnored : Agree badPtiAtUe mismatchIgnored := ⟨{ facts := [(ptiReserved, true), (stateMismatch, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def badPtiAtUe_with_mandatoryAtUe : Agree badPtiAtUe mandatoryAtUe := ⟨{ facts := [(ptiReserved, true), (upImperativeError, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def badPtiAtUe_with_semanticAtUe : Agree badPtiAtUe semanticAtUe := ⟨{ facts := [(ptiReserved, true), (semanticBad, true), (foreseenReaction, false)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def unknownTypeIgnored_with_mismatchIgnored : Agree unknownTypeIgnored mismatchIgnored := ⟨{ facts := [(upTypeUnknown, true), (stateMismatch, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def unknownTypeIgnored_with_mandatoryAtUe : Agree unknownTypeIgnored mandatoryAtUe := ⟨{ facts := [(upTypeUnknown, true), (upImperativeError, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
theorem unknownTypeIgnored_or_mandatoryAtNetwork : Apart unknownTypeIgnored mandatoryAtNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def unknownTypeIgnored_with_semanticAtUe : Agree unknownTypeIgnored semanticAtUe := ⟨{ facts := [(upTypeUnknown, true), (semanticBad, true), (foreseenReaction, false)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def unknownTypeIgnored_with_semanticAtNetwork : Agree unknownTypeIgnored semanticAtNetwork := ⟨{ facts := [(upTypeUnknown, true), (semanticBad, true), (foreseenReaction, false)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def mismatchIgnored_with_mandatoryAtUe : Agree mismatchIgnored mandatoryAtUe := ⟨{ facts := [(stateMismatch, true), (upImperativeError, true)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def mismatchIgnored_with_semanticAtUe : Agree mismatchIgnored semanticAtUe := ⟨{ facts := [(stateMismatch, true), (semanticBad, true), (foreseenReaction, false)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
def mandatoryAtUe_with_semanticAtUe : Agree mandatoryAtUe semanticAtUe := ⟨{ facts := [(upImperativeError, true), (semanticBad, true), (foreseenReaction, false)], deed := ignoresPolicyMessage, done := true }, by decide +kernel⟩
theorem mandatoryAtNetwork_or_semanticAtNetwork : Apart mandatoryAtNetwork semanticAtNetwork := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def unknownIeIgnored_with_orderAtUe : Agree unknownIeIgnored orderAtUe := ⟨{ facts := [(ieUnknown, true), (ieOutOfOrder, true)], deed := ignoresPolicyIe, done := true }, by decide +kernel⟩
def unknownIeIgnored_with_orderAtNetwork : Agree unknownIeIgnored orderAtNetwork := ⟨{ facts := [(ieUnknown, true), (ieOutOfOrder, true)], deed := ignoresPolicyIe, done := true }, by decide +kernel⟩
def unknownIeIgnored_with_repeatsAtUe : Agree unknownIeIgnored repeatsAtUe := ⟨{ facts := [(ieUnknown, true), (ieRepeated, true)], deed := ignoresPolicyIe, done := true }, by decide +kernel⟩
def unknownIeIgnored_with_repeatsAtNetwork : Agree unknownIeIgnored repeatsAtNetwork := ⟨{ facts := [(ieUnknown, true), (ieRepeated, true)], deed := ignoresPolicyIe, done := true }, by decide +kernel⟩
theorem unknownIeIgnored_or_badOptionalAbsent : Apart unknownIeIgnored badOptionalAbsent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def orderAtUe_with_repeatsAtUe : Agree orderAtUe repeatsAtUe := ⟨{ facts := [(ieOutOfOrder, true), (ieRepeated, true)], deed := ignoresPolicyIe, done := true }, by decide +kernel⟩
theorem orderAtUe_or_badOptionalAbsent : Apart orderAtUe badOptionalAbsent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def orderAtNetwork_with_repeatsAtNetwork : Agree orderAtNetwork repeatsAtNetwork := ⟨{ facts := [(ieOutOfOrder, true), (ieRepeated, true)], deed := ignoresPolicyIe, done := true }, by decide +kernel⟩
theorem orderAtNetwork_or_badOptionalAbsent : Apart orderAtNetwork badOptionalAbsent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem repeatsAtUe_or_badOptionalAbsent : Apart repeatsAtUe badOptionalAbsent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem repeatsAtNetwork_or_badOptionalAbsent : Apart repeatsAtNetwork badOptionalAbsent := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
