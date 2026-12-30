import FiveG.UserPlane.OffloadPrinciples

/-! The rules of `OffloadPrinciples.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def offloadPrinciplesCourse1 : List Event := [
  annexSays 1 "smf" .exchangesSessionMessages [.sessionOffloaded] true,
  annexSays 2 "smf" .supportsAllSessionMessages [] true,
  annexSays 3 "smf" .appliesSessionRequirements [.pfcpMessageOverN16a] true,
  annexSays 4 "smf" .assumesTwoUpfs [.sessionOffloaded] true,
  annexSays 5 "smf" .exchangesOffloadRules [.sessionOffloaded] true,
  annexSays 6 "smf" .sendsNodeMessage [] false,
  annexSays 7 "smf" .givesLoadOrOverload [] false,
  annexSays 8 "smf" .forwardsDataOverN16a [] false,
  annexSays 9 "smf" .exchangesOtherRules [.sessionOffloaded] false,
  annexSays 10 "smf" .showsUpfLayout [.sessionOffloaded] false,
  annexSays 11 "i-smf" .translatesForUpfs [.sessionOffloaded] true,
  annexSays 12 "i-smf" .mergesForOneUpf [.sessionOffloaded, .oneUpfForBoth] true,
  annexSays 13 "i-smf" .makesPsa1Rules [.sessionOffloaded] true,
  annexSays 14 "smf" .sendsInBinaryPart [.pfcpMessageOverN16a] true,
  annexSays 15 "smf" .saysWhichUpf [.pfcpMessageOverN16a] true,
  annexWrites 16 "smf" .idsOfISmf [.sessionOffloaded, .allocatingIds] [(.otherRuleIds, [5013])] [(.ruleIds, [255])] true,
  annexWrites 17 "smf" .idsOfSmf [.sessionOffloaded, .allocatingIds] [(.otherRuleIds, [5013])] [(.ruleIds, [256])] true,
  annexWrites 18 "smf" .precedenceOfISmf [.sessionOffloaded, .settingPrecedence] [(.otherPrecedences, [5017])] [(.precedence, [65536])] true,
  annexWrites 19 "smf" .precedenceOfSmf [.sessionOffloaded, .settingPrecedence] [(.otherPrecedences, [5017])] [(.precedence, [65535])] true,
  annexWrites 20 "smf" .n16aMessage [.pfcpMessageOverN16a, .aboutPsa2] [] [(.dnaiIe, [19])] true,
  annexWrites 21 "smf" .n16aMessage [.pfcpMessageOverN16a, .aboutUlCl] [] [] true
]

def offloadPrinciplesSubject1 : Subject where
  title := "29.244 D: PFCP over N16a"
  members := [⟨n16aCarriesSessionMessages.watch⟩, ⟨n16aCarriesNothingElse.watch⟩, ⟨iSmfTranslatesTheRules.watch⟩, ⟨n16aUsesMultipart.watch⟩, ⟨idsAreShared.watch⟩, ⟨precedencesAreShared.watch⟩, ⟨dnaiTellsTheUpf.watch⟩]
  scenario := offloadPrinciplesCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
