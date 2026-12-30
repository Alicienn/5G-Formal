import FiveG.UserPlane.AnnexEvents

/-! The rules of 29.244 D.1: what goes over N16a, how, and with which numbers. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def n16aCarriesSessionMessages.table : List (Line AnnexDeed AnnexCase) := [(.exchangesSessionMessages, [.sessionOffloaded], []), (.supportsAllSessionMessages, [], []), (.appliesSessionRequirements, [.pfcpMessageOverN16a], []), (.assumesTwoUpfs, [.sessionOffloaded], []), (.exchangesOffloadRules, [.sessionOffloaded], [])]
/-- For a PDU session where the I-SMF inserted a UL CL and a local anchor, the SMF and the I-SMF exchange the PFCP session related messages, all of which are supported over N16a with the requirements of 29.244. Both assume that the UL CL and the local anchor are separate UPFs. The N4 information has the rules for the traffic offloaded. -/
abbrev n16aCarriesSessionMessages : Rule (Conduct AnnexDeed AnnexCase [.exchangesSessionMessages, .supportsAllSessionMessages, .appliesSessionRequirements, .assumesTwoUpfs, .exchangesOffloadRules]) where
  sources := [⟨"29.244", "D.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called n16aCarriesSessionMessages.table = true
  demands x := x.done = true
  respected := ⟨.exchangesSessionMessages, [.sessionOffloaded], true⟩
  broken := ⟨.exchangesSessionMessages, [.sessionOffloaded], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n16aCarriesSessionMessages.watch : Watch n16aCarriesSessionMessages where read := annexConducts [.exchangesSessionMessages, .supportsAllSessionMessages, .appliesSessionRequirements, .assumesTwoUpfs, .exchangesOffloadRules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def n16aCarriesNothingElse.table : List (Line AnnexDeed AnnexCase) := [(.sendsNodeMessage, [], []), (.givesLoadOrOverload, [], []), (.forwardsDataOverN16a, [], []), (.exchangesOtherRules, [.sessionOffloaded], []), (.showsUpfLayout, [.sessionOffloaded], [])]
/-- Over N16a there are no PFCP node related messages, no load or overload control information, no data forwarding, and no rules for the traffic that is not offloaded. The I-SMF does not let the SMF see whether the UL CL and the local anchor are one UPF. -/
abbrev n16aCarriesNothingElse : Rule (Conduct AnnexDeed AnnexCase [.sendsNodeMessage, .givesLoadOrOverload, .forwardsDataOverN16a, .exchangesOtherRules, .showsUpfLayout]) where
  sources := [⟨"29.244", "D.1"⟩, ⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called n16aCarriesNothingElse.table = true
  demands x := x.done = false
  respected := ⟨.sendsNodeMessage, [], false⟩
  broken := ⟨.sendsNodeMessage, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n16aCarriesNothingElse.watch : Watch n16aCarriesNothingElse where read := annexConducts [.sendsNodeMessage, .givesLoadOrOverload, .forwardsDataOverN16a, .exchangesOtherRules, .showsUpfLayout]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def iSmfTranslatesTheRules.table : List (Line AnnexDeed AnnexCase) := [(.translatesForUpfs, [.sessionOffloaded], []), (.mergesForOneUpf, [.sessionOffloaded, .oneUpfForBoth], []), (.makesPsa1Rules, [.sessionOffloaded], [])]
/-- The I-SMF translates the N4 information of the SMF into N4 rules for the UL CL and the local anchor, merges it if one UPF is both, and makes by itself the rules for the traffic that goes by PSA1. -/
abbrev iSmfTranslatesTheRules : Rule (Conduct AnnexDeed AnnexCase [.translatesForUpfs, .mergesForOneUpf, .makesPsa1Rules]) where
  sources := [⟨"29.244", "D.1"⟩, ⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["I-SMF"]
  applies x := x.called iSmfTranslatesTheRules.table = true
  demands x := x.done = true
  respected := ⟨.translatesForUpfs, [.sessionOffloaded], true⟩
  broken := ⟨.translatesForUpfs, [.sessionOffloaded], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iSmfTranslatesTheRules.watch : Watch iSmfTranslatesTheRules where read := annexConducts [.translatesForUpfs, .mergesForOneUpf, .makesPsa1Rules]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def idsAndPrecedencesAreShared.table : List (Line AnnexDeed AnnexCase) := [(.usesLowIds, [.sessionOffloaded, .allocatingIds], []), (.usesHighIds, [.sessionOffloaded, .allocatingIds], []), (.keepsIdsApart, [.sessionOffloaded, .allocatingIds], []), (.usesLowPriority, [.sessionOffloaded, .settingPrecedence], []), (.usesHighPriority, [.sessionOffloaded, .settingPrecedence], []), (.keepsPrecedencesApart, [.sessionOffloaded, .settingPrecedence], [])]
/-- The I-SMF takes rule IDs up to 255 and Precedences from 65536 on; the SMF takes rule IDs from 256 on and Precedences up to 65535. So neither has a value of the other. -/
abbrev idsAndPrecedencesAreShared : Rule (Conduct AnnexDeed AnnexCase [.usesLowIds, .usesHighIds, .keepsIdsApart, .usesLowPriority, .usesHighPriority, .keepsPrecedencesApart]) where
  sources := [⟨"29.244", "D.1"⟩, ⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called idsAndPrecedencesAreShared.table = true
  demands x := x.done = true
  respected := ⟨.usesLowIds, [.sessionOffloaded, .allocatingIds], true⟩
  broken := ⟨.usesLowIds, [.sessionOffloaded, .allocatingIds], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idsAndPrecedencesAreShared.watch : Watch idsAndPrecedencesAreShared where read := annexConducts [.usesLowIds, .usesHighIds, .keepsIdsApart, .usesLowPriority, .usesHighPriority, .keepsPrecedencesApart]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def n16aUsesMultipart.table : List (Line AnnexDeed AnnexCase) := [(.sendsInBinaryPart, [.pfcpMessageOverN16a], []), (.saysWhichUpf, [.pfcpMessageOverN16a], []), (.givesDnai, [.pfcpMessageOverN16a, .aboutPsa2], [])]
/-- A PFCP session related message goes over N16a in a binary part of an HTTP multipart message, whose JSON part says whether it is about the UL CL or the local anchor: with a DNAI for the anchor. -/
abbrev n16aUsesMultipart : Rule (Conduct AnnexDeed AnnexCase [.sendsInBinaryPart, .saysWhichUpf, .givesDnai]) where
  sources := [⟨"29.244", "D.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called n16aUsesMultipart.table = true
  demands x := x.done = true
  respected := ⟨.sendsInBinaryPart, [.pfcpMessageOverN16a], true⟩
  broken := ⟨.sendsInBinaryPart, [.pfcpMessageOverN16a], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n16aUsesMultipart.watch : Watch n16aUsesMultipart where read := annexConducts [.sendsInBinaryPart, .saysWhichUpf, .givesDnai]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def dnaiIsForTheAnchor.table : List (Line AnnexDeed AnnexCase) := [(.givesDnai, [.pfcpMessageOverN16a, .aboutUlCl], [.aboutPsa2])]
/-- A message about the UL CL has no DNAI there. -/
abbrev dnaiIsForTheAnchor : Rule (Conduct AnnexDeed AnnexCase [.givesDnai]) where
  sources := [⟨"29.244", "D.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called dnaiIsForTheAnchor.table = true
  demands x := x.done = false
  respected := ⟨.givesDnai, [.pfcpMessageOverN16a, .aboutUlCl], false⟩
  broken := ⟨.givesDnai, [.pfcpMessageOverN16a, .aboutUlCl], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnaiIsForTheAnchor.watch : Watch dnaiIsForTheAnchor where read := annexConducts [.givesDnai]

end FiveG.UserPlane
