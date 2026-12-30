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
def n16aUsesMultipart.table : List (Line AnnexDeed AnnexCase) := [(.sendsInBinaryPart, [.pfcpMessageOverN16a], []), (.saysWhichUpf, [.pfcpMessageOverN16a], [])]
/-- A PFCP session related message goes over N16a in a binary part of an HTTP multipart message, whose JSON part says whether it is about the UL CL or the local anchor. -/
abbrev n16aUsesMultipart : Rule (Conduct AnnexDeed AnnexCase [.sendsInBinaryPart, .saysWhichUpf]) where
  sources := [⟨"29.244", "D.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called n16aUsesMultipart.table = true
  demands x := x.done = true
  respected := ⟨.sendsInBinaryPart, [.pfcpMessageOverN16a], true⟩
  broken := ⟨.sendsInBinaryPart, [.pfcpMessageOverN16a], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n16aUsesMultipart.watch : Watch n16aUsesMultipart where read := annexConducts [.sendsInBinaryPart, .saysWhichUpf]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def idsAreShared.table : List (Entry AnnexMessage AnnexItem AnnexCase) := [(.idsOfISmf, [.sessionOffloaded, .allocatingIds], [], [.atMost .ruleIds 255, .avoids .ruleIds .otherRuleIds]), (.idsOfSmf, [.sessionOffloaded, .allocatingIds], [], [.atLeast .ruleIds 256, .avoids .ruleIds .otherRuleIds])]
/-- The rule IDs of the I-SMF are at most 255 and those of the SMF at least 256, so that neither has one of the other. -/
abbrev idsAreShared : Rule (Writing AnnexMessage AnnexItem AnnexCase [.idsOfISmf, .idsOfSmf]) where
  sources := [⟨"29.244", "D.1"⟩, ⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called idsAreShared.table = true ∧ x.sent = true
  demands x := x.fits idsAreShared.table = true
  respected := ⟨.idsOfISmf, [.sessionOffloaded, .allocatingIds], [(.otherRuleIds, [5013])], [(.ruleIds, [255])], true⟩
  broken := ⟨.idsOfISmf, [.sessionOffloaded, .allocatingIds], [(.otherRuleIds, [5013])], [(.ruleIds, [256])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idsAreShared.watch : Watch idsAreShared where read := annexWritings [.idsOfISmf, .idsOfSmf]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def precedencesAreShared.table : List (Entry AnnexMessage AnnexItem AnnexCase) := [(.precedenceOfISmf, [.sessionOffloaded, .settingPrecedence], [], [.atLeast .precedence 65536, .avoids .precedence .otherPrecedences]), (.precedenceOfSmf, [.sessionOffloaded, .settingPrecedence], [], [.atMost .precedence 65535, .avoids .precedence .otherPrecedences])]
/-- The Precedence values of the I-SMF are at least 65536 and those of the SMF at most 65535, so that neither has one of the other. -/
abbrev precedencesAreShared : Rule (Writing AnnexMessage AnnexItem AnnexCase [.precedenceOfISmf, .precedenceOfSmf]) where
  sources := [⟨"29.244", "D.1"⟩, ⟨"29.244", "D.2.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called precedencesAreShared.table = true ∧ x.sent = true
  demands x := x.fits precedencesAreShared.table = true
  respected := ⟨.precedenceOfISmf, [.sessionOffloaded, .settingPrecedence], [(.otherPrecedences, [5017])], [(.precedence, [65536])], true⟩
  broken := ⟨.precedenceOfISmf, [.sessionOffloaded, .settingPrecedence], [(.otherPrecedences, [5017])], [(.precedence, [65535])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedencesAreShared.watch : Watch precedencesAreShared where read := annexWritings [.precedenceOfISmf, .precedenceOfSmf]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def dnaiTellsTheUpf.table : List (Entry AnnexMessage AnnexItem AnnexCase) := [(.n16aMessage, [.pfcpMessageOverN16a, .aboutPsa2], [.aboutUlCl], [.has .dnaiIe]), (.n16aMessage, [.pfcpMessageOverN16a, .aboutUlCl], [.aboutPsa2], [.lacks .dnaiIe])]
/-- A message about the local anchor has the DNAI IE, and one about the UL CL does not. -/
abbrev dnaiTellsTheUpf : Rule (Writing AnnexMessage AnnexItem AnnexCase [.n16aMessage]) where
  sources := [⟨"29.244", "D.1"⟩]
  strength := .must
  actors := ["SMF", "I-SMF"]
  applies x := x.called dnaiTellsTheUpf.table = true ∧ x.sent = true
  demands x := x.fits dnaiTellsTheUpf.table = true
  respected := ⟨.n16aMessage, [.pfcpMessageOverN16a, .aboutPsa2], [], [(.dnaiIe, [19])], true⟩
  broken := ⟨.n16aMessage, [.pfcpMessageOverN16a, .aboutPsa2], [], [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnaiTellsTheUpf.watch : Watch dnaiTellsTheUpf where read := annexWritings [.n16aMessage]

end FiveG.UserPlane
