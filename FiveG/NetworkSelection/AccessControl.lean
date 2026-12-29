import FiveG.NetworkSelection.Events

/-! Access control: what an operator may restrict, and when a phone follows or ignores EAB and ACDC (23.122 3.4.1, 3.7). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- A network operator may restrict the access of some phones by common access control and, in A/Gb and Iu mode, by domain specific access control; in addition to these, that of the phones configured for EAB. When it restricts access, it may allow restricted phones to respond to paging messages, to perform location registrations, or both. It may also restrict the access for location registration of phones that common or domain specific access class control permits to access the network for other purposes. -/
abbrev accessMayBeRestricted : Rule (IdleDeed [commonRestriction, domainRestriction, eabRestriction, allowsPagingAnswer, allowsRegistration, registrationRestriction]) where
  sources := [⟨"23.122", "3.4.1"⟩]
  strength := .may
  actors := ["network operator"]
  applies x := (x.deed = domainRestriction → x.is inAGb ∨ x.is inIu) ∧ ((x.deed = allowsPagingAnswer ∨ x.deed = allowsRegistration) → x.is restrictedPhones)
  demands x := x.done = true
  respected := { deed := commonRestriction }
  broken := { deed := commonRestriction, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessMayBeRestricted.watch : Watch accessMayBeRestricted where read := occasions [commonRestriction, domainRestriction, eabRestriction, allowsPagingAnswer, allowsRegistration, registrationRestriction]

/-- The phone may be configured for EAB, for ACDC and to override EAB, each in the USIM or in the ME. -/
abbrev accessConfiguration : Rule (IdleDeed [configuredIn eabConfiguration inUsimPlace, configuredIn eabConfiguration inMePlace, configuredIn acdcConfiguration inUsimPlace, configuredIn acdcConfiguration inMePlace, configuredIn overrideConfiguration inUsimPlace, configuredIn overrideConfiguration inMePlace]) where
  sources := [⟨"23.122", "3.4.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := configuredIn eabConfiguration inUsimPlace }
  broken := { deed := configuredIn eabConfiguration inUsimPlace, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessConfiguration.watch : Watch accessConfiguration where read := occasions [configuredIn eabConfiguration inUsimPlace, configuredIn eabConfiguration inMePlace, configuredIn acdcConfiguration inUsimPlace, configuredIn acdcConfiguration inMePlace, configuredIn overrideConfiguration inUsimPlace, configuredIn overrideConfiguration inMePlace]

/-- A phone that supports EAB, ACDC or overriding EAB follows this mechanism when it is configured for it, unless one of the cases in which it ignores EAB or ACDC is met. -/
abbrev mechanismsFollowed : Rule (IdleDeed [followsEab, followsAcdc, followsOverridingEab]) where
  sources := [⟨"23.122", "3.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = followsEab ∧ x.is supportsEab ∧ x.is configuredForEab ∧ ¬ x.is specialAccessClass ∧ ¬ x.is initiatesEmergencyCall ∧ ¬ x.is answersPaging) ∨ (x.deed = followsAcdc ∧ x.is supportsAcdc ∧ x.is configuredForAcdc ∧ ¬ x.is specialAccessClass ∧ ¬ x.is initiatesEmergencyCall ∧ ¬ x.is answersPaging ∧ ¬ x.is startsMmtelVoice ∧ ¬ x.is startsMmtelVideo ∧ ¬ x.is startsSmsOverIp) ∨ (x.deed = followsOverridingEab ∧ x.is supportsOverridingEab ∧ x.is configuredToOverrideEab)
  demands x := x.done = true
  respected := { deed := followsEab, known := [supportsEab, configuredForEab] }
  broken := { deed := followsEab, done := false, known := [supportsEab, configuredForEab] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mechanismsFollowed.watch : Watch mechanismsFollowed where read := occasions [followsEab, followsAcdc, followsOverridingEab]

/-- The phone ignores EAB and ACDC when it accesses the network with a special access class, 11 to 15. A phone configured for EAB ignores it when it initiates an emergency call or responds to paging. One configured for ACDC ignores it in these cases too, and when an MO MMTEL voice call, an MO MMTEL video call or an MO SMSoIP is started. -/
abbrev eabAndAcdcIgnored : Rule (IdleDeed [followsEab, followsAcdc]) where
  sources := [⟨"23.122", "3.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is specialAccessClass ∨ (x.deed = followsEab ∧ x.is configuredForEab ∧ (x.is initiatesEmergencyCall ∨ x.is answersPaging)) ∨ (x.deed = followsAcdc ∧ x.is configuredForAcdc ∧ (x.is initiatesEmergencyCall ∨ x.is answersPaging ∨ x.is startsMmtelVoice ∨ x.is startsMmtelVideo ∨ x.is startsSmsOverIp))
  demands x := x.done = false
  respected := { deed := followsEab, done := false, known := [configuredForEab, initiatesEmergencyCall] }
  broken := { deed := followsEab, known := [configuredForEab, initiatesEmergencyCall] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eabAndAcdcIgnored.watch : Watch eabAndAcdcIgnored where read := occasions [followsEab, followsAcdc]

/-- The operator may configure the NAS behaviour of the phone by parameters in the USIM or in the ME. -/
abbrev behaviourConfigured : Rule (IdleDeed [configuredIn nasBehaviour inUsimPlace, configuredIn nasBehaviour inMePlace]) where
  sources := [⟨"23.122", "3.7"⟩]
  strength := .may
  actors := ["network operator"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := configuredIn nasBehaviour inUsimPlace }
  broken := { deed := configuredIn nasBehaviour inUsimPlace, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def behaviourConfigured.watch : Watch behaviourConfigured where read := occasions [configuredIn nasBehaviour inUsimPlace, configuredIn nasBehaviour inMePlace]

/-- For a parameter that is available both in the USIM and in the ME, the precedence is the one that 31.102 specifies in 5.2.29. -/
abbrev precedenceOfParameters : Rule (IdleDeed [follows parameterPrecedence "31.102 5.2.29"]) where
  sources := [⟨"23.122", "3.7"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is parameterInBoth
  demands x := x.done = true
  respected := { deed := follows parameterPrecedence "31.102 5.2.29", known := [parameterInBoth] }
  broken := { deed := follows parameterPrecedence "31.102 5.2.29", done := false, known := [parameterInBoth] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedenceOfParameters.watch : Watch precedenceOfParameters where read := occasions [follows parameterPrecedence "31.102 5.2.29"]

def accessControlScenario : List Event :=
  story 1 "network 1" [(.fact, isUe), (.deed, commonRestriction)] ++
  story 3 "ue 2" [(.fact, isUe), (.deed, configuredIn eabConfiguration inUsimPlace)] ++
  story 5 "ue 3" [(.fact, isUe), (.fact, supportsEab), (.fact, configuredForEab), (.deed, followsEab)] ++
  story 9 "ue 4" [(.fact, isUe), (.fact, configuredForEab), (.fact, initiatesEmergencyCall), (.omission, followsEab)] ++
  story 13 "network 5" [(.fact, isUe), (.deed, configuredIn nasBehaviour inUsimPlace)] ++
  story 15 "ue 6" [(.fact, isUe), (.fact, parameterInBoth), (.deed, follows parameterPrecedence "31.102 5.2.29")]

def accessControlSubject : Subject where
  title := "23.122: access control"
  members := [⟨accessMayBeRestricted.watch⟩, ⟨accessConfiguration.watch⟩, ⟨mechanismsFollowed.watch⟩, ⟨eabAndAcdcIgnored.watch⟩,
    ⟨behaviourConfigured.watch⟩, ⟨precedenceOfParameters.watch⟩]
  scenario := accessControlScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
