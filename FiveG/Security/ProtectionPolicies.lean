import FiveG.Security.Events

/-! The protection policies of a SEPP for PRINS (33.501 13.2.3): which types of data are encrypted, where the APIs have them, what an intermediary may modify, and which policy comes first.
That each operator agrees on its modification policy with its provider before N32 is set up is a matter between companies, which no node shows; so is the assumption that the policies do not contradict each other. -/
namespace FiveG.Security

/-! ## What the policies hold (33.501 13.2.3.1 to 13.2.3.4) -/

def policiesAreAppliedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["applies its data-type encryption policy", "applies its modification policy"] }]

/-- The SEPP applies its policies: the one on types of data says what is confidential, the one on modifications what an intermediary may change. -/
abbrev policiesAreApplied : Rule (SecurityStep "protects a message with PRINS for N32-f") where
  sources := [⟨"33.501", "13.2.1"⟩, ⟨"33.501", "13.2.3.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase policiesAreAppliedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "applies its data-type encryption policy", done := true }
  broken := { roles := ["SEPP"], deed := "applies its data-type encryption policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesAreApplied.watch : Watch policiesAreApplied where read := onOccasion "protects a message with PRINS for N32-f" policiesAreAppliedCases

def encryptionPolicyIsKeptCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["lets the operator control the policy", "has the policy specific to one roaming partner", "has a policy identifier in the policy", "has in the policy the release number for which it is applicable"] }]

/-- The SEPP has a policy of the operator on the types of data to encrypt. It is made for one roaming partner, and has an identifier and the number of the release to which it applies. -/
abbrev encryptionPolicyIsKept : Rule (SecurityStep "holds a data-type encryption policy") where
  sources := [⟨"33.501", "13.2.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase encryptionPolicyIsKeptCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "lets the operator control the policy", done := true }
  broken := { roles := ["SEPP"], deed := "lets the operator control the policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encryptionPolicyIsKept.watch : Watch encryptionPolicyIsKept where read := onOccasion "holds a data-type encryption policy" encryptionPolicyIsKeptCases

def encryptionPolicyHasItsTypesCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["knows the data-type 'SUPI'", "knows the data-type 'authentication vector'", "knows the data-type 'location data'", "knows the data-type 'cryptographic material'", "knows the data-type 'authorization token'"] }]

/-- The types of data that it speaks of are SUPI, authentication vector, location data, cryptographic material and authorization token. -/
abbrev encryptionPolicyHasItsTypes : Rule (SecurityStep "holds a data-type encryption policy") where
  sources := [⟨"33.501", "13.2.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase encryptionPolicyHasItsTypesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "knows the data-type 'SUPI'", done := true }
  broken := { roles := ["SEPP"], deed := "knows the data-type 'SUPI'", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def encryptionPolicyHasItsTypes.watch : Watch encryptionPolicyHasItsTypes where read := onOccasion "holds a data-type encryption policy" encryptionPolicyHasItsTypesCases

def partnersEncryptAlikeCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has the same data-type encryption policy as the partner SEPP"] }]

/-- The two partner SEPPs have the same encryption policy, so that both encrypt the same elements. -/
abbrev partnersEncryptAlike : Rule (SecurityStep "holds a data-type encryption policy") where
  sources := [⟨"33.501", "13.2.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase partnersEncryptAlikeCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has the same data-type encryption policy as the partner SEPP", done := true }
  broken := { roles := ["SEPP"], deed := "has the same data-type encryption policy as the partner SEPP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partnersEncryptAlike.watch : Watch partnersEncryptAlike where read := onOccasion "holds a data-type encryption policy" partnersEncryptAlikeCases

def mappingTellsWhereTheDataAreCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["tells the elements with data of the type SUPI or NAI", "tells the elements with data of the type authentication vector", "tells the elements with data of the type location data", "tells the elements with data of the type cryptographic material", "tells the elements with data of the type authorization token", "gives the places as they are in the message rewritten for N32-f"] }]

/-- The mapping of an API tells which elements have a SUPI or an NAI, an authentication vector, location data, cryptographic material and an authorization token. The places are those in the message after the SEPP has rewritten it. -/
abbrev mappingTellsWhereTheDataAre : Rule (SecurityStep "holds an NF API data-type placement mapping") where
  sources := [⟨"33.501", "13.2.3.1"⟩, ⟨"33.501", "13.2.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase mappingTellsWhereTheDataAreCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "tells the elements with data of the type SUPI or NAI", done := true }
  broken := { roles := ["SEPP"], deed := "tells the elements with data of the type SUPI or NAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingTellsWhereTheDataAre.watch : Watch mappingTellsWhereTheDataAre where read := onOccasion "holds an NF API data-type placement mapping" mappingTellsWhereTheDataAreCases

def mappingNamesItsApiCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has the name of the NF in the mapping", "has the API version in the mapping", "has an identifier of the mapping", "has the 3GPP release of the NF in the mapping"] }]

/-- It has the name of the function, the version of the API, an identifier of its own and the 3GPP release of the function. -/
abbrev mappingNamesItsApi : Rule (SecurityStep "holds an NF API data-type placement mapping") where
  sources := [⟨"33.501", "13.2.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase mappingNamesItsApiCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has the name of the NF in the mapping", done := true }
  broken := { roles := ["SEPP"], deed := "has the name of the NF in the mapping", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingNamesItsApi.watch : Watch mappingNamesItsApi where read := onOccasion "holds an NF API data-type placement mapping" mappingNamesItsApiCases

def mappingIsInTheSeppCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["keeps the mapping in itself"] }]

/-- The mapping is kept in the SEPP. -/
abbrev mappingIsInTheSepp : Rule (SecurityStep "holds an NF API data-type placement mapping") where
  sources := [⟨"33.501", "13.2.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase mappingIsInTheSeppCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "keeps the mapping in itself", done := true }
  broken := { roles := ["SEPP"], deed := "keeps the mapping in itself", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingIsInTheSepp.watch : Watch mappingIsInTheSepp where read := onOccasion "holds an NF API data-type placement mapping" mappingIsInTheSeppCases

def modificationPolicyIsKeptCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["keeps the policy in itself", "lets the operator control the policy", "specifies the elements that the provider directly related to it may modify", "refers to the elements of the message as rewritten by the sending SEPP", "has the policy specific to one roaming partner and one provider of intermediaries"] }]

/-- The SEPP has in itself a policy of the operator on the elements that its own intermediary may modify. They are elements of the message as the sending SEPP has rewritten it. The policy is made for one roaming partner and one provider used for that partner. -/
abbrev modificationPolicyIsKept : Rule (SecurityStep "holds a modification policy") where
  sources := [⟨"33.501", "13.2.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase modificationPolicyIsKeptCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "keeps the policy in itself", done := true }
  broken := { roles := ["SEPP"], deed := "keeps the policy in itself", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationPolicyIsKept.watch : Watch modificationPolicyIsKept where read := onOccasion "holds a modification policy" modificationPolicyIsKeptCases

def modifiableElementsAreListedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["lists the modifiable elements as JSON paths within the JSON object that it creates"] }]

/-- The elements are enumerated as JSON paths in the object that the SEPP makes. -/
abbrev modifiableElementsAreListed : Rule (SecurityStep "holds a modification policy") where
  sources := [⟨"33.501", "13.2.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase modifiableElementsAreListedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "lists the modifiable elements as JSON paths within the JSON object that it creates", done := true }
  broken := { roles := ["SEPP"], deed := "lists the modifiable elements as JSON paths within the JSON object that it creates", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifiableElementsAreListed.watch : Watch modifiableElementsAreListed where read := onOccasion "holds a modification policy" modifiableElementsAreListedCases

def pathsMayHaveWildcardsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses wildcards in the JSON paths"] }]

/-- The paths can have wildcards. -/
abbrev pathsMayHaveWildcards : Rule (SecurityStep "holds a modification policy") where
  sources := [⟨"33.501", "13.2.3.4"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase pathsMayHaveWildcardsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "uses wildcards in the JSON paths", done := true }
  broken := { roles := ["SEPP"], deed := "uses wildcards in the JSON paths", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathsMayHaveWildcards.watch : Watch pathsMayHaveWildcards where read := onOccasion "holds a modification policy" pathsMayHaveWildcardsCases

/-! ## Support and precedence of the policies (33.501 13.2.3.4 to 13.2.3.6) -/

def receivingPolicyCanBeStoredCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["can store for each roaming partner a policy for receiving"] }]

/-- The SEPP can store a policy for what it receives, for each roaming partner. -/
abbrev receivingPolicyCanBeStored : Rule (SecurityStep "says what it supports on the service based interfaces") where
  sources := [⟨"33.501", "13.2.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase receivingPolicyCanBeStoredCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "can store for each roaming partner a policy for receiving", done := true }
  broken := { roles := ["SEPP"], deed := "can store for each roaming partner a policy for receiving", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivingPolicyCanBeStored.watch : Watch receivingPolicyCanBeStored where read := onOccasion "says what it supports on the service based interfaces" receivingPolicyCanBeStoredCases

def policiesCanBeConfiguredCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has an interface for the manual configuration of the protection policies"] }]

/-- The operator can configure the policies by hand through an interface of the SEPP. -/
abbrev policiesCanBeConfigured : Rule (SecurityStep "says what it supports on the service based interfaces") where
  sources := [⟨"33.501", "13.2.3.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase policiesCanBeConfiguredCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has an interface for the manual configuration of the protection policies", done := true }
  broken := { roles := ["SEPP"], deed := "has an interface for the manual configuration of the protection policies", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesCanBeConfigured.watch : Watch policiesCanBeConfigured where read := onOccasion "says what it supports on the service based interfaces" policiesCanBeConfiguredCases

def outgoingPoliciesAreSupportedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["can store and process for outgoing messages a generic data-type encryption policy", "can store and process for outgoing messages data-type encryption policies of one roaming partner", "can store and process for outgoing messages NF API data-type placement mappings", "can store and process for outgoing messages modification policies of one provider", "can store and process for outgoing messages modification policies of one provider and one roaming partner"] }]

/-- For outgoing messages, the SEPP can store and process a generic encryption policy, encryption policies for one partner, the mappings of the APIs, and several modification policies, for one provider or for one provider and one partner. -/
abbrev outgoingPoliciesAreSupported : Rule (SecurityStep "says what it supports on the service based interfaces") where
  sources := [⟨"33.501", "13.2.3.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase outgoingPoliciesAreSupportedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "can store and process for outgoing messages a generic data-type encryption policy", done := true }
  broken := { roles := ["SEPP"], deed := "can store and process for outgoing messages a generic data-type encryption policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outgoingPoliciesAreSupported.watch : Watch outgoingPoliciesAreSupported where read := onOccasion "says what it supports on the service based interfaces" outgoingPoliciesAreSupportedCases

def incomingPoliciesAreSupportedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["can store and process for incoming messages data-type encryption policies of one roaming partner", "can store and process for incoming messages modification policies of one roaming partner that say which of its providers may modify which fields"] }]

/-- For incoming messages, it can store and process, when N32-c is first set up, the encryption policies of a partner, and the policies that say which fields each provider of this partner may modify. -/
abbrev incomingPoliciesAreSupported : Rule (SecurityStep "says what it supports on the service based interfaces") where
  sources := [⟨"33.501", "13.2.3.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase incomingPoliciesAreSupportedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "can store and process for incoming messages data-type encryption policies of one roaming partner", done := true }
  broken := { roles := ["SEPP"], deed := "can store and process for incoming messages data-type encryption policies of one roaming partner", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def incomingPoliciesAreSupported.watch : Watch incomingPoliciesAreSupported where read := onOccasion "says what it supports on the service based interfaces" incomingPoliciesAreSupportedCases

def partnerPolicyComesFirstCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it has a data-type encryption policy specific to the roaming partner"], deeds := ["lets the encryption policy of the roaming partner take precedence over the generic one"] }]

/-- An encryption policy made for the partner comes before the generic one. -/
abbrev partnerPolicyComesFirst : Rule (SecurityStep "chooses the protection policies of a message to be sent on N32") where
  sources := [⟨"33.501", "13.2.3.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase partnerPolicyComesFirstCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it has a data-type encryption policy specific to the roaming partner", true)], deed := "lets the encryption policy of the roaming partner take precedence over the generic one", done := true }
  broken := { roles := ["SEPP"], facts := [("it has a data-type encryption policy specific to the roaming partner", true)], deed := "lets the encryption policy of the roaming partner take precedence over the generic one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partnerPolicyComesFirst.watch : Watch partnerPolicyComesFirst where read := onOccasion "chooses the protection policies of a message to be sent on N32" partnerPolicyComesFirstCases

def configuredPoliciesComeOverTheDefaultCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["applies the default rule on the data-types whose encryption is mandatory by 5.9.3.3", "applies the basic validation rules of 13.2.3.4"] },
   { who := ["SEPP"], so := ["there are manually configured policies"], deeds := ["gives the configured policies precedence over the default rules"] }]

/-- The lowest are the default rules: what 5.9.3.3 has encrypted in any case, and the basic validation rules of 13.2.3.4. Above them are the policies configured by hand, on encryption for this partner, and on modification for this partner and its provider. -/
abbrev configuredPoliciesComeOverTheDefault : Rule (SecurityStep "chooses the protection policies of a message to be sent on N32") where
  sources := [⟨"33.501", "13.2.3.6"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase configuredPoliciesComeOverTheDefaultCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "applies the default rule on the data-types whose encryption is mandatory by 5.9.3.3", done := true }
  broken := { roles := ["SEPP"], deed := "applies the default rule on the data-types whose encryption is mandatory by 5.9.3.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredPoliciesComeOverTheDefault.watch : Watch configuredPoliciesComeOverTheDefault where read := onOccasion "chooses the protection policies of a message to be sent on N32" configuredPoliciesComeOverTheDefaultCases

def receivedPolicyIsComparedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["compares it with the policy configured manually for this roaming partner and provider"] }]

/-- The SEPP compares it with the one configured by hand for this partner and this provider. -/
abbrev receivedPolicyIsCompared : Rule (SecurityStep "receives a protection policy of a roaming partner over N32-c") where
  sources := [⟨"33.501", "13.2.3.6"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase receivedPolicyIsComparedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "compares it with the policy configured manually for this roaming partner and provider", done := true }
  broken := { roles := ["SEPP"], deed := "compares it with the policy configured manually for this roaming partner and provider", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedPolicyIsCompared.watch : Watch receivedPolicyIsCompared where read := onOccasion "receives a protection policy of a roaming partner over N32-c" receivedPolicyIsComparedCases

def mismatchOfPoliciesIsToldCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["the two policies match"], deeds := ["sends the error message of 29.573 6.1.4.3.2 to the peer SEPP, or creates a local warning"] }]

/-- On a mismatch, the policy of the operator decides between two actions: the error message of 29.573 6.1.4.3.2 to the other SEPP, or a local warning. -/
abbrev mismatchOfPoliciesIsTold : Rule (SecurityStep "receives a protection policy of a roaming partner over N32-c") where
  sources := [⟨"33.501", "13.2.3.6"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase mismatchOfPoliciesIsToldCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the two policies match", false)], deed := "sends the error message of 29.573 6.1.4.3.2 to the peer SEPP, or creates a local warning", done := true }
  broken := { roles := ["SEPP"], facts := [("the two policies match", false)], deed := "sends the error message of 29.573 6.1.4.3.2 to the peer SEPP, or creates a local warning", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mismatchOfPoliciesIsTold.watch : Watch mismatchOfPoliciesIsTold where read := onOccasion "receives a protection policy of a roaming partner over N32-c" mismatchOfPoliciesIsToldCases

def matchingPolicyIsNoErrorCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the two policies match"], deeds := ["sends the error message of a policy mismatch to the peer SEPP"] }]

/-- Policies that match bring no such error message. -/
abbrev matchingPolicyIsNoError : Rule (SecurityStep "receives a protection policy of a roaming partner over N32-c") where
  sources := [⟨"33.501", "13.2.3.6"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase matchingPolicyIsNoErrorCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the two policies match", true)], deed := "sends the error message of a policy mismatch to the peer SEPP", done := false }
  broken := { roles := ["SEPP"], facts := [("the two policies match", true)], deed := "sends the error message of a policy mismatch to the peer SEPP", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchingPolicyIsNoError.watch : Watch matchingPolicyIsNoError where read := onOccasion "receives a protection policy of a roaming partner over N32-c" matchingPolicyIsNoErrorCases

end FiveG.Security
