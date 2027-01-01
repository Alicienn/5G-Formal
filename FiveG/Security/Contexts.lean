import FiveG.Security.Events

/-! Who may be given the identity and the security data of a subscriber (33.501 6.3.1), and the security contexts of a UE that is registered twice (6.3.2).
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## identities and security data between networks (33.501 6.3.1) -/

def supiMayBeTransmittedCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the receiver is a core entity of the same serving network domain"], deeds := ["transmits the SUPI in the clear"] },
   { who := ["NF"], so := ["the receiver is a core entity of another 5G serving network domain"], deeds := ["transmits the SUPI in the clear"] },
   { who := ["NF"], so := ["the receiver is an EPC entity", "the SUPI is an IMSI"], deeds := ["transmits the SUPI in the clear"] }]

/-- Between core entities the SUPI may go in the clear, within one serving network domain and to another; to an entity of the EPC too if it is an IMSI. -/
abbrev supiMayBeTransmitted : Rule (SecurityStep "transmits the identity or the security data of a subscriber") where
  sources := [⟨"33.501", "6.3.1.2"⟩, ⟨"33.501", "6.3.1.3"⟩, ⟨"33.501", "6.3.1.4"⟩]
  strength := .may
  actors := ["NF", "AMF"]
  applies x := x.inCase supiMayBeTransmittedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the receiver is a core entity of the same serving network domain", true)], deed := "transmits the SUPI in the clear", done := true }
  broken := { roles := ["NF"], facts := [("the receiver is a core entity of the same serving network domain", true)], deed := "transmits the SUPI in the clear", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiMayBeTransmitted.watch : Watch supiMayBeTransmitted where read := onOccasion "transmits the identity or the security data of a subscriber" supiMayBeTransmittedCases

def otherSupiStaysOutOfEpsCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the receiver is an EPC entity"], no := ["the SUPI is an IMSI", "the receiver is a core entity of the same serving network domain", "the receiver is a core entity of another 5G serving network domain"], deeds := ["transmits the SUPI in the clear"] }]

/-- A SUPI that is no IMSI does not go in the clear to an entity of the EPC. -/
abbrev otherSupiStaysOutOfEps : Rule (SecurityStep "transmits the identity or the security data of a subscriber") where
  sources := [⟨"33.501", "6.3.1.4"⟩]
  strength := .must
  actors := ["NF", "AMF"]
  applies x := x.inCase otherSupiStaysOutOfEpsCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("the receiver is an EPC entity", true), ("the SUPI is an IMSI", false), ("the receiver is a core entity of the same serving network domain", false), ("the receiver is a core entity of another 5G serving network domain", false)], deed := "transmits the SUPI in the clear", done := false }
  broken := { roles := ["NF"], facts := [("the receiver is an EPC entity", true), ("the SUPI is an IMSI", false), ("the receiver is a core entity of the same serving network domain", false), ("the receiver is a core entity of another 5G serving network domain", false)], deed := "transmits the SUPI in the clear", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherSupiStaysOutOfEps.watch : Watch otherSupiStaysOutOfEps where read := onOccasion "transmits the identity or the security data of a subscriber" otherSupiStaysOutOfEpsCases

def contextMayBeTransmittedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the receiver is a core entity of the same serving network domain"], deeds := ["transmits a current 5G security context", "transmits a non-current 5G security context"] },
   { who := ["AMF"], so := ["the receiver is a core entity of another 5G serving network domain", "the security policy of the sending domain allows it"], deeds := ["transmits a current 5G security context"] }]

/-- A 5G security context may go to another core entity of the same serving network domain; to another domain if the policy of the one that sends allows it. -/
abbrev contextMayBeTransmitted : Rule (SecurityStep "transmits the identity or the security data of a subscriber") where
  sources := [⟨"33.501", "6.3.1.2"⟩, ⟨"33.501", "6.3.1.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase contextMayBeTransmittedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the receiver is a core entity of the same serving network domain", true)], deed := "transmits a current 5G security context", done := true }
  broken := { roles := ["AMF"], facts := [("the receiver is a core entity of the same serving network domain", true)], deed := "transmits a current 5G security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextMayBeTransmitted.watch : Watch contextMayBeTransmitted where read := onOccasion "transmits the identity or the security data of a subscriber" contextMayBeTransmittedCases

def contextNeedsThePolicyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the receiver is a core entity of another 5G serving network domain"], no := ["the security policy of the sending domain allows it", "the receiver is a core entity of the same serving network domain"], deeds := ["transmits a current 5G security context"] }]

/-- Without this policy, no 5G security context goes to another 5G serving network domain. -/
abbrev contextNeedsThePolicy : Rule (SecurityStep "transmits the identity or the security data of a subscriber") where
  sources := [⟨"33.501", "6.3.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase contextNeedsThePolicyCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the receiver is a core entity of another 5G serving network domain", true), ("the security policy of the sending domain allows it", false), ("the receiver is a core entity of the same serving network domain", false)], deed := "transmits a current 5G security context", done := false }
  broken := { roles := ["AMF"], facts := [("the receiver is a core entity of another 5G serving network domain", true), ("the security policy of the sending domain allows it", false), ("the receiver is a core entity of the same serving network domain", false)], deed := "transmits a current 5G security context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextNeedsThePolicy.watch : Watch contextNeedsThePolicy where read := onOccasion "transmits the identity or the security data of a subscriber" contextNeedsThePolicyCases

def vectorsAndOldContextsStayCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the receiver is a core entity of another 5G serving network domain"], no := ["the receiver is a core entity of the same serving network domain"], deeds := ["transmits a 5G authentication vector", "transmits a non-current 5G security context"] }]

/-- Neither a 5G authentication vector nor a security context that is not current goes to another 5G serving network domain. -/
abbrev vectorsAndOldContextsStay : Rule (SecurityStep "transmits the identity or the security data of a subscriber") where
  sources := [⟨"33.501", "6.3.1.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase vectorsAndOldContextsStayCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the receiver is a core entity of another 5G serving network domain", true), ("the receiver is a core entity of the same serving network domain", false)], deed := "transmits a 5G authentication vector", done := false }
  broken := { roles := ["AMF"], facts := [("the receiver is a core entity of another 5G serving network domain", true), ("the receiver is a core entity of the same serving network domain", false)], deed := "transmits a 5G authentication vector", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vectorsAndOldContextsStay.watch : Watch vectorsAndOldContextsStay where read := onOccasion "transmits the identity or the security data of a subscriber" vectorsAndOldContextsStayCases

def vectorsStayInTheirSeafCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["transmits a 5G authentication vector"] }]

/-- No 5G authentication vector goes from one SEAF to another. -/
abbrev vectorsStayInTheirSeaf : Rule (SecurityStep "transmits data of a UE to another SEAF") where
  sources := [⟨"33.501", "6.3.1.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase vectorsStayInTheirSeafCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], deed := "transmits a 5G authentication vector", done := false }
  broken := { roles := ["SEAF"], deed := "transmits a 5G authentication vector", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vectorsStayInTheirSeaf.watch : Watch vectorsStayInTheirSeaf where read := onOccasion "transmits data of a UE to another SEAF" vectorsStayInTheirSeafCases

def fiveGSecurityStaysOutOfEpsCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the receiver is an EPC entity"], no := ["the receiver is a core entity of the same serving network domain", "the receiver is a core entity of another 5G serving network domain"], deeds := ["transmits a 5G authentication vector", "transmits an unmodified 5G security context"] }]

/-- An entity of the EPC is given neither a 5G authentication vector, nor a 5G security context that was not mapped. -/
abbrev fiveGSecurityStaysOutOfEps : Rule (SecurityStep "transmits the identity or the security data of a subscriber") where
  sources := [⟨"33.501", "6.3.1.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase fiveGSecurityStaysOutOfEpsCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the receiver is an EPC entity", true), ("the receiver is a core entity of the same serving network domain", false), ("the receiver is a core entity of another 5G serving network domain", false)], deed := "transmits a 5G authentication vector", done := false }
  broken := { roles := ["AMF"], facts := [("the receiver is an EPC entity", true), ("the receiver is a core entity of the same serving network domain", false), ("the receiver is a core entity of another 5G serving network domain", false)], deed := "transmits a 5G authentication vector", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fiveGSecurityStaysOutOfEps.watch : Watch fiveGSecurityStaysOutOfEps where read := onOccasion "transmits the identity or the security data of a subscriber" fiveGSecurityStaysOutOfEpsCases

def epsVectorsStayInEpsCases : List SecurityCase :=
  [{ who := ["MME"], deeds := ["transmits it to a 5G core entity"] }]

/-- An EPS authentication vector that was not used goes to no entity of the 5GC. -/
abbrev epsVectorsStayInEps : Rule (SecurityStep "holds an unused EPS authentication vector") where
  sources := [⟨"33.501", "6.3.1.4"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase epsVectorsStayInEpsCases
  demands x := x.done = false
  respected := { roles := ["MME"], deed := "transmits it to a 5G core entity", done := false }
  broken := { roles := ["MME"], deed := "transmits it to a 5G core entity", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsVectorsStayInEps.watch : Watch epsVectorsStayInEps where read := onOccasion "holds an unused EPS authentication vector" epsVectorsStayInEpsCases

def receivedVectorsAreDroppedCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["drops the vector"] }]

/-- The SEAF drops the unused vectors that it is given, for instance by an MME in a move. -/
abbrev receivedVectorsAreDropped : Rule (SecurityStep "receives an unused authentication vector from an EPC entity") where
  sources := [⟨"33.501", "6.3.1.4"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase receivedVectorsAreDroppedCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "drops the vector", done := true }
  broken := { roles := ["SEAF"], deed := "drops the vector", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedVectorsAreDropped.watch : Watch receivedVectorsAreDropped where read := onOccasion "receives an unused authentication vector from an EPC entity" receivedVectorsAreDroppedCases

def receivedVectorsAreNotProcessedCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["processes the vector"] }]

/-- It does nothing with them before. -/
abbrev receivedVectorsAreNotProcessed : Rule (SecurityStep "receives an unused authentication vector from an EPC entity") where
  sources := [⟨"33.501", "6.3.1.4"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase receivedVectorsAreNotProcessedCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], deed := "processes the vector", done := false }
  broken := { roles := ["SEAF"], deed := "processes the vector", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedVectorsAreNotProcessed.watch : Watch receivedVectorsAreNotProcessed where read := onOccasion "receives an unused authentication vector from an EPC entity" receivedVectorsAreNotProcessedCases

def oldEntityDeletesCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the receiver is a core entity of the same serving network domain"], deeds := ["deletes the transmitted data"] }]

/-- Within one serving network domain, the entity that handed the identities and the security data over to a new one deletes them. -/
abbrev oldEntityDeletes : Rule (SecurityStep "has transmitted the identity and the security data of a UE to a new entity") where
  sources := [⟨"33.501", "6.3.1.2"⟩]
  strength := .must
  actors := ["NF", "AMF"]
  applies x := x.inCase oldEntityDeletesCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the receiver is a core entity of the same serving network domain", true)], deed := "deletes the transmitted data", done := true }
  broken := { roles := ["NF"], facts := [("the receiver is a core entity of the same serving network domain", true)], deed := "deletes the transmitted data", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldEntityDeletes.watch : Watch oldEntityDeletes where read := onOccasion "has transmitted the identity and the security data of a UE to a new entity" oldEntityDeletesCases

/-! ## registration over two accesses (33.501 6.3.2) -/

def twoNetworksHaveTwoContextsCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["maintains and uses one 5G security context per PLMN independently", "has established each context by its own primary authentication", "has both contexts as current"] }]

/-- The UE has one 5G security context for each of the two serving networks; it maintains and uses them independently; both are current; each comes from its own successful primary authentication with the home network. -/
abbrev twoNetworksHaveTwoContexts : Rule (SecurityStep "is registered in two PLMNs over two accesses") where
  sources := [⟨"33.501", "6.3.2.1"⟩, ⟨"33.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase twoNetworksHaveTwoContextsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "maintains and uses one 5G security context per PLMN independently", done := true }
  broken := { roles := ["UE"], deed := "maintains and uses one 5G security context per PLMN independently", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoNetworksHaveTwoContexts.watch : Watch twoNetworksHaveTwoContexts where read := onOccasion "is registered in two PLMNs over two accesses" twoNetworksHaveTwoContextsCases

def twoContextsAreStoredCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM supports 5G parameters storage"], deeds := ["stores both contexts on the USIM"] },
   { who := ["ME"], no := ["the USIM supports 5G parameters storage"], deeds := ["stores both contexts in the non-volatile memory of the ME"] }]

/-- The ME stores both contexts on the USIM if it supports the storage of 5G parameters, in its own non-volatile memory otherwise. -/
abbrev twoContextsAreStored : Rule (SecurityStep "is registered in two PLMNs over two accesses") where
  sources := [⟨"33.501", "6.3.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase twoContextsAreStoredCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the USIM supports 5G parameters storage", true)], deed := "stores both contexts on the USIM", done := true }
  broken := { roles := ["ME"], facts := [("the USIM supports 5G parameters storage", true)], deed := "stores both contexts on the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoContextsAreStored.watch : Watch twoContextsAreStored where read := onOccasion "is registered in two PLMNs over two accesses" twoContextsAreStoredCases

def latestKausfIsUsedCases : List SecurityCase :=
  [{ who := ["UE", "AUSF"], deeds := ["uses the KAUSF of the latest successful authentication"] }]

/-- The UE and the home network use the KAUSF of the latest successful authentication, whichever access it was made over. -/
abbrev latestKausfIsUsed : Rule (SecurityStep "uses KAUSF for a UE registered over two accesses") where
  sources := [⟨"33.501", "6.3.2.1"⟩]
  strength := .must
  actors := ["UE", "AUSF"]
  applies x := x.inCase latestKausfIsUsedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the KAUSF of the latest successful authentication", done := true }
  broken := { roles := ["UE"], deed := "uses the KAUSF of the latest successful authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def latestKausfIsUsed.watch : Watch latestKausfIsUsed where read := onOccasion "uses KAUSF for a UE registered over two accesses" latestKausfIsUsedCases

def homeNetworkKeepsKausfCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the UE is registered over the other access"], deeds := ["keeps the latest KAUSF"] }]

/-- While the UE is still registered over the other access, the home network keeps the latest KAUSF. -/
abbrev homeNetworkKeepsKausf : Rule (SecurityStep "learns that a UE is deregistered from the access of its latest authentication") where
  sources := [⟨"33.501", "6.3.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase homeNetworkKeepsKausfCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the UE is registered over the other access", true)], deed := "keeps the latest KAUSF", done := true }
  broken := { roles := ["AUSF"], facts := [("the UE is registered over the other access", true)], deed := "keeps the latest KAUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeNetworkKeepsKausf.watch : Watch homeNetworkKeepsKausf where read := onOccasion "learns that a UE is deregistered from the access of its latest authentication" homeNetworkKeepsKausfCases

def twoConnectionsAreMadeCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["establishes two NAS connections"] }]

/-- A UE that is registered over 3GPP and over non-3GPP access has two NAS connections with the network, whether it is in one AMF of one PLMN or in two PLMNs. -/
abbrev twoConnectionsAreMade : Rule (SecurityStep "is registered over 3GPP access and over non-3GPP access") where
  sources := [⟨"33.501", "6.3.2.0"⟩, ⟨"33.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase twoConnectionsAreMadeCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "establishes two NAS connections", done := true }
  broken := { roles := ["UE"], deed := "establishes two NAS connections", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoConnectionsAreMade.watch : Watch twoConnectionsAreMade where read := onOccasion "is registered over 3GPP access and over non-3GPP access" twoConnectionsAreMadeCases

def amfChecksAuthenticationCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["checks whether the UE is authenticated"] }]

/-- The AMF should look whether the network has already authenticated the UE. -/
abbrev amfChecksAuthentication : Rule (SecurityStep "receives a registration request over a second access") where
  sources := [⟨"33.501", "6.3.2.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase amfChecksAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "checks whether the UE is authenticated", done := true }
  broken := { roles := ["AMF"], deed := "checks whether the UE is authenticated", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfChecksAuthentication.watch : Watch amfChecksAuthentication where read := onOccasion "receives a registration request over a second access" amfChecksAuthenticationCases

def amfMaySkipAuthenticationCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a 5G security context of the UE is available"], deeds := ["skips a new authentication"] }]

/-- With a security context of the UE that it finds by the 5G-GUTI, the AMF may do without a new authentication. -/
abbrev amfMaySkipAuthentication : Rule (SecurityStep "receives a registration request over a second access") where
  sources := [⟨"33.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMaySkipAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("a 5G security context of the UE is available", true)], deed := "skips a new authentication", done := true }
  broken := { roles := ["AMF"], facts := [("a 5G security context of the UE is available", true)], deed := "skips a new authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMaySkipAuthentication.watch : Watch amfMaySkipAuthentication where read := onOccasion "receives a registration request over a second access" amfMaySkipAuthenticationCases

def amfNeedsAContextToSkipCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["a 5G security context of the UE is available"], deeds := ["skips a new authentication"] }]

/-- Without such a context, the AMF does not skip the authentication. -/
abbrev amfNeedsAContextToSkip : Rule (SecurityStep "receives a registration request over a second access") where
  sources := [⟨"33.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfNeedsAContextToSkipCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("a 5G security context of the UE is available", false)], deed := "skips a new authentication", done := false }
  broken := { roles := ["AMF"], facts := [("a 5G security context of the UE is available", false)], deed := "skips a new authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfNeedsAContextToSkip.watch : Watch amfNeedsAContextToSkip where read := onOccasion "receives a registration request over a second access" amfNeedsAContextToSkipCases

def commonContextIsUsedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the common 5G NAS security context is available"], deeds := ["protects the registration with the common 5G NAS security context"] }]

/-- When the AMF runs no new authentication, the UE uses the common 5G NAS security context at once, and protects with it the registration over non-3GPP access. -/
abbrev commonContextIsUsed : Rule (SecurityStep "registers over non-3GPP access with the AMF that serves it over 3GPP access") where
  sources := [⟨"33.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase commonContextIsUsedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the common 5G NAS security context is available", true)], deed := "protects the registration with the common 5G NAS security context", done := true }
  broken := { roles := ["UE"], facts := [("the common 5G NAS security context is available", true)], deed := "protects the registration with the common 5G NAS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonContextIsUsed.watch : Watch commonContextIsUsed where read := onOccasion "registers over non-3GPP access with the AMF that serves it over 3GPP access" commonContextIsUsedCases

def storedCountsAreUsedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the common 5G NAS security context is available", "NAS COUNTs for non-3GPP access are stored for the PLMN"], deeds := ["uses the stored NAS COUNTs of non-3GPP access"] }]

/-- With NAS COUNTs of non-3GPP access stored for the PLMN, the UE protects the registration with them. -/
abbrev storedCountsAreUsed : Rule (SecurityStep "registers over non-3GPP access with the AMF that serves it over 3GPP access") where
  sources := [⟨"33.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storedCountsAreUsedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the common 5G NAS security context is available", true), ("NAS COUNTs for non-3GPP access are stored for the PLMN", true)], deed := "uses the stored NAS COUNTs of non-3GPP access", done := true }
  broken := { roles := ["UE"], facts := [("the common 5G NAS security context is available", true), ("NAS COUNTs for non-3GPP access are stored for the PLMN", true)], deed := "uses the stored NAS COUNTs of non-3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedCountsAreUsed.watch : Watch storedCountsAreUsed where read := onOccasion "registers over non-3GPP access with the AMF that serves it over 3GPP access" storedCountsAreUsedCases

def newCountsAreZeroCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the common 5G NAS security context is available"], no := ["NAS COUNTs for non-3GPP access are stored for the PLMN"], deeds := ["sets the uplink and downlink NAS COUNT of non-3GPP access to zero before use"] }]

/-- Without them the context is used over non-3GPP access for the first time, and the UE first sets both NAS COUNTs of this access, uplink and downlink, to zero. -/
abbrev newCountsAreZero : Rule (SecurityStep "registers over non-3GPP access with the AMF that serves it over 3GPP access") where
  sources := [⟨"33.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase newCountsAreZeroCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the common 5G NAS security context is available", true), ("NAS COUNTs for non-3GPP access are stored for the PLMN", false)], deed := "sets the uplink and downlink NAS COUNT of non-3GPP access to zero before use", done := true }
  broken := { roles := ["UE"], facts := [("the common 5G NAS security context is available", true), ("NAS COUNTs for non-3GPP access are stored for the PLMN", false)], deed := "sets the uplink and downlink NAS COUNT of non-3GPP access to zero before use", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newCountsAreZero.watch : Watch newCountsAreZero where read := onOccasion "registers over non-3GPP access with the AMF that serves it over 3GPP access" newCountsAreZeroCases

def storedCountsAreNotResetCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the common 5G NAS security context is available", "NAS COUNTs for non-3GPP access are stored for the PLMN"], deeds := ["sets the uplink and downlink NAS COUNT of non-3GPP access to zero before use"] }]

/-- The UE does not set to zero the NAS COUNTs that are stored. -/
abbrev storedCountsAreNotReset : Rule (SecurityStep "registers over non-3GPP access with the AMF that serves it over 3GPP access") where
  sources := [⟨"33.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storedCountsAreNotResetCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the common 5G NAS security context is available", true), ("NAS COUNTs for non-3GPP access are stored for the PLMN", true)], deed := "sets the uplink and downlink NAS COUNT of non-3GPP access to zero before use", done := false }
  broken := { roles := ["UE"], facts := [("the common 5G NAS security context is available", true), ("NAS COUNTs for non-3GPP access are stored for the PLMN", true)], deed := "sets the uplink and downlink NAS COUNT of non-3GPP access to zero before use", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedCountsAreNotReset.watch : Watch storedCountsAreNotReset where read := onOccasion "registers over non-3GPP access with the AMF that serves it over 3GPP access" storedCountsAreNotResetCases

def commonContextIsEstablishedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["establishes a common NAS security context with a single set of NAS keys and algorithms", "stores a pair of NAS COUNTs for each access in the common context"] }]

/-- The AMF and the UE set up one common NAS security context, with a single set of NAS keys and algorithms. It also holds what belongs to each NAS connection, such as a pair of NAS COUNTs for each access. -/
abbrev commonContextIsEstablished : Rule (SecurityStep "sets up NAS security at the first registration over any access") where
  sources := [⟨"33.501", "6.3.2.2"⟩, ⟨"33.501", "6.4.2.2"⟩, ⟨"33.501", "6.4.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase commonContextIsEstablishedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "establishes a common NAS security context with a single set of NAS keys and algorithms", done := true }
  broken := { roles := ["UE"], deed := "establishes a common NAS security context with a single set of NAS keys and algorithms", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonContextIsEstablished.watch : Watch commonContextIsEstablished where read := onOccasion "sets up NAS security at the first registration over any access" commonContextIsEstablishedCases

end FiveG.Security
