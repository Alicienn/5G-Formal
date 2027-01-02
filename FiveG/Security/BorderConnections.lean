import FiveG.Security.Events

/-! The connections between two SEPPs: the choice of the mechanism (33.501 13.5), the protection of N32-c and N32-f and their trust anchors (13.1.2), the negotiation of the parameters of PRINS over N32-c (13.2.2).
"The mechanism" is PRINS or TLS. A SEPP of an operator group roaming hub in the same security domain counts as the SEPP of an operator; how the border elements of the group speak with it is left out by the text. A "Roaming Intermediary" stands between the two SEPPs. What a security profile of PRINS holds is not specified.
`BorderMessages.lean` has what the messages over N32-c show of the same steps. -/
namespace FiveG.Security

/-! ## Choice of the mechanism (33.501 13.5) -/

def nothingPassesBeforeTheAgreementCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["a mechanism is agreed with the peer SEPP"], deeds := ["conveys signalling of NF services over N32-f"] }]

/-- As long as the two SEPPs have agreed on no mechanism, no signalling of NF services goes over N32-f. -/
abbrev nothingPassesBeforeTheAgreement : Rule (SecurityStep "needs a mechanism to protect N32-f with a peer SEPP") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase nothingPassesBeforeTheAgreementCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("a mechanism is agreed with the peer SEPP", false)], deed := "conveys signalling of NF services over N32-f", done := false }
  broken := { roles := ["SEPP"], facts := [("a mechanism is agreed with the peer SEPP", false)], deed := "conveys signalling of NF services over N32-f", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nothingPassesBeforeTheAgreement.watch : Watch nothingPassesBeforeTheAgreement where read := onOccasion "needs a mechanism to protect N32-f with a peer SEPP" nothingPassesBeforeTheAgreementCases

def capabilitiesAreNegotiatedCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["a mechanism is agreed with the peer SEPP"], deeds := ["negotiates the security capabilities with the peer SEPP over N32-c"] },
   { who := ["SEPP"], so := ["its own security capabilities were updated"], deeds := ["negotiates the security capabilities with the peer SEPP over N32-c"] }]

/-- A SEPP negotiates over N32-c when it finds that there is no agreed mechanism, and when its own security capabilities were updated. -/
abbrev capabilitiesAreNegotiated : Rule (SecurityStep "needs a mechanism to protect N32-f with a peer SEPP") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase capabilitiesAreNegotiatedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("a mechanism is agreed with the peer SEPP", false)], deed := "negotiates the security capabilities with the peer SEPP over N32-c", done := true }
  broken := { roles := ["SEPP"], facts := [("a mechanism is agreed with the peer SEPP", false)], deed := "negotiates the security capabilities with the peer SEPP over N32-c", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesAreNegotiated.watch : Watch capabilitiesAreNegotiated where read := onOccasion "needs a mechanism to protect N32-f with a peer SEPP" capabilitiesAreNegotiatedCases

def negotiationIsProtectedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses a mutually authenticated TLS connection", "has integrity, confidentiality and replay protection on this connection", "follows the profiles of 33.210 6.2 for the authentication by certificates"] }]

/-- The negotiation is under a TLS connection where both SEPPs are authenticated, with integrity, confidentiality and protection against replay. The certificates follow the profiles of 33.210 6.2. -/
abbrev negotiationIsProtected : Rule (SecurityStep "negotiates the security mechanism of N32-f over N32-c") where
  sources := [⟨"33.501", "13.5"⟩, ⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase negotiationIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "uses a mutually authenticated TLS connection", done := true }
  broken := { roles := ["SEPP"], deed := "uses a mutually authenticated TLS connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def negotiationIsProtected.watch : Watch negotiationIsProtected where read := onOccasion "negotiates the security mechanism of N32-f over N32-c" negotiationIsProtectedCases

def initiatorOffersItsMechanismsCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it initiated the TLS connection"], deeds := ["sends a POST request to the exchange-capability resource of the other SEPP", "includes the security mechanisms that it supports", "orders the mechanisms by its own priority"] }]

/-- The SEPP that opened the TLS connection posts the mechanisms that it supports to the exchange-capability resource of the other, those that it prefers first. -/
abbrev initiatorOffersItsMechanisms : Rule (SecurityStep "negotiates the security mechanism of N32-f over N32-c") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase initiatorOffersItsMechanismsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it initiated the TLS connection", true)], deed := "sends a POST request to the exchange-capability resource of the other SEPP", done := true }
  broken := { roles := ["SEPP"], facts := [("it initiated the TLS connection", true)], deed := "sends a POST request to the exchange-capability resource of the other SEPP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiatorOffersItsMechanisms.watch : Watch initiatorOffersItsMechanisms where read := onOccasion "negotiates the security mechanism of N32-f over N32-c" initiatorOffersItsMechanismsCases

def responderSelectsAMechanismCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["it initiated the TLS connection"], deeds := ["compares the mechanisms received with its own", "selects by its local policy a mechanism that both SEPPs support", "answers with the mechanism that it selected"] }]

/-- The other SEPP compares them with its own, selects by its local policy one that both support, and answers with it. -/
abbrev responderSelectsAMechanism : Rule (SecurityStep "negotiates the security mechanism of N32-f over N32-c") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase responderSelectsAMechanismCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it initiated the TLS connection", false)], deed := "compares the mechanisms received with its own", done := true }
  broken := { roles := ["SEPP"], facts := [("it initiated the TLS connection", false)], deed := "compares the mechanisms received with its own", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responderSelectsAMechanism.watch : Watch responderSelectsAMechanism where read := onOccasion "negotiates the security mechanism of N32-f over N32-c" responderSelectsAMechanismCases

def unsharedMechanismIsNotSelectedCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["it initiated the TLS connection"], deeds := ["selects a mechanism that one of the SEPPs does not support"] }]

/-- It selects none that one of the two does not support. -/
abbrev unsharedMechanismIsNotSelected : Rule (SecurityStep "negotiates the security mechanism of N32-f over N32-c") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase unsharedMechanismIsNotSelectedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("it initiated the TLS connection", false)], deed := "selects a mechanism that one of the SEPPs does not support", done := false }
  broken := { roles := ["SEPP"], facts := [("it initiated the TLS connection", false)], deed := "selects a mechanism that one of the SEPPs does not support", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsharedMechanismIsNotSelected.watch : Watch unsharedMechanismIsNotSelected where read := onOccasion "negotiates the security mechanism of N32-f over N32-c" unsharedMechanismIsNotSelectedCases

def selectedMechanismIsAppliedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["PRINS was selected"], deeds := ["behaves as clause 13.2 specifies"] },
   { who := ["SEPP"], so := ["TLS was selected"], deeds := ["behaves as clause 13.1.2 specifies", "tears down the N32-c connection", "forwards the signalling of NF services over N32-f by a TLS connection"] }]

/-- After PRINS is selected, the SEPPs go by 13.2. After TLS, they go by 13.1.2, close N32-c, and send the signalling of NF services over N32-f by a TLS connection. -/
abbrev selectedMechanismIsApplied : Rule (SecurityStep "has the mechanism of N32-f selected with a peer SEPP") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase selectedMechanismIsAppliedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("PRINS was selected", true)], deed := "behaves as clause 13.2 specifies", done := true }
  broken := { roles := ["SEPP"], facts := [("PRINS was selected", true)], deed := "behaves as clause 13.2 specifies", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedMechanismIsApplied.watch : Watch selectedMechanismIsApplied where read := onOccasion "has the mechanism of N32-f selected with a peer SEPP" selectedMechanismIsAppliedCases

def unknownMechanismEndsTheConnectionCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["a mechanism outside Table 13.5-1 was selected"], deeds := ["terminates the N32-c TLS connection"] }]

/-- After a mechanism that the table does not have, both SEPPs end the TLS connection of N32-c. -/
abbrev unknownMechanismEndsTheConnection : Rule (SecurityStep "has the mechanism of N32-f selected with a peer SEPP") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase unknownMechanismEndsTheConnectionCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("a mechanism outside Table 13.5-1 was selected", true)], deed := "terminates the N32-c TLS connection", done := true }
  broken := { roles := ["SEPP"], facts := [("a mechanism outside Table 13.5-1 was selected", true)], deed := "terminates the N32-c TLS connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownMechanismEndsTheConnection.watch : Watch unknownMechanismEndsTheConnection where read := onOccasion "has the mechanism of N32-f selected with a peer SEPP" unknownMechanismEndsTheConnectionCases

/-! ## Trust anchors (33.501 13.1.2) -/

def seppHasTrustAnchorsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["maintains a set of trust anchors", "gives each trust anchor of N32-c and of N32-f with TLS a list of trusted root certificates and a list of PLMN-IDs"] }]

/-- The SEPP has a set of trust anchors. One for N32-c, or for N32-f under TLS, is a list of trusted root certificates and the list of the PLMN-IDs that go with it. -/
abbrev seppHasTrustAnchors : Rule (SecurityStep "maintains its trust anchors") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppHasTrustAnchorsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "maintains a set of trust anchors", done := true }
  broken := { roles := ["SEPP"], deed := "maintains a set of trust anchors", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppHasTrustAnchors.watch : Watch seppHasTrustAnchors where read := onOccasion "maintains its trust anchors" seppHasTrustAnchorsCases

def prinsAnchorMayNameIntermediariesCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["lists the identifiers of a Roaming Intermediary in a trust anchor of NDS/IP or TLS VPN under PRINS"] }]

/-- A trust anchor for the NDS/IP or the TLS VPN under PRINS can also list the identifiers of one Roaming Intermediary. -/
abbrev prinsAnchorMayNameIntermediaries : Rule (SecurityStep "maintains its trust anchors") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase prinsAnchorMayNameIntermediariesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "lists the identifiers of a Roaming Intermediary in a trust anchor of NDS/IP or TLS VPN under PRINS", done := true }
  broken := { roles := ["SEPP"], deed := "lists the identifiers of a Roaming Intermediary in a trust anchor of NDS/IP or TLS VPN under PRINS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prinsAnchorMayNameIntermediaries.watch : Watch prinsAnchorMayNameIntermediaries where read := onOccasion "maintains its trust anchors" prinsAnchorMayNameIntermediariesCases

def identifierHasOneAnchorCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has one PLMN-ID in two trust anchors of the same use", "has one identifier of a Roaming Intermediary in two trust anchors"] }]

/-- No PLMN-ID and no identifier of an intermediary is in two trust anchors. This is asked among the anchors of one use: the PLMN behind an intermediary has its place in the anchor of N32-c and in that of the intermediary. -/
abbrev identifierHasOneAnchor : Rule (SecurityStep "maintains its trust anchors") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase identifierHasOneAnchorCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], deed := "has one PLMN-ID in two trust anchors of the same use", done := false }
  broken := { roles := ["SEPP"], deed := "has one PLMN-ID in two trust anchors of the same use", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifierHasOneAnchor.watch : Watch identifierHasOneAnchor where read := onOccasion "maintains its trust anchors" identifierHasOneAnchorCases

def certificateFindsItsAnchorCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["maps the PLMN-ID of the certificate to its trust anchor for the verification of the chain"] }]

/-- The PLMN-ID of the certificate leads to the trust anchor with which the chain is verified. -/
abbrev certificateFindsItsAnchor : Rule (SecurityStep "verifies the certificate of the remote SEPP when N32-c is set up") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase certificateFindsItsAnchorCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "maps the PLMN-ID of the certificate to its trust anchor for the verification of the chain", done := true }
  broken := { roles := ["SEPP"], deed := "maps the PLMN-ID of the certificate to its trust anchor for the verification of the chain", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def certificateFindsItsAnchor.watch : Watch certificateFindsItsAnchor where read := onOccasion "verifies the certificate of the remote SEPP when N32-c is set up" certificateFindsItsAnchorCases

def otherRootsAreNotTrustedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["trusts a root certificate that is not in the list of this trust anchor"] }]

/-- In this verification no root certificate is trusted but those that this anchor lists. -/
abbrev otherRootsAreNotTrusted : Rule (SecurityStep "verifies the certificate of the remote SEPP when N32-c is set up") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase otherRootsAreNotTrustedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], deed := "trusts a root certificate that is not in the list of this trust anchor", done := false }
  broken := { roles := ["SEPP"], deed := "trusts a root certificate that is not in the list of this trust anchor", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherRootsAreNotTrusted.watch : Watch otherRootsAreNotTrusted where read := onOccasion "verifies the certificate of the remote SEPP when N32-c is set up" otherRootsAreNotTrustedCases

def certificateOfSeveralAnchorsIsRejectedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the certificate has PLMN-IDs that are mapped to different trust anchors"], deeds := ["rejects the certificate"] }]

/-- A certificate whose PLMN-IDs lead to several trust anchors is rejected. -/
abbrev certificateOfSeveralAnchorsIsRejected : Rule (SecurityStep "verifies the certificate of the remote SEPP when N32-c is set up") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase certificateOfSeveralAnchorsIsRejectedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the certificate has PLMN-IDs that are mapped to different trust anchors", true)], deed := "rejects the certificate", done := true }
  broken := { roles := ["SEPP"], facts := [("the certificate has PLMN-IDs that are mapped to different trust anchors", true)], deed := "rejects the certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def certificateOfSeveralAnchorsIsRejected.watch : Watch certificateOfSeveralAnchorsIsRejected where read := onOccasion "verifies the certificate of the remote SEPP when N32-c is set up" certificateOfSeveralAnchorsIsRejectedCases

def intermediaryFindsItsAnchorCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["maps the identifier of the Roaming Intermediary to its trust anchor for the verification of the chain"] }]

/-- The identifier of the intermediary, taken from its certificate, leads to the trust anchor for PRINS. -/
abbrev intermediaryFindsItsAnchor : Rule (SecurityStep "verifies the certificate of a Roaming Intermediary when NDS/IP or a TLS VPN is set up") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .should
  actors := ["SEPP"]
  applies x := x.inCase intermediaryFindsItsAnchorCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "maps the identifier of the Roaming Intermediary to its trust anchor for the verification of the chain", done := true }
  broken := { roles := ["SEPP"], deed := "maps the identifier of the Roaming Intermediary to its trust anchor for the verification of the chain", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediaryFindsItsAnchor.watch : Watch intermediaryFindsItsAnchor where read := onOccasion "verifies the certificate of a Roaming Intermediary when NDS/IP or a TLS VPN is set up" intermediaryFindsItsAnchorCases

def otherRootsOfAnIntermediaryAreNotTrustedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it mapped the identifier to a trust anchor"], deeds := ["trusts a root certificate that is not in the list of this trust anchor"] }]

/-- The root certificates of the list of this anchor are then the only ones trusted. -/
abbrev otherRootsOfAnIntermediaryAreNotTrusted : Rule (SecurityStep "verifies the certificate of a Roaming Intermediary when NDS/IP or a TLS VPN is set up") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase otherRootsOfAnIntermediaryAreNotTrustedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("it mapped the identifier to a trust anchor", true)], deed := "trusts a root certificate that is not in the list of this trust anchor", done := false }
  broken := { roles := ["SEPP"], facts := [("it mapped the identifier to a trust anchor", true)], deed := "trusts a root certificate that is not in the list of this trust anchor", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherRootsOfAnIntermediaryAreNotTrusted.watch : Watch otherRootsOfAnIntermediaryAreNotTrusted where read := onOccasion "verifies the certificate of a Roaming Intermediary when NDS/IP or a TLS VPN is set up" otherRootsOfAnIntermediaryAreNotTrustedCases

def intermediaryOfSeveralAnchorsIsRejectedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the certificate has identifiers that are mapped to different trust anchors"], deeds := ["rejects the certificate"] }]

/-- It rejects a certificate with several identifiers that lead to different anchors. -/
abbrev intermediaryOfSeveralAnchorsIsRejected : Rule (SecurityStep "verifies the certificate of a Roaming Intermediary when NDS/IP or a TLS VPN is set up") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .should
  actors := ["SEPP"]
  applies x := x.inCase intermediaryOfSeveralAnchorsIsRejectedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the certificate has identifiers that are mapped to different trust anchors", true)], deed := "rejects the certificate", done := true }
  broken := { roles := ["SEPP"], facts := [("the certificate has identifiers that are mapped to different trust anchors", true)], deed := "rejects the certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediaryOfSeveralAnchorsIsRejected.watch : Watch intermediaryOfSeveralAnchorsIsRejected where read := onOccasion "verifies the certificate of a Roaming Intermediary when NDS/IP or a TLS VPN is set up" intermediaryOfSeveralAnchorsIsRejectedCases

/-! ## Protection of N32-c and N32-f (33.501 13.1.2) -/

def controlConnectionUsesTlsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses TLS"] }]

/-- N32-c is a TLS connection. -/
abbrev controlConnectionUsesTls : Rule (SecurityStep "sets up an N32-c connection with another SEPP") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase controlConnectionUsesTlsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "uses TLS", done := true }
  broken := { roles := ["SEPP"], deed := "uses TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlConnectionUsesTls.watch : Watch controlConnectionUsesTls where read := onOccasion "sets up an N32-c connection with another SEPP" controlConnectionUsesTlsCases

def directSeppsUseTlsCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["there are Roaming Intermediaries between the SEPPs"], deeds := ["uses TLS"] }]

/-- With no intermediary between the SEPPs, N32-f is protected by TLS. -/
abbrev directSeppsUseTls : Rule (SecurityStep "protects its N32-f connection with another SEPP") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase directSeppsUseTlsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("there are Roaming Intermediaries between the SEPPs", false)], deed := "uses TLS", done := true }
  broken := { roles := ["SEPP"], facts := [("there are Roaming Intermediaries between the SEPPs", false)], deed := "uses TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directSeppsUseTls.watch : Watch directSeppsUseTls where read := onOccasion "protects its N32-f connection with another SEPP" directSeppsUseTlsCases

def routingIntermediariesLeaveTheChoiceCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["there are Roaming Intermediaries between the SEPPs"], no := ["the Roaming Intermediaries offer services that observe, change or complete the information"], deeds := ["uses TLS or PRINS"] }]

/-- With intermediaries that do nothing but route IP, it is protected by TLS or by PRINS. -/
abbrev routingIntermediariesLeaveTheChoice : Rule (SecurityStep "protects its N32-f connection with another SEPP") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase routingIntermediariesLeaveTheChoiceCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("there are Roaming Intermediaries between the SEPPs", true), ("the Roaming Intermediaries offer services that observe, change or complete the information", false)], deed := "uses TLS or PRINS", done := true }
  broken := { roles := ["SEPP"], facts := [("there are Roaming Intermediaries between the SEPPs", true), ("the Roaming Intermediaries offer services that observe, change or complete the information", false)], deed := "uses TLS or PRINS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingIntermediariesLeaveTheChoice.watch : Watch routingIntermediariesLeaveTheChoice where read := onOccasion "protects its N32-f connection with another SEPP" routingIntermediariesLeaveTheChoiceCases

def servingIntermediariesNeedPrinsCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["there are Roaming Intermediaries between the SEPPs", "the Roaming Intermediaries offer services that observe, change or complete the information"], deeds := ["uses PRINS"] }]

/-- With intermediaries whose services need to see the information, or to change or complete it, it is protected by PRINS. -/
abbrev servingIntermediariesNeedPrins : Rule (SecurityStep "protects its N32-f connection with another SEPP") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase servingIntermediariesNeedPrinsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("there are Roaming Intermediaries between the SEPPs", true), ("the Roaming Intermediaries offer services that observe, change or complete the information", true)], deed := "uses PRINS", done := true }
  broken := { roles := ["SEPP"], facts := [("there are Roaming Intermediaries between the SEPPs", true), ("the Roaming Intermediaries offer services that observe, change or complete the information", true)], deed := "uses PRINS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servingIntermediariesNeedPrins.watch : Watch servingIntermediariesNeedPrins where read := onOccasion "protects its N32-f connection with another SEPP" servingIntermediariesNeedPrinsCases

def connectionsAreDistinctCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses the TLS connection of N32-c for N32-f"] }]

/-- N32-f does not share the TLS connection of N32-c. -/
abbrev connectionsAreDistinct : Rule (SecurityStep "protects its N32-f connection with another SEPP") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase connectionsAreDistinctCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], deed := "uses the TLS connection of N32-c for N32-f", done := false }
  broken := { roles := ["SEPP"], deed := "uses the TLS connection of N32-c for N32-f", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionsAreDistinct.watch : Watch connectionsAreDistinct where read := onOccasion "protects its N32-f connection with another SEPP" connectionsAreDistinctCases

def forwardingGoesWithItsControlCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["correlates the N32-f connection with the N32-c connection"] },
   { who := ["SEPP"], so := ["the peer network is a PLMN"], deeds := ["compares the PLMN-IDs in the certificates of N32-c and of N32-f"] },
   { who := ["SEPP"], so := ["the peer network is an SNPN"], deeds := ["compares the SNPN-IDs in the certificates of N32-c and of N32-f"] }]

/-- The SEPP correlates the two connections, and compares the identities in the certificates of both: the PLMN-IDs of a PLMN, the SNPN-ID of an SNPN. -/
abbrev forwardingGoesWithItsControl : Rule (SecurityStep "has an N32-f connection with TLS that goes with an N32-c connection") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase forwardingGoesWithItsControlCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "correlates the N32-f connection with the N32-c connection", done := true }
  broken := { roles := ["SEPP"], deed := "correlates the N32-f connection with the N32-c connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardingGoesWithItsControl.watch : Watch forwardingGoesWithItsControl where read := onOccasion "has an N32-f connection with TLS that goes with an N32-c connection" forwardingGoesWithItsControlCases

def widerCertificateIsRejectedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the peer network is a PLMN", "the N32-f certificate has a PLMN-ID that the N32-c certificate does not have"], deeds := ["rejects the N32-f certificate"] }]

/-- A certificate for N32-f with a PLMN-ID that the one for N32-c does not have is rejected. -/
abbrev widerCertificateIsRejected : Rule (SecurityStep "has an N32-f connection with TLS that goes with an N32-c connection") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase widerCertificateIsRejectedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the peer network is a PLMN", true), ("the N32-f certificate has a PLMN-ID that the N32-c certificate does not have", true)], deed := "rejects the N32-f certificate", done := true }
  broken := { roles := ["SEPP"], facts := [("the peer network is a PLMN", true), ("the N32-f certificate has a PLMN-ID that the N32-c certificate does not have", true)], deed := "rejects the N32-f certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def widerCertificateIsRejected.watch : Watch widerCertificateIsRejected where read := onOccasion "has an N32-f connection with TLS that goes with an N32-c connection" widerCertificateIsRejectedCases

def plmnOfMessagesIsCheckedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["matches the PLMN-IDs with the trust anchor or with the remote PLMN-IDs of the N32-f context"] }]

/-- The SEPP looks for PLMN-IDs that are abnormal: it compares them with those of the trust anchor, or with the remote ones of the N32-f context. -/
abbrev plmnOfMessagesIsChecked : Rule (SecurityStep "receives an N32-f message with PLMN-IDs in its headers or JSON fields") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase plmnOfMessagesIsCheckedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "matches the PLMN-IDs with the trust anchor or with the remote PLMN-IDs of the N32-f context", done := true }
  broken := { roles := ["SEPP"], deed := "matches the PLMN-IDs with the trust anchor or with the remote PLMN-IDs of the N32-f context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnOfMessagesIsChecked.watch : Watch plmnOfMessagesIsChecked where read := onOccasion "receives an N32-f message with PLMN-IDs in its headers or JSON fields" plmnOfMessagesIsCheckedCases

def checkUsesTheRightAnchorCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it checks with a trust anchor", "TLS is used for N32-f"], deeds := ["takes the trust anchor selected when the correlated N32-c connection was set up"] },
   { who := ["SEPP"], so := ["it checks with a trust anchor", "PRINS is used for N32-f"], deeds := ["takes the trust anchor selected when the NDS/IP or the TLS VPN was set up"] }]

/-- The anchor for this is, with TLS, the one chosen for the N32-c connection that goes with it; with PRINS, the one chosen for the NDS/IP or the TLS VPN. -/
abbrev checkUsesTheRightAnchor : Rule (SecurityStep "receives an N32-f message with PLMN-IDs in its headers or JSON fields") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase checkUsesTheRightAnchorCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it checks with a trust anchor", true), ("TLS is used for N32-f", true)], deed := "takes the trust anchor selected when the correlated N32-c connection was set up", done := true }
  broken := { roles := ["SEPP"], facts := [("it checks with a trust anchor", true), ("TLS is used for N32-f", true)], deed := "takes the trust anchor selected when the correlated N32-c connection was set up", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checkUsesTheRightAnchor.watch : Watch checkUsesTheRightAnchor where read := onOccasion "receives an N32-f message with PLMN-IDs in its headers or JSON fields" checkUsesTheRightAnchorCases

def mismatchesCanBeLoggedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["supports a mode that logs mismatches of PLMN-IDs"] }]

/-- The SEPP has a mode in which it logs the mismatches. -/
abbrev mismatchesCanBeLogged : Rule (SecurityStep "says what it supports on the service based interfaces") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .should
  actors := ["SEPP"]
  applies x := x.inCase mismatchesCanBeLoggedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "supports a mode that logs mismatches of PLMN-IDs", done := true }
  broken := { roles := ["SEPP"], deed := "supports a mode that logs mismatches of PLMN-IDs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mismatchesCanBeLogged.watch : Watch mismatchesCanBeLogged where read := onOccasion "says what it supports on the service based interfaces" mismatchesCanBeLoggedCases

def prinsHasATransportProtectionCases : List SecurityCase :=
  [{ who := ["SEPP", "Roaming Intermediary"], deeds := ["applies NDS/IP or a TLS VPN with mutual authentication"] }]

/-- Under PRINS, NDS/IP or a TLS VPN with mutual authentication protects confidentiality and integrity between a SEPP and an intermediary. -/
abbrev prinsHasATransportProtection : Rule (SecurityStep "connects to the other end for the transport of PRINS") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP", "Roaming Intermediary"]
  applies x := x.inCase prinsHasATransportProtectionCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "applies NDS/IP or a TLS VPN with mutual authentication", done := true }
  broken := { roles := ["SEPP"], deed := "applies NDS/IP or a TLS VPN with mutual authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prinsHasATransportProtection.watch : Watch prinsHasATransportProtection where read := onOccasion "connects to the other end for the transport of PRINS" prinsHasATransportProtectionCases

def prinsTransportFollowsTheProfilesCases : List SecurityCase :=
  [{ who := ["SEPP", "Roaming Intermediary"], so := ["it uses NDS/IP"], deeds := ["follows 33.210 and 33.310 for NDS/IP"] },
   { who := ["SEPP", "Roaming Intermediary"], so := ["it uses a TLS VPN"], deeds := ["follows the profiles of 33.210 6.2 and 33.310 6.1.3a", "uses the identities in the end entity certificates for authentication and policy checks", "stays within the TLS profile of HTTP/2 in RFC 9113"] }]

/-- NDS/IP is that of 33.210 and 33.310. A TLS VPN follows 33.210 6.2 and 33.310 6.1.3a, within the limits of HTTP/2, and uses the identities of the end entity certificates for the authentication and the policy. -/
abbrev prinsTransportFollowsTheProfiles : Rule (SecurityStep "connects to the other end for the transport of PRINS") where
  sources := [⟨"33.501", "13.1.2"⟩]
  strength := .must
  actors := ["SEPP", "Roaming Intermediary"]
  applies x := x.inCase prinsTransportFollowsTheProfilesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it uses NDS/IP", true)], deed := "follows 33.210 and 33.310 for NDS/IP", done := true }
  broken := { roles := ["SEPP"], facts := [("it uses NDS/IP", true)], deed := "follows 33.210 and 33.310 for NDS/IP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prinsTransportFollowsTheProfiles.watch : Watch prinsTransportFollowsTheProfiles where read := onOccasion "connects to the other end for the transport of PRINS" prinsTransportFollowsTheProfilesCases

/-! ## Negotiation of the parameters of PRINS (33.501 13.2.2.1, 13.2.2.2) -/

def controlConnectionCarriesTheParametersCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses the established N32-c connection"] }]

/-- With PRINS as the mechanism, the parameters are negotiated on the TLS connection that is already there. -/
abbrev controlConnectionCarriesTheParameters : Rule (SecurityStep "negotiates the parameters of PRINS with another SEPP") where
  sources := [⟨"33.501", "13.2.2.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase controlConnectionCarriesTheParametersCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "uses the established N32-c connection", done := true }
  broken := { roles := ["SEPP"], deed := "uses the established N32-c connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlConnectionCarriesTheParameters.watch : Watch controlConnectionCarriesTheParameters where read := onOccasion "negotiates the parameters of PRINS with another SEPP" controlConnectionCarriesTheParametersCases

def parametersMayBeExchangedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["exchanges modification policies", "exchanges data-type encryption policies", "exchanges cipher suites", "exchanges N32-f context IDs"] }]

/-- What the SEPPs can exchange there is their modification policies, their encryption policies by type of data, the cipher suites, and the identifiers of the N32-f context. -/
abbrev parametersMayBeExchanged : Rule (SecurityStep "negotiates the parameters of PRINS with another SEPP") where
  sources := [⟨"33.501", "13.2.2.1"⟩, ⟨"33.501", "13.2.2.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase parametersMayBeExchangedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "exchanges modification policies", done := true }
  broken := { roles := ["SEPP"], deed := "exchanges modification policies", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersMayBeExchanged.watch : Watch parametersMayBeExchanged where read := onOccasion "negotiates the parameters of PRINS with another SEPP" parametersMayBeExchangedCases

def initiatorOffersItsSuitesCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it initiated the first N32-c connection"], deeds := ["sends a Security Parameter Exchange Request with the cipher suites that it supports", "orders the cipher suites by its own priority", "gives its N32-f context ID to the other SEPP"] }]

/-- The SEPP that opened the first N32-c connection sends a Security Parameter Exchange Request with its cipher suites, those that it prefers first, and its N32-f context ID. -/
abbrev initiatorOffersItsSuites : Rule (SecurityStep "negotiates the parameters of PRINS with another SEPP") where
  sources := [⟨"33.501", "13.2.2.1"⟩, ⟨"33.501", "13.2.2.2"⟩, ⟨"33.501", "13.2.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase initiatorOffersItsSuitesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", true)], deed := "sends a Security Parameter Exchange Request with the cipher suites that it supports", done := true }
  broken := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", true)], deed := "sends a Security Parameter Exchange Request with the cipher suites that it supports", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiatorOffersItsSuites.watch : Watch initiatorOffersItsSuites where read := onOccasion "negotiates the parameters of PRINS with another SEPP" initiatorOffersItsSuitesCases

def responderSelectsASuiteCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["it initiated the first N32-c connection"], deeds := ["compares the cipher suites received with its own", "selects by its local policy a cipher suite that both SEPPs support", "sends a Security Parameter Exchange Response with the cipher suite that it selected", "gives its N32-f context ID to the other SEPP"] }]

/-- The other SEPP compares them with its own, selects by its local policy one that both support, and sends it in a Security Parameter Exchange Response with its own N32-f context ID. -/
abbrev responderSelectsASuite : Rule (SecurityStep "negotiates the parameters of PRINS with another SEPP") where
  sources := [⟨"33.501", "13.2.2.1"⟩, ⟨"33.501", "13.2.2.2"⟩, ⟨"33.501", "13.2.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase responderSelectsASuiteCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", false)], deed := "compares the cipher suites received with its own", done := true }
  broken := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", false)], deed := "compares the cipher suites received with its own", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responderSelectsASuite.watch : Watch responderSelectsASuite where read := onOccasion "negotiates the parameters of PRINS with another SEPP" responderSelectsASuiteCases

def unsharedSuiteIsNotSelectedCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["it initiated the first N32-c connection"], deeds := ["selects a cipher suite that one of the SEPPs does not support"] }]

/-- It selects none that one of the two does not support. -/
abbrev unsharedSuiteIsNotSelected : Rule (SecurityStep "negotiates the parameters of PRINS with another SEPP") where
  sources := [⟨"33.501", "13.2.2.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase unsharedSuiteIsNotSelectedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", false)], deed := "selects a cipher suite that one of the SEPPs does not support", done := false }
  broken := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", false)], deed := "selects a cipher suite that one of the SEPPs does not support", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsharedSuiteIsNotSelected.watch : Watch unsharedSuiteIsNotSelected where read := onOccasion "negotiates the parameters of PRINS with another SEPP" unsharedSuiteIsNotSelectedCases

def policiesGoBothWaysCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it initiated the first N32-c connection"], no := ["a security profile is indicated in place of the policies"], deeds := ["sends a Security Parameter Exchange Request with its data-type encryption policies and its modification policies"] },
   { who := ["SEPP"], no := ["it initiated the first N32-c connection", "a security profile is indicated in place of the policies"], deeds := ["answers with its own set of protection policies"] }]

/-- In this exchange the initiator sends its encryption policies and its modification policies in a Security Parameter Exchange Request, and the other answers with its own. A security profile can stand for them. -/
abbrev policiesGoBothWays : Rule (SecurityStep "exchanges protection policies with another SEPP over N32-c") where
  sources := [⟨"33.501", "13.2.2.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase policiesGoBothWaysCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", true), ("a security profile is indicated in place of the policies", false)], deed := "sends a Security Parameter Exchange Request with its data-type encryption policies and its modification policies", done := true }
  broken := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", true), ("a security profile is indicated in place of the policies", false)], deed := "sends a Security Parameter Exchange Request with its data-type encryption policies and its modification policies", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesGoBothWays.watch : Watch policiesGoBothWays where read := onOccasion "exchanges protection policies with another SEPP over N32-c" policiesGoBothWaysCases

def profileMayReplaceThePoliciesCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["indicates a security profile in place of its policies"] }]

/-- In place of whole policies, the SEPPs can indicate a security profile. -/
abbrev profileMayReplaceThePolicies : Rule (SecurityStep "exchanges protection policies with another SEPP over N32-c") where
  sources := [⟨"33.501", "13.2.2.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase profileMayReplaceThePoliciesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "indicates a security profile in place of its policies", done := true }
  broken := { roles := ["SEPP"], deed := "indicates a security profile in place of its policies", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profileMayReplaceThePolicies.watch : Watch profileMayReplaceThePolicies where read := onOccasion "exchanges protection policies with another SEPP over N32-c" profileMayReplaceThePoliciesCases

def policiesOfThePeerAreStoredCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the peer SEPP sent its policies"], deeds := ["stores the protection policies of the peer SEPP"] }]

/-- Each SEPP stores the policies that the other sent. -/
abbrev policiesOfThePeerAreStored : Rule (SecurityStep "exchanges protection policies with another SEPP over N32-c") where
  sources := [⟨"33.501", "13.2.2.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase policiesOfThePeerAreStoredCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the peer SEPP sent its policies", true)], deed := "stores the protection policies of the peer SEPP", done := true }
  broken := { roles := ["SEPP"], facts := [("the peer SEPP sent its policies", true)], deed := "stores the protection policies of the peer SEPP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesOfThePeerAreStored.watch : Watch policiesOfThePeerAreStored where read := onOccasion "exchanges protection policies with another SEPP over N32-c" policiesOfThePeerAreStoredCases

def modificationPoliciesAreExchangedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["a Roaming Intermediary may modify its messages"], no := ["a security profile is indicated in place of the policies"], deeds := ["sends its modification policy to the partner SEPP"] }]

/-- For the whole way between the networks to be covered, each partner sends its modification policy to the other. -/
abbrev modificationPoliciesAreExchanged : Rule (SecurityStep "exchanges protection policies with another SEPP over N32-c") where
  sources := [⟨"33.501", "13.2.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase modificationPoliciesAreExchangedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("a Roaming Intermediary may modify its messages", true), ("a security profile is indicated in place of the policies", false)], deed := "sends its modification policy to the partner SEPP", done := true }
  broken := { roles := ["SEPP"], facts := [("a Roaming Intermediary may modify its messages", true), ("a security profile is indicated in place of the policies", false)], deed := "sends its modification policy to the partner SEPP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationPoliciesAreExchanged.watch : Watch modificationPoliciesAreExchanged where read := onOccasion "exchanges protection policies with another SEPP over N32-c" modificationPoliciesAreExchangedCases

def intermediaryListsAreExchangedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["sends its list of security information on Roaming Intermediaries", "gives in the list the public keys or certificates that verify their modifications"] }]

/-- Each SEPP sends its list of security information on intermediaries: the public keys or the certificates with which the other verifies their modifications. -/
abbrev intermediaryListsAreExchanged : Rule (SecurityStep "negotiates the parameters of PRINS with another SEPP") where
  sources := [⟨"33.501", "13.2.2.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase intermediaryListsAreExchangedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "sends its list of security information on Roaming Intermediaries", done := true }
  broken := { roles := ["SEPP"], deed := "sends its list of security information on Roaming Intermediaries", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediaryListsAreExchanged.watch : Watch intermediaryListsAreExchanged where read := onOccasion "negotiates the parameters of PRINS with another SEPP" intermediaryListsAreExchangedCases

def signallingFollowsTheNegotiationCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["exchanges the signalling between NFs over N32-f", "tears down the N32-c connection"] }]

/-- Then the signalling between the functions starts on N32-f, and the N32-c connection is closed. -/
abbrev signallingFollowsTheNegotiation : Rule (SecurityStep "has finished the negotiation of PRINS over N32-c") where
  sources := [⟨"33.501", "13.2.2.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase signallingFollowsTheNegotiationCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "exchanges the signalling between NFs over N32-f", done := true }
  broken := { roles := ["SEPP"], deed := "exchanges the signalling between NFs over N32-f", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signallingFollowsTheNegotiation.watch : Watch signallingFollowsTheNegotiation where read := onOccasion "has finished the negotiation of PRINS over N32-c" signallingFollowsTheNegotiationCases

def controlConnectionMayComeBackCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["initiates a new N32-c TLS session for further N32-c communication"] }]

/-- New N32-c connections can be opened for what has to be said later. -/
abbrev controlConnectionMayComeBack : Rule (SecurityStep "has finished the negotiation of PRINS over N32-c") where
  sources := [⟨"33.501", "13.2.2.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase controlConnectionMayComeBackCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "initiates a new N32-c TLS session for further N32-c communication", done := true }
  broken := { roles := ["SEPP"], deed := "initiates a new N32-c TLS session for further N32-c communication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlConnectionMayComeBack.watch : Watch controlConnectionMayComeBack where read := onOccasion "has finished the negotiation of PRINS over N32-c" controlConnectionMayComeBackCases

def responderOpensASecondConnectionCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["it initiated the first N32-c connection"], deeds := ["sets up a second N32-c connection", "makes it a mutually authenticated TLS connection"] }]

/-- The SEPP that answered on the first N32-c connection opens a second one for its own requests, a TLS connection where both are authenticated. -/
abbrev responderOpensASecondConnection : Rule (SecurityStep "needs to initiate traffic towards a peer SEPP, such as an error report") where
  sources := [⟨"33.501", "13.2.2.1"⟩, ⟨"33.501", "13.2.2.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase responderOpensASecondConnectionCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", false)], deed := "sets up a second N32-c connection", done := true }
  broken := { roles := ["SEPP"], facts := [("it initiated the first N32-c connection", false)], deed := "sets up a second N32-c connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responderOpensASecondConnection.watch : Watch responderOpensASecondConnection where read := onOccasion "needs to initiate traffic towards a peer SEPP, such as an error report" responderOpensASecondConnectionCases

/-! ## Errors between SEPPs (33.501 13.2.2.3) -/

def errorIsToldToThePeerCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["maps the error to a cause code", "creates a signalling message that informs the peer SEPP", "includes the cause code in this message"] }]

/-- The SEPP finds the cause code of the error, and makes a message for the other SEPP that has it. -/
abbrev errorIsToldToThePeer : Rule (SecurityStep "detects an error on an N32 connection with a peer SEPP") where
  sources := [⟨"33.501", "13.2.2.1"⟩, ⟨"33.501", "13.2.2.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase errorIsToldToThePeerCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "maps the error to a cause code", done := true }
  broken := { roles := ["SEPP"], deed := "maps the error to a cause code", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorIsToldToThePeer.watch : Watch errorIsToldToThePeer where read := onOccasion "detects an error on an N32 connection with a peer SEPP" errorIsToldToThePeerCases

def errorGoesOverTheControlConnectionCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["the error is relevant for the Roaming Intermediaries"], deeds := ["sends the message over N32-c"] },
   { who := ["SEPP"], so := ["the old N32-c connection has been terminated"], no := ["the error is relevant for the Roaming Intermediaries"], deeds := ["uses a new N32-c connection"] }]

/-- The message goes over N32-c, by a new connection if the old one is gone. -/
abbrev errorGoesOverTheControlConnection : Rule (SecurityStep "detects an error on an N32 connection with a peer SEPP") where
  sources := [⟨"33.501", "13.2.2.1"⟩, ⟨"33.501", "13.2.2.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase errorGoesOverTheControlConnectionCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the error is relevant for the Roaming Intermediaries", false)], deed := "sends the message over N32-c", done := true }
  broken := { roles := ["SEPP"], facts := [("the error is relevant for the Roaming Intermediaries", false)], deed := "sends the message over N32-c", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorGoesOverTheControlConnection.watch : Watch errorGoesOverTheControlConnection where read := onOccasion "detects an error on an N32 connection with a peer SEPP" errorGoesOverTheControlConnectionCases

def errorForIntermediariesGoesWithTheMessagesCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the error is relevant for the Roaming Intermediaries"], deeds := ["sends the message over N32-f"] },
   { who := ["SEPP"], so := ["the error is relevant for the Roaming Intermediaries", "the delivery over N32-f failed"], deeds := ["sends the message over N32-c"] }]

/-- An error that matters to the intermediaries goes over N32-f, and over N32-c if it could not be delivered there. -/
abbrev errorForIntermediariesGoesWithTheMessages : Rule (SecurityStep "detects an error on an N32 connection with a peer SEPP") where
  sources := [⟨"33.501", "13.2.2.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase errorForIntermediariesGoesWithTheMessagesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the error is relevant for the Roaming Intermediaries", true)], deed := "sends the message over N32-f", done := true }
  broken := { roles := ["SEPP"], facts := [("the error is relevant for the Roaming Intermediaries", true)], deed := "sends the message over N32-f", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorForIntermediariesGoesWithTheMessages.watch : Watch errorForIntermediariesGoesWithTheMessages where read := onOccasion "detects an error on an N32 connection with a peer SEPP" errorForIntermediariesGoesWithTheMessagesCases

def errorNamesTheMessagesCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the error occurred in the processing of N32-f messages"], deeds := ["includes the N32-f message IDs from the metadata of the messages concerned"] }]

/-- For an error in the processing of N32-f messages, it names them by the message IDs of their metadata. -/
abbrev errorNamesTheMessages : Rule (SecurityStep "detects an error on an N32 connection with a peer SEPP") where
  sources := [⟨"33.501", "13.2.2.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase errorNamesTheMessagesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the error occurred in the processing of N32-f messages", true)], deed := "includes the N32-f message IDs from the metadata of the messages concerned", done := true }
  broken := { roles := ["SEPP"], facts := [("the error occurred in the processing of N32-f messages", true)], deed := "includes the N32-f message IDs from the metadata of the messages concerned", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorNamesTheMessages.watch : Watch errorNamesTheMessages where read := onOccasion "detects an error on an N32 connection with a peer SEPP" errorNamesTheMessagesCases

/-! ## The N32-f context (33.501 13.2.2.4) -/

def contextHasItsPartsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["gives the context its N32-f context ID", "gives the context its N32-f peer information", "gives the context its N32-f security context", "gives the context its N32-f context information"] }]

/-- The context has an identifier, information on the peer, a security context and information on the context. -/
abbrev contextHasItsParts : Rule (SecurityStep "creates an N32-f context") where
  sources := [⟨"33.501", "13.2.2.4.0"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase contextHasItsPartsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "gives the context its N32-f context ID", done := true }
  broken := { roles := ["SEPP"], deed := "gives the context its N32-f context ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHasItsParts.watch : Watch contextHasItsParts where read := onOccasion "creates an N32-f context" contextHasItsPartsCases

def contextIdIsRandomCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["creates the N32-f context ID during the N32-c negotiation", "selects the N32-f context ID as a random value"] }]

/-- The identifier is made during the negotiation over N32-c, and is a random value. -/
abbrev contextIdIsRandom : Rule (SecurityStep "creates an N32-f context") where
  sources := [⟨"33.501", "13.2.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase contextIdIsRandomCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "creates the N32-f context ID during the N32-c negotiation", done := true }
  broken := { roles := ["SEPP"], deed := "creates the N32-f context ID during the N32-c negotiation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextIdIsRandom.watch : Watch contextIdIsRandom where read := onOccasion "creates an N32-f context" contextIdIsRandomCases

def contextKnowsThePeerCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has the remote PLMN ID in the peer information", "has the remote SEPP ID in the peer information", "has the remote SEPP address in the peer information"] }]

/-- The information on the peer is its PLMN ID, its SEPP ID and its address. -/
abbrev contextKnowsThePeer : Rule (SecurityStep "creates an N32-f context") where
  sources := [⟨"33.501", "13.2.2.4.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase contextKnowsThePeerCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has the remote PLMN ID in the peer information", done := true }
  broken := { roles := ["SEPP"], deed := "has the remote PLMN ID in the peer information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextKnowsThePeer.watch : Watch contextKnowsThePeer where read := onOccasion "creates an N32-f context" contextKnowsThePeerCases

def contextHasItsSecurityCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has the session keys in the security context", "has the negotiated cipher suites in the security context", "has the data-type encryption policy IDs in the security context", "has the counters in the security context", "has the IVs in the security context", "has in the security context a list of the Roaming Intermediaries, each with its identifier and its raw public keys or certificates"] },
   { who := ["SEPP"], so := ["Roaming Intermediaries are used"], deeds := ["has in the security context a list of modification policies, each with its ID and the identifier of the provider"] }]

/-- The security context has the session keys, the cipher suites negotiated, the identifiers of the encryption policies, the counters, the IVs, and for each intermediary connected to the SEPPs its identifier with its public keys or certificates. Where intermediaries are used, it also has the list of modification policies, each with its identifier and that of the provider. -/
abbrev contextHasItsSecurity : Rule (SecurityStep "creates an N32-f context") where
  sources := [⟨"33.501", "13.2.2.4.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase contextHasItsSecurityCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has the session keys in the security context", done := true }
  broken := { roles := ["SEPP"], deed := "has the session keys in the security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHasItsSecurity.watch : Watch contextHasItsSecurity where read := onOccasion "creates an N32-f context" contextHasItsSecurityCases

def contextHasItsInformationCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["has the validity in the context information", "has the usage PRINS in the context information"] }]

/-- The information on the context is its validity, and its use, which is PRINS. -/
abbrev contextHasItsInformation : Rule (SecurityStep "creates an N32-f context") where
  sources := [⟨"33.501", "13.2.2.4.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase contextHasItsInformationCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "has the validity in the context information", done := true }
  broken := { roles := ["SEPP"], deed := "has the validity in the context information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextHasItsInformation.watch : Watch contextHasItsInformation where read := onOccasion "creates an N32-f context" contextHasItsInformationCases

def contextIdIdentifiesThePeerCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["uses the N32-f context ID that the peer SEPP sent"] }]

/-- Each SEPP identifies the connection by the N32-f context ID that the other sent. -/
abbrev contextIdIdentifiesThePeer : Rule (SecurityStep "identifies an N32-f connection with a peer SEPP") where
  sources := [⟨"33.501", "13.2.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase contextIdIdentifiesThePeerCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "uses the N32-f context ID that the peer SEPP sent", done := true }
  broken := { roles := ["SEPP"], deed := "uses the N32-f context ID that the peer SEPP sent", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextIdIdentifiesThePeer.watch : Watch contextIdIdentifiesThePeer where read := onOccasion "identifies an N32-f connection with a peer SEPP" contextIdIdentifiesThePeerCases

end FiveG.Security
