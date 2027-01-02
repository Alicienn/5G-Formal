import FiveG.Security.Events

/-! Access to the 5GC over a non-3GPP network that is not trusted, through an N3IWF (33.501 7.1, 7.2.1), and what 7B.2 and 7A.2.1.1 ask in the same words of the AMF, for a 5G-RG behind a W-AGF and for the choice of a TNGF.
Notes ask for nothing. Which access networks are trusted is the matter of `AccessTrust.lean`. -/
namespace FiveG.Security

/-! ## Who does what in the key exchange (33.501 7.1, 7.2.1) -/

def untrustedAccessUsesIkev2Cases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], deeds := ["sets up IPsec ESP security associations with IKEv2 of RFC 7296"] }]

/-- The security of this access comes from IKEv2, which sets up one IPsec ESP security association or more. -/
abbrev untrustedAccessUsesIkev2 : Rule (SecurityStep "sets up the security of untrusted non-3GPP access") where
  sources := [⟨"33.501", "7.1"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase untrustedAccessUsesIkev2Cases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sets up IPsec ESP security associations with IKEv2 of RFC 7296", done := true }
  broken := { roles := ["UE"], deed := "sets up IPsec ESP security associations with IKEv2 of RFC 7296", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def untrustedAccessUsesIkev2.watch : Watch untrustedAccessUsesIkev2 where read := onOccasion "sets up the security of untrusted non-3GPP access" untrustedAccessUsesIkev2Cases

def ueIsTheIkeInitiatorCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["acts as the IKE initiator"] },
   { who := ["N3IWF"], deeds := ["acts as the IKE responder"] }]

/-- The UE is the initiator of IKE, and the N3IWF the responder. -/
abbrev ueIsTheIkeInitiator : Rule (SecurityStep "sets up the security of untrusted non-3GPP access") where
  sources := [⟨"33.501", "7.1"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase ueIsTheIkeInitiatorCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "acts as the IKE initiator", done := true }
  broken := { roles := ["UE"], deed := "acts as the IKE initiator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIsTheIkeInitiator.watch : Watch ueIsTheIkeInitiator where read := onOccasion "sets up the security of untrusted non-3GPP access" ueIsTheIkeInitiatorCases

def ikeRolesAreNotExchangedCases : List SecurityCase :=
  [{ who := ["N3IWF"], deeds := ["takes the role of IKE initiator"] },
   { who := ["UE"], deeds := ["takes the role of IKE responder"] }]

/-- These roles are not exchanged: the N3IWF does not initiate, and the UE does not wait as responder. -/
abbrev ikeRolesAreNotExchanged : Rule (SecurityStep "sets up the security of untrusted non-3GPP access") where
  sources := [⟨"33.501", "7.1"⟩]
  strength := .must
  actors := ["N3IWF", "UE"]
  applies x := x.inCase ikeRolesAreNotExchangedCases
  demands x := x.done = false
  respected := { roles := ["N3IWF"], deed := "takes the role of IKE initiator", done := false }
  broken := { roles := ["N3IWF"], deed := "takes the role of IKE initiator", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ikeRolesAreNotExchanged.watch : Watch ikeRolesAreNotExchanged where read := onOccasion "sets up the security of untrusted non-3GPP access" ikeRolesAreNotExchangedCases

def eapFiveGCarriesNasCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], deeds := ["encapsulates the NAS messages in EAP-5G", "uses the Expanded EAP type with the 3GPP Vendor-Id"] }]

/-- Between the UE and the N3IWF, NAS messages go inside EAP-5G, an expanded EAP type under the vendor identifier of 3GPP. -/
abbrev eapFiveGCarriesNas : Rule (SecurityStep "exchanges NAS messages before the IPsec SA of untrusted access is there") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase eapFiveGCarriesNasCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "encapsulates the NAS messages in EAP-5G", done := true }
  broken := { roles := ["UE"], deed := "encapsulates the NAS messages in EAP-5G", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapFiveGCarriesNas.watch : Watch eapFiveGCarriesNas where read := onOccasion "exchanges NAS messages before the IPsec SA of untrusted access is there" eapFiveGCarriesNasCases

/-! ## Steps 1 to 6: from the choice of an N3IWF to the Registration Request (33.501 7.2.1) -/

def ueSelectsAnN3iwfCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["selects an N3IWF in a 5G PLMN as in 23.501", "initiates an IKE initial exchange of RFC 7296 with the selected N3IWF"] }]

/-- The UE chooses an N3IWF in a 5G PLMN as 23.501 says, and opens the initial exchange of IKE with this one. -/
abbrev ueSelectsAnN3iwf : Rule (SecurityStep "decides to attach to the 5GC over untrusted non-3GPP access") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSelectsAnN3iwfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "selects an N3IWF in a 5G PLMN as in 23.501", done := true }
  broken := { roles := ["UE"], deed := "selects an N3IWF in a 5G PLMN as in 23.501", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSelectsAnN3iwf.watch : Watch ueSelectsAnN3iwf where read := onOccasion "decides to attach to the 5GC over untrusted non-3GPP access" ueSelectsAnN3iwfCases

def laterIkeMessagesAreProtectedCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], deeds := ["encrypts the message with the IKE SA", "protects the integrity of the message with the IKE SA"] }]

/-- Once the initial exchange is over, each IKE message is encrypted and has its integrity protected by the IKE SA that it gave. -/
abbrev laterIkeMessagesAreProtected : Rule (SecurityStep "sends an IKE message after the initial exchange with the other side") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase laterIkeMessagesAreProtectedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "encrypts the message with the IKE SA", done := true }
  broken := { roles := ["UE"], deed := "encrypts the message with the IKE SA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterIkeMessagesAreProtected.watch : Watch laterIkeMessagesAreProtected where read := onOccasion "sends an IKE message after the initial exchange with the other side" laterIkeMessagesAreProtectedCases

def ueStartsIkeAuthCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends an IKE_AUTH request", "sets the ID type of IDi to ID_KEY-ID", "sets the value of IDi to a random number"] }]

/-- The UE then opens IKE_AUTH. Its identity there is of the type ID_KEY-ID, and its value is a random number. -/
abbrev ueStartsIkeAuth : Rule (SecurityStep "has an IKE SA with the N3IWF and is not yet authenticated") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStartsIkeAuthCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends an IKE_AUTH request", done := true }
  broken := { roles := ["UE"], deed := "sends an IKE_AUTH request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStartsIkeAuth.watch : Watch ueStartsIkeAuth where read := onOccasion "has an IKE SA with the N3IWF and is not yet authenticated" ueStartsIkeAuthCases

def firstIkeAuthHidesTheUeCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["includes the AUTH payload in the IKE_AUTH request", "uses its GUTI, SUCI or SUPI as identity in the IKE_AUTH request"] }]

/-- This request has no AUTH payload, which is how it asks for EAP, and it does not name the UE: neither GUTI nor SUCI nor SUPI serves as identity. -/
abbrev firstIkeAuthHidesTheUe : Rule (SecurityStep "has an IKE SA with the N3IWF and is not yet authenticated") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase firstIkeAuthHidesTheUeCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "includes the AUTH payload in the IKE_AUTH request", done := false }
  broken := { roles := ["UE"], deed := "includes the AUTH payload in the IKE_AUTH request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstIkeAuthHidesTheUe.watch : Watch firstIkeAuthHidesTheUe where read := onOccasion "has an IKE SA with the N3IWF and is not yet authenticated" firstIkeAuthHidesTheUeCases

def certificateIsAskedForCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is provisioned with the N3IWF root certificate"], deeds := ["includes the CERTREQ payload in the IKE_AUTH request"] }]

/-- A UE that holds the root certificate for N3IWFs asks for the certificate of the N3IWF by a CERTREQ payload. -/
abbrev certificateIsAskedFor : Rule (SecurityStep "has an IKE SA with the N3IWF and is not yet authenticated") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase certificateIsAskedForCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is provisioned with the N3IWF root certificate", true)], deed := "includes the CERTREQ payload in the IKE_AUTH request", done := true }
  broken := { roles := ["UE"], facts := [("it is provisioned with the N3IWF root certificate", true)], deed := "includes the CERTREQ payload in the IKE_AUTH request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def certificateIsAskedFor.watch : Watch certificateIsAskedFor where read := onOccasion "has an IKE SA with the N3IWF and is not yet authenticated" certificateIsAskedForCases

def n3iwfOpensEapFiveGCases : List SecurityCase :=
  [{ who := ["N3IWF"], deeds := ["answers with an IKE_AUTH response", "includes the N3IWF identity", "includes an AUTH payload over its IKE_SA_INIT message", "includes an EAP-Request/5G-Start packet"] }]

/-- The N3IWF answers with its identity, with an AUTH payload that covers its message of the initial exchange, and with the EAP-Request/5G-Start that opens the EAP-5G session. -/
abbrev n3iwfOpensEapFiveG : Rule (SecurityStep "receives the first IKE_AUTH request of a UE, without AUTH payload") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase n3iwfOpensEapFiveGCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "answers with an IKE_AUTH response", done := true }
  broken := { roles := ["N3IWF"], deed := "answers with an IKE_AUTH response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfOpensEapFiveG.watch : Watch n3iwfOpensEapFiveG where read := onOccasion "receives the first IKE_AUTH request of a UE, without AUTH payload" n3iwfOpensEapFiveGCases

def n3iwfGivesItsCertificateCases : List SecurityCase :=
  [{ who := ["N3IWF"], so := ["the request has a CERTREQ payload"], deeds := ["includes the CERT payload with its certificate"] }]

/-- If the UE asked for it by CERTREQ, the answer has the CERT payload with the certificate of the N3IWF. -/
abbrev n3iwfGivesItsCertificate : Rule (SecurityStep "receives the first IKE_AUTH request of a UE, without AUTH payload") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase n3iwfGivesItsCertificateCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], facts := [("the request has a CERTREQ payload", true)], deed := "includes the CERT payload with its certificate", done := true }
  broken := { roles := ["N3IWF"], facts := [("the request has a CERTREQ payload", true)], deed := "includes the CERT payload with its certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfGivesItsCertificate.watch : Watch n3iwfGivesItsCertificate where read := onOccasion "receives the first IKE_AUTH request of a UE, without AUTH payload" n3iwfGivesItsCertificateCases

def ueChecksTheN3iwfCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["validates the N3IWF certificate", "confirms that the N3IWF identity is that of the selected N3IWF"] }]

/-- The UE validates the certificate of the N3IWF and makes sure that the N3IWF is the one that it selected. -/
abbrev ueChecksTheN3iwf : Rule (SecurityStep "receives the IKE_AUTH response with the EAP-Request/5G-Start") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueChecksTheN3iwfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "validates the N3IWF certificate", done := true }
  broken := { roles := ["UE"], deed := "validates the N3IWF certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueChecksTheN3iwf.watch : Watch ueChecksTheN3iwf where read := onOccasion "receives the IKE_AUTH response with the EAP-Request/5G-Start" ueChecksTheN3iwfCases

def wrongN3iwfEndsTheConnectionCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it requested the certificate of the N3IWF"], no := ["the response has the certificate"], deeds := ["fails the connection"] },
   { who := ["UE"], no := ["the N3IWF identity is confirmed"], deeds := ["fails the connection"] }]

/-- The connection fails if the certificate that the UE asked for is not there, or if the identity is not confirmed. -/
abbrev wrongN3iwfEndsTheConnection : Rule (SecurityStep "receives the IKE_AUTH response with the EAP-Request/5G-Start") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase wrongN3iwfEndsTheConnectionCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it requested the certificate of the N3IWF", true), ("the response has the certificate", false)], deed := "fails the connection", done := true }
  broken := { roles := ["UE"], facts := [("it requested the certificate of the N3IWF", true), ("the response has the certificate", false)], deed := "fails the connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongN3iwfEndsTheConnection.watch : Watch wrongN3iwfEndsTheConnection where read := onOccasion "receives the IKE_AUTH response with the EAP-Request/5G-Start" wrongN3iwfEndsTheConnectionCases

def ueRegistersInsideEapCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends it in an EAP-Response/5G-NAS packet of an IKE_AUTH request", "includes the UE security capabilities in the Registration Request"] }]

/-- The Registration Request goes in an EAP-Response/5G-NAS packet of an IKE_AUTH request, and tells the security capabilities of the UE. -/
abbrev ueRegistersInsideEap : Rule (SecurityStep "sends its Registration Request to the N3IWF") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueRegistersInsideEapCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends it in an EAP-Response/5G-NAS packet of an IKE_AUTH request", done := true }
  broken := { roles := ["UE"], deed := "sends it in an EAP-Response/5G-NAS packet of an IKE_AUTH request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRegistersInsideEap.watch : Watch ueRegistersInsideEap where read := onOccasion "sends its Registration Request to the N3IWF" ueRegistersInsideEapCases

def ueGivesItsSuciOverUntrustedAccessCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it is registered with the 5GC over 3GPP access"], deeds := ["includes the SUCI"] },
   { who := ["UE"], no := ["a security context is available"], deeds := ["includes the SUCI"] }]

/-- The UE names itself by its SUCI unless it is registered over 3GPP access and has a security context to use. -/
abbrev ueGivesItsSuciOverUntrustedAccess : Rule (SecurityStep "sends its Registration Request to the N3IWF") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueGivesItsSuciOverUntrustedAccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is registered with the 5GC over 3GPP access", false)], deed := "includes the SUCI", done := true }
  broken := { roles := ["UE"], facts := [("it is registered with the 5GC over 3GPP access", false)], deed := "includes the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueGivesItsSuciOverUntrustedAccess.watch : Watch ueGivesItsSuciOverUntrustedAccess where read := onOccasion "sends its Registration Request to the N3IWF" ueGivesItsSuciOverUntrustedAccessCases

def registeredUeGivesItsGutiCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is registered with the 5GC over 3GPP access", "a security context is available"], deeds := ["protects the integrity of the Registration Request", "includes the 5G-GUTI"] }]

/-- If it is registered there and has such a context, it protects the integrity of the request and gives its 5G-GUTI. -/
abbrev registeredUeGivesItsGuti : Rule (SecurityStep "sends its Registration Request to the N3IWF") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registeredUeGivesItsGutiCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is registered with the 5GC over 3GPP access", true), ("a security context is available", true)], deed := "protects the integrity of the Registration Request", done := true }
  broken := { roles := ["UE"], facts := [("it is registered with the 5GC over 3GPP access", true), ("a security context is available", true)], deed := "protects the integrity of the Registration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredUeGivesItsGuti.watch : Watch registeredUeGivesItsGuti where read := onOccasion "sends its Registration Request to the N3IWF" registeredUeGivesItsGutiCases

def gutiReplacesTheSuciCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is registered with the 5GC over 3GPP access", "a security context is available"], deeds := ["includes the SUCI"] }]

/-- In this case the SUCI is not given: the 5G-GUTI takes its place. -/
abbrev gutiReplacesTheSuci : Rule (SecurityStep "sends its Registration Request to the N3IWF") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase gutiReplacesTheSuciCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it is registered with the 5GC over 3GPP access", true), ("a security context is available", true)], deed := "includes the SUCI", done := false }
  broken := { roles := ["UE"], facts := [("it is registered with the 5GC over 3GPP access", true), ("a security context is available", true)], deed := "includes the SUCI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gutiReplacesTheSuci.watch : Watch gutiReplacesTheSuci where read := onOccasion "sends its Registration Request to the N3IWF" gutiReplacesTheSuciCases

def firstUplinkCountIsZeroCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is registered to the same AMF over 3GPP access", "it is its first connection to the 5GC over this access"], deeds := ["uses 0 as the uplink NAS COUNT"] }]

/-- For a UE registered to the same AMF over 3GPP access, and for a 5G-RG registered to it over NG-RAN, the first connection over the other access starts from an uplink NAS COUNT of 0. -/
abbrev firstUplinkCountIsZero : Rule (SecurityStep "protects the integrity of a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase firstUplinkCountIsZeroCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is registered to the same AMF over 3GPP access", true), ("it is its first connection to the 5GC over this access", true)], deed := "uses 0 as the uplink NAS COUNT", done := true }
  broken := { roles := ["UE"], facts := [("it is registered to the same AMF over 3GPP access", true), ("it is its first connection to the 5GC over this access", true)], deed := "uses 0 as the uplink NAS COUNT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstUplinkCountIsZero.watch : Watch firstUplinkCountIsZero where read := onOccasion "protects the integrity of a Registration Request over non-3GPP or wireline access" firstUplinkCountIsZeroCases

def existingUplinkCountMayBeUsedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it is registered to the same AMF over 3GPP access"], deeds := ["uses the existing uplink NAS COUNT of non-3GPP access"] },
   { who := ["UE"], no := ["it is its first connection to the 5GC over this access"], deeds := ["uses the existing uplink NAS COUNT of non-3GPP access"] }]

/-- In all other cases the uplink NAS COUNT that exists for non-3GPP access can serve. -/
abbrev existingUplinkCountMayBeUsed : Rule (SecurityStep "protects the integrity of a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase existingUplinkCountMayBeUsedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is registered to the same AMF over 3GPP access", false)], deed := "uses the existing uplink NAS COUNT of non-3GPP access", done := true }
  broken := { roles := ["UE"], facts := [("it is registered to the same AMF over 3GPP access", false)], deed := "uses the existing uplink NAS COUNT of non-3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingUplinkCountMayBeUsed.watch : Watch existingUplinkCountMayBeUsed where read := onOccasion "protects the integrity of a Registration Request over non-3GPP or wireline access" existingUplinkCountMayBeUsedCases

def n3iwfAsksNoIdentityCases : List SecurityCase :=
  [{ who := ["N3IWF"], deeds := ["sends an EAP-Identity request"] }]

/-- The N3IWF sends no EAP-Identity request. -/
abbrev n3iwfAsksNoIdentity : Rule (SecurityStep "runs the EAP-5G session with a UE") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase n3iwfAsksNoIdentityCases
  demands x := x.done = false
  respected := { roles := ["N3IWF"], deed := "sends an EAP-Identity request", done := false }
  broken := { roles := ["N3IWF"], deed := "sends an EAP-Identity request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfAsksNoIdentity.watch : Watch n3iwfAsksNoIdentity where read := onOccasion "runs the EAP-5G session with a UE" n3iwfAsksNoIdentityCases

def ueMayIgnoreAnIdentityRequestCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["ignores the request", "answers with the SUCI that it sent in the Registration Request"] }]

/-- If one comes all the same, the UE may ignore it, or answer with the SUCI of its Registration Request. -/
abbrev ueMayIgnoreAnIdentityRequest : Rule (SecurityStep "receives an EAP-Identity request from the N3IWF") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayIgnoreAnIdentityRequestCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "ignores the request", done := true }
  broken := { roles := ["UE"], deed := "ignores the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayIgnoreAnIdentityRequest.watch : Watch ueMayIgnoreAnIdentityRequest where read := onOccasion "receives an EAP-Identity request from the N3IWF" ueMayIgnoreAnIdentityRequestCases

def noOtherIdentityIsAnsweredCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["answers with another identity than the SUCI of its Registration Request"] }]

/-- No other identity is given in such an answer. -/
abbrev noOtherIdentityIsAnswered : Rule (SecurityStep "receives an EAP-Identity request from the N3IWF") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noOtherIdentityIsAnsweredCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "answers with another identity than the SUCI of its Registration Request", done := false }
  broken := { roles := ["UE"], deed := "answers with another identity than the SUCI of its Registration Request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherIdentityIsAnswered.watch : Watch noOtherIdentityIsAnswered where read := onOccasion "receives an EAP-Identity request from the N3IWF" noOtherIdentityIsAnsweredCases

def n3iwfForwardsTheRegistrationCases : List SecurityCase :=
  [{ who := ["N3IWF"], deeds := ["selects an AMF as in 23.501 6.5.3", "forwards the Registration Request to the AMF"] }]

/-- The N3IWF selects an AMF as 23.501 says and passes the request on to it. -/
abbrev n3iwfForwardsTheRegistration : Rule (SecurityStep "receives the Registration Request of a UE") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase n3iwfForwardsTheRegistrationCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "selects an AMF as in 23.501 6.5.3", done := true }
  broken := { roles := ["N3IWF"], deed := "selects an AMF as in 23.501 6.5.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfForwardsTheRegistration.watch : Watch n3iwfForwardsTheRegistration where read := onOccasion "receives the Registration Request of a UE" n3iwfForwardsTheRegistrationCases

/-! ## Step 7: what the AMF checks (33.501 7.2.1, and step 5 of 7B.2) -/

def contextMayVerifyTheRequestCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it gives a 5G-GUTI", "it is integrity protected"], deeds := ["verifies its integrity with the security context"] }]

/-- A request with a 5G-GUTI whose integrity is protected may be verified by the AMF with the security context that it has. -/
abbrev contextMayVerifyTheRequest : Rule (SecurityStep "receives a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase contextMayVerifyTheRequestCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it gives a 5G-GUTI", true), ("it is integrity protected", true)], deed := "verifies its integrity with the security context", done := true }
  broken := { roles := ["AMF"], facts := [("it gives a 5G-GUTI", true), ("it is integrity protected", true)], deed := "verifies its integrity with the security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextMayVerifyTheRequest.watch : Watch contextMayVerifyTheRequest where read := onOccasion "receives a Registration Request over non-3GPP or wireline access" contextMayVerifyTheRequestCases

def firstVerificationCountIsZeroCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE is registered to this AMF over 3GPP access", "it is the first NAS signalling of the UE over this access"], deeds := ["uses 0 as the uplink NAS COUNT"] }]

/-- If the UE is registered to this AMF over 3GPP access, or the 5G-RG over NG-RAN, the first NAS signalling over the other access is verified with an uplink NAS COUNT of 0. -/
abbrev firstVerificationCountIsZero : Rule (SecurityStep "verifies the integrity of a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase firstVerificationCountIsZeroCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is registered to this AMF over 3GPP access", true), ("it is the first NAS signalling of the UE over this access", true)], deed := "uses 0 as the uplink NAS COUNT", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is registered to this AMF over 3GPP access", true), ("it is the first NAS signalling of the UE over this access", true)], deed := "uses 0 as the uplink NAS COUNT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstVerificationCountIsZero.watch : Watch firstVerificationCountIsZero where read := onOccasion "verifies the integrity of a Registration Request over non-3GPP or wireline access" firstVerificationCountIsZeroCases

def existingVerificationCountMayBeUsedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the UE is registered to this AMF over 3GPP access"], deeds := ["uses the existing uplink NAS COUNT of non-3GPP access"] },
   { who := ["AMF"], no := ["it is the first NAS signalling of the UE over this access"], deeds := ["uses the existing uplink NAS COUNT of non-3GPP access"] }]

/-- In all other cases the AMF can use the uplink NAS COUNT that exists for non-3GPP access. -/
abbrev existingVerificationCountMayBeUsed : Rule (SecurityStep "verifies the integrity of a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase existingVerificationCountMayBeUsedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is registered to this AMF over 3GPP access", false)], deed := "uses the existing uplink NAS COUNT of non-3GPP access", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is registered to this AMF over 3GPP access", false)], deed := "uses the existing uplink NAS COUNT of non-3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingVerificationCountMayBeUsed.watch : Watch existingVerificationCountMayBeUsed where read := onOccasion "verifies the integrity of a Registration Request over non-3GPP or wireline access" existingVerificationCountMayBeUsedCases

def verifiedUeIsAuthenticatedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["its integrity is verified with success"], deeds := ["takes the UE as authenticated"] }]

/-- A success of this verification means that the UE is authenticated by the AMF. -/
abbrev verifiedUeIsAuthenticated : Rule (SecurityStep "receives a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase verifiedUeIsAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("its integrity is verified with success", true)], deed := "takes the UE as authenticated", done := true }
  broken := { roles := ["AMF"], facts := [("its integrity is verified with success", true)], deed := "takes the UE as authenticated", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiedUeIsAuthenticated.watch : Watch verifiedUeIsAuthenticated where read := onOccasion "receives a Registration Request over non-3GPP or wireline access" verifiedUeIsAuthenticatedCases

def existingContextIsReusedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE comes over untrusted non-3GPP access", "the existing NAS security context of the UE can be used again"], deeds := ["authenticates the UE by the existing NAS security context"] }]

/-- Whenever the NAS security context that the AMF has of the UE can be used again, the UE is authenticated by it. -/
abbrev existingContextIsReused : Rule (SecurityStep "receives a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase existingContextIsReusedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE comes over untrusted non-3GPP access", true), ("the existing NAS security context of the UE can be used again", true)], deed := "authenticates the UE by the existing NAS security context", done := true }
  broken := { roles := ["AMF"], facts := [("the UE comes over untrusted non-3GPP access", true), ("the existing NAS security context of the UE can be used again", true)], deed := "authenticates the UE by the existing NAS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingContextIsReused.watch : Watch existingContextIsReused where read := onOccasion "receives a Registration Request over non-3GPP or wireline access" existingContextIsReusedCases

def authenticationMayBeSkippedThenCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["its integrity is verified with success"], deeds := ["skips the primary authentication"] }]

/-- The primary authentication may be left out after such a success, whether or not a newer security context came into use over 3GPP access since. -/
abbrev authenticationMayBeSkippedThen : Rule (SecurityStep "receives a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase authenticationMayBeSkippedThenCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("its integrity is verified with success", true)], deed := "skips the primary authentication", done := true }
  broken := { roles := ["AMF"], facts := [("its integrity is verified with success", true)], deed := "skips the primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationMayBeSkippedThen.watch : Watch authenticationMayBeSkippedThen where read := onOccasion "receives a Registration Request over non-3GPP or wireline access" authenticationMayBeSkippedThenCases

def securityModeMayBeSkippedThenCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["its integrity is verified with success"], no := ["a newer security context was activated over 3GPP access"], deeds := ["skips the NAS SMC procedure"] }]

/-- If no newer context came into use over 3GPP access, the NAS security mode command may be left out too. -/
abbrev securityModeMayBeSkippedThen : Rule (SecurityStep "receives a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase securityModeMayBeSkippedThenCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("its integrity is verified with success", true), ("a newer security context was activated over 3GPP access", false)], deed := "skips the NAS SMC procedure", done := true }
  broken := { roles := ["AMF"], facts := [("its integrity is verified with success", true), ("a newer security context was activated over 3GPP access", false)], deed := "skips the NAS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityModeMayBeSkippedThen.watch : Watch securityModeMayBeSkippedThen where read := onOccasion "receives a Registration Request over non-3GPP or wireline access" securityModeMayBeSkippedThenCases

def newerContextIsActivatedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["its integrity is verified with success", "a newer security context was activated over 3GPP access"], deeds := ["activates the newer context with a NAS SMC procedure"] }]

/-- If a newer one did, the AMF activates it over this access by a NAS SMC procedure. -/
abbrev newerContextIsActivated : Rule (SecurityStep "receives a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newerContextIsActivatedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("its integrity is verified with success", true), ("a newer security context was activated over 3GPP access", true)], deed := "activates the newer context with a NAS SMC procedure", done := true }
  broken := { roles := ["AMF"], facts := [("its integrity is verified with success", true), ("a newer security context was activated over 3GPP access", true)], deed := "activates the newer context with a NAS SMC procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newerContextIsActivated.watch : Watch newerContextIsActivated where read := onOccasion "receives a Registration Request over non-3GPP or wireline access" newerContextIsActivatedCases

def otherwiseTheUeIsAuthenticatedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["its integrity is verified with success"], deeds := ["authenticates the UE with a primary authentication"] }]

/-- Without a successful verification, the AMF authenticates the UE. -/
abbrev otherwiseTheUeIsAuthenticated : Rule (SecurityStep "receives a Registration Request over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase otherwiseTheUeIsAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("its integrity is verified with success", false)], deed := "authenticates the UE with a primary authentication", done := true }
  broken := { roles := ["AMF"], facts := [("its integrity is verified with success", false)], deed := "authenticates the UE with a primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherwiseTheUeIsAuthenticated.watch : Watch otherwiseTheUeIsAuthenticated where read := onOccasion "receives a Registration Request over non-3GPP or wireline access" otherwiseTheUeIsAuthenticatedCases

def amfAsksTheAusfForKeysCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["uses one of the methods of 6.1.3", "sends a key request to the AUSF"] }]

/-- To authenticate the UE or the 5G-RG, the AMF takes a method of 6.1.3 and sends a key request to the AUSF. -/
abbrev amfAsksTheAusfForKeys : Rule (SecurityStep "decides to authenticate a UE that registers over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAsksTheAusfForKeysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "uses one of the methods of 6.1.3", done := true }
  broken := { roles := ["AMF"], deed := "uses one of the methods of 6.1.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAsksTheAusfForKeys.watch : Watch amfAsksTheAusfForKeys where read := onOccasion "decides to authenticate a UE that registers over non-3GPP or wireline access" amfAsksTheAusfForKeysCases

def ausfMayStartTheAuthenticationCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["initiates an authentication procedure of 6.1.3"] }]

/-- The AUSF may then start an authentication as 6.1.3 has it. -/
abbrev ausfMayStartTheAuthentication : Rule (SecurityStep "receives the key request of an AMF for a UE over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.inCase ausfMayStartTheAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "initiates an authentication procedure of 6.1.3", done := true }
  broken := { roles := ["AUSF"], deed := "initiates an authentication procedure of 6.1.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfMayStartTheAuthentication.watch : Watch ausfMayStartTheAuthentication where read := onOccasion "receives the key request of an AMF for a UE over non-3GPP or wireline access" ausfMayStartTheAuthenticationCases

def authenticationPacketsTravelInNasCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["encapsulates them in NAS authentication messages", "carries the NAS messages in N2 signalling"] },
   { who := ["N3IWF"], deeds := ["encapsulates the NAS messages in EAP-5G/5G-NAS packets towards the UE"] },
   { who := ["W-AGF"], deeds := ["encapsulates the NAS messages in W-CP messages towards the 5G-RG"] }]

/-- The packets of the authentication are in NAS authentication messages, which N2 carries as far as the N3IWF or the W-AGF; from there to the UE they are in EAP-5G/5G-NAS packets, or for a 5G-RG in messages of the W-CP stack. -/
abbrev authenticationPacketsTravelInNas : Rule (SecurityStep "passes authentication packets of a UE over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF", "N3IWF", "W-AGF"]
  applies x := x.inCase authenticationPacketsTravelInNasCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "encapsulates them in NAS authentication messages", done := true }
  broken := { roles := ["AMF"], deed := "encapsulates them in NAS authentication messages", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationPacketsTravelInNas.watch : Watch authenticationPacketsTravelInNas where read := onOccasion "passes authentication packets of a UE over non-3GPP or wireline access" authenticationPacketsTravelInNasCases

/-! ## The keys of this authentication (33.501 7.2.1, 7B.2) -/

def ausfSendsTheAnchorKeyCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends the SEAF the KSEAF derived from KAUSF"] }]

/-- The last message of the home network gives the SEAF the anchor key KSEAF, derived from KAUSF. -/
abbrev ausfSendsTheAnchorKey : Rule (SecurityStep "sends the final authentication message for a UE over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfSendsTheAnchorKeyCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends the SEAF the KSEAF derived from KAUSF", done := true }
  broken := { roles := ["AUSF"], deed := "sends the SEAF the KSEAF derived from KAUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfSendsTheAnchorKey.watch : Watch ausfSendsTheAnchorKey where read := onOccasion "sends the final authentication message for a UE over non-3GPP or wireline access" ausfSendsTheAnchorKeyCases

def ausfIncludesTheEapSuccessCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["EAP-AKA' is used"], deeds := ["includes the EAP-Success"] }]

/-- With EAP-AKA', it has the EAP-Success too. -/
abbrev ausfIncludesTheEapSuccess : Rule (SecurityStep "sends the final authentication message for a UE over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfIncludesTheEapSuccessCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true)], deed := "includes the EAP-Success", done := true }
  broken := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true)], deed := "includes the EAP-Success", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfIncludesTheEapSuccess.watch : Watch ausfIncludesTheEapSuccess where read := onOccasion "sends the final authentication message for a UE over non-3GPP or wireline access" ausfIncludesTheEapSuccessCases

def seafDerivesKamfForTheAccessCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["derives KAMF from KSEAF", "sends KAMF to the AMF"] }]

/-- The SEAF derives KAMF from it and hands it to the AMF. -/
abbrev seafDerivesKamfForTheAccess : Rule (SecurityStep "receives KSEAF for a UE over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["SEAF"]
  applies x := x.inCase seafDerivesKamfForTheAccessCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "derives KAMF from KSEAF", done := true }
  broken := { roles := ["SEAF"], deed := "derives KAMF from KSEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafDerivesKamfForTheAccess.watch : Watch seafDerivesKamfForTheAccess where read := onOccasion "receives KSEAF for a UE over non-3GPP or wireline access" seafDerivesKamfForTheAccessCases

def bothSidesDeriveTheirNasKeysCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["derives the NAS security keys from KAMF", "sets the NAS COUNTs of the NAS connection identifier 0x02"] },
   { who := ["UE"], deeds := ["derives the anchor key KSEAF", "derives KAMF from KSEAF", "derives the NAS security keys from KAMF", "sets the NAS COUNTs of the NAS connection identifier 0x02"] }]

/-- The AMF derives the NAS keys from this KAMF. The UE, and a 5G-RG likewise, derives KSEAF, then KAMF, then the NAS keys. Both set the NAS COUNTs of the NAS connection 0x02. -/
abbrev bothSidesDeriveTheirNasKeys : Rule (SecurityStep "ends a primary authentication over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase bothSidesDeriveTheirNasKeysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "derives the NAS security keys from KAMF", done := true }
  broken := { roles := ["AMF"], deed := "derives the NAS security keys from KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothSidesDeriveTheirNasKeys.watch : Watch bothSidesDeriveTheirNasKeys where read := onOccasion "ends a primary authentication over non-3GPP or wireline access" bothSidesDeriveTheirNasKeysCases

/-! ## Steps 8 to 11: the security mode command (33.501 7.2.1, and steps 6 to 8 of 7B.2) -/

def amfActivatesNasSecurityCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends a NAS Security Mode Command for the NAS connection identifier 0x02", "sends it to the N3IWF or the W-AGF in an N2 message"] }]

/-- A NAS SMC, sent first to the N3IWF or the W-AGF in an N2 message, activates the NAS security of the connection 0x02. -/
abbrev amfActivatesNasSecurity : Rule (SecurityStep "has to activate NAS security with a UE over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfActivatesNasSecurityCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends a NAS Security Mode Command for the NAS connection identifier 0x02", done := true }
  broken := { roles := ["AMF"], deed := "sends a NAS Security Mode Command for the NAS connection identifier 0x02", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfActivatesNasSecurity.watch : Watch amfActivatesNasSecurity where read := onOccasion "has to activate NAS security with a UE over non-3GPP or wireline access" amfActivatesNasSecurityCases

def commandCarriesTheEapSuccessCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["EAP-AKA' is used"], deeds := ["encapsulates the EAP-Success of the AUSF in the NAS Security Mode Command"] }]

/-- With EAP-AKA', the command holds the EAP-Success of the AUSF. -/
abbrev commandCarriesTheEapSuccess : Rule (SecurityStep "has to activate NAS security with a UE over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase commandCarriesTheEapSuccessCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("EAP-AKA' is used", true)], deed := "encapsulates the EAP-Success of the AUSF in the NAS Security Mode Command", done := true }
  broken := { roles := ["AMF"], facts := [("EAP-AKA' is used", true)], deed := "encapsulates the EAP-Success of the AUSF in the NAS Security Mode Command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandCarriesTheEapSuccess.watch : Watch commandCarriesTheEapSuccess where read := onOccasion "has to activate NAS security with a UE over non-3GPP or wireline access" commandCarriesTheEapSuccessCases

def accessNodePassesTheCommandCases : List SecurityCase :=
  [{ who := ["N3IWF"], deeds := ["forwards it to the UE in an EAP-Request/5G-NAS packet"] },
   { who := ["W-AGF"], deeds := ["forwards it to the 5G-RG"] }]

/-- The N3IWF passes the command to the UE in an EAP-Request/5G-NAS packet, and the W-AGF passes it to the 5G-RG. -/
abbrev accessNodePassesTheCommand : Rule (SecurityStep "receives a NAS Security Mode Command for a UE") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["N3IWF", "W-AGF"]
  applies x := x.inCase accessNodePassesTheCommandCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "forwards it to the UE in an EAP-Request/5G-NAS packet", done := true }
  broken := { roles := ["N3IWF"], deed := "forwards it to the UE in an EAP-Request/5G-NAS packet", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessNodePassesTheCommand.watch : Watch accessNodePassesTheCommand where read := onOccasion "receives a NAS Security Mode Command for a UE" accessNodePassesTheCommandCases

def ueAnswersTheCommandInEapCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["creates or activates the NAS security context of the received ngKSI", "responds as in 6.7.2", "encapsulates the NAS SMC Complete in the EAP-5G Response"] }]

/-- The UE ends the authentication if there was one, takes the security context that the ngKSI designates, creating it if it is new, and answers as 6.7.2 says for the algorithms and parameters chosen. The answer goes in an EAP-5G response. -/
abbrev ueAnswersTheCommandInEap : Rule (SecurityStep "receives a NAS Security Mode Command over untrusted non-3GPP access") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAnswersTheCommandInEapCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "creates or activates the NAS security context of the received ngKSI", done := true }
  broken := { roles := ["UE"], deed := "creates or activates the NAS security context of the received ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAnswersTheCommandInEap.watch : Watch ueAnswersTheCommandInEap where read := onOccasion "receives a NAS Security Mode Command over untrusted non-3GPP access" ueAnswersTheCommandInEapCases

def accessNodePassesTheCompleteCases : List SecurityCase :=
  [{ who := ["N3IWF", "W-AGF"], deeds := ["forwards the NAS packet with the NAS SMC Complete to the AMF over N2"] }]

/-- The N3IWF or the W-AGF passes the answer to the AMF over N2. -/
abbrev accessNodePassesTheComplete : Rule (SecurityStep "receives the NAS SMC Complete of a UE") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["N3IWF", "W-AGF"]
  applies x := x.inCase accessNodePassesTheCompleteCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "forwards the NAS packet with the NAS SMC Complete to the AMF over N2", done := true }
  broken := { roles := ["N3IWF"], deed := "forwards the NAS packet with the NAS SMC Complete to the AMF over N2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessNodePassesTheComplete.watch : Watch accessNodePassesTheComplete where read := onOccasion "receives the NAS SMC Complete of a UE" accessNodePassesTheCompleteCases

/-! ## Steps 12 to 17: the key of the access and the IPsec SA (33.501 7.1, 7.2.1, and steps 9 to 12 of 7B.2) -/

def amfComputesTheAccessKeyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE is behind an N3IWF"], deeds := ["initiates the NGAP procedure that sets up the AN context", "computes KN3IWF from KAMF with the uplink NAS COUNT of the connection 0x02", "includes KN3IWF in the NGAP Initial Context Setup Request"] },
   { who := ["AMF"], so := ["the 5G-RG is behind a W-AGF"], deeds := ["initiates the NGAP procedure that sets up the AN context", "computes KWAGF from KAMF with the uplink NAS COUNT of the connection 0x02", "includes KWAGF in the NGAP Initial Context Setup Request"] }]

/-- The AMF starts the NGAP procedure that sets up the context in the access network. It computes KN3IWF, or KWAGF for a W-AGF, from KAMF with the uplink NAS COUNT of the NAS connection 0x02, as annex A.9 has it, and gives the key in the INITIAL CONTEXT SETUP REQUEST. -/
abbrev amfComputesTheAccessKey : Rule (SecurityStep "has the NAS SMC Complete of a UE, or its verified request without one, over non-3GPP or wireline access") where
  sources := [⟨"33.501", "7.1"⟩, ⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7B.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfComputesTheAccessKeyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is behind an N3IWF", true)], deed := "initiates the NGAP procedure that sets up the AN context", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is behind an N3IWF", true)], deed := "initiates the NGAP procedure that sets up the AN context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfComputesTheAccessKey.watch : Watch amfComputesTheAccessKey where read := onOccasion "has the NAS SMC Complete of a UE, or its verified request without one, over non-3GPP or wireline access" amfComputesTheAccessKeyCases

def n3iwfEndsEapFiveGCases : List SecurityCase :=
  [{ who := ["N3IWF"], so := ["the request has KN3IWF"], deeds := ["sends an EAP-Success of EAP-5G to the UE"] }]

/-- The key KN3IWF in this request is the signal for the N3IWF to send the EAP-Success of EAP-5G. -/
abbrev n3iwfEndsEapFiveG : Rule (SecurityStep "receives a NGAP Initial Context Setup Request for a UE in an EAP-5G session") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase n3iwfEndsEapFiveGCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], facts := [("the request has KN3IWF", true)], deed := "sends an EAP-Success of EAP-5G to the UE", done := true }
  broken := { roles := ["N3IWF"], facts := [("the request has KN3IWF", true)], deed := "sends an EAP-Success of EAP-5G to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfEndsEapFiveG.watch : Watch n3iwfEndsEapFiveG where read := onOccasion "receives a NGAP Initial Context Setup Request for a UE in an EAP-5G session" n3iwfEndsEapFiveGCases

def missingKeyFailsEapFiveGCases : List SecurityCase :=
  [{ who := ["N3IWF"], no := ["the request has KN3IWF"], deeds := ["sends an EAP-Failure to the UE"] }]

/-- If the AMF gave no KN3IWF, the N3IWF answers with an EAP-Failure. -/
abbrev missingKeyFailsEapFiveG : Rule (SecurityStep "receives a NGAP Initial Context Setup Request for a UE in an EAP-5G session") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase missingKeyFailsEapFiveGCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], facts := [("the request has KN3IWF", false)], deed := "sends an EAP-Failure to the UE", done := true }
  broken := { roles := ["N3IWF"], facts := [("the request has KN3IWF", false)], deed := "sends an EAP-Failure to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingKeyFailsEapFiveG.watch : Watch missingKeyFailsEapFiveG where read := onOccasion "receives a NGAP Initial Context Setup Request for a UE in an EAP-5G session" missingKeyFailsEapFiveGCases

def missingKeyBringsNoSuccessCases : List SecurityCase :=
  [{ who := ["N3IWF"], no := ["the request has KN3IWF"], deeds := ["sends an EAP-Success of EAP-5G to the UE"] }]

/-- No EAP-Success is sent without this key. -/
abbrev missingKeyBringsNoSuccess : Rule (SecurityStep "receives a NGAP Initial Context Setup Request for a UE in an EAP-5G session") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase missingKeyBringsNoSuccessCases
  demands x := x.done = false
  respected := { roles := ["N3IWF"], facts := [("the request has KN3IWF", false)], deed := "sends an EAP-Success of EAP-5G to the UE", done := false }
  broken := { roles := ["N3IWF"], facts := [("the request has KN3IWF", false)], deed := "sends an EAP-Success of EAP-5G to the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingKeyBringsNoSuccess.watch : Watch missingKeyBringsNoSuccess where read := onOccasion "receives a NGAP Initial Context Setup Request for a UE in an EAP-5G session" missingKeyBringsNoSuccessCases

def endedSessionHasNoPacketsCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], deeds := ["sends a further EAP-5G packet"] }]

/-- This ends the EAP-5G session: no packet of it follows. -/
abbrev endedSessionHasNoPackets : Rule (SecurityStep "has ended the EAP-5G session with an EAP-Success") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase endedSessionHasNoPacketsCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "sends a further EAP-5G packet", done := false }
  broken := { roles := ["UE"], deed := "sends a further EAP-5G packet", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedSessionHasNoPackets.watch : Watch endedSessionHasNoPackets where read := onOccasion "has ended the EAP-5G session with an EAP-Success" endedSessionHasNoPacketsCases

def ipsecSaUsesKn3iwfCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["creates KN3IWF with the uplink NAS COUNT of the connection 0x02", "uses KN3IWF to authenticate in IKEv2 and establish the IPsec SA"] },
   { who := ["N3IWF"], deeds := ["uses KN3IWF to authenticate in IKEv2 and establish the IPsec SA"] }]

/-- The UE and the N3IWF complete the authentication of IKEv2 and set up the IPsec SA with KN3IWF. The UE makes the key itself, with the uplink NAS COUNT of the NAS connection 0x02. -/
abbrev ipsecSaUsesKn3iwf : Rule (SecurityStep "establishes the IPsec SA of untrusted non-3GPP access") where
  sources := [⟨"33.501", "7.1"⟩, ⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase ipsecSaUsesKn3iwfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "creates KN3IWF with the uplink NAS COUNT of the connection 0x02", done := true }
  broken := { roles := ["UE"], deed := "creates KN3IWF with the uplink NAS COUNT of the connection 0x02", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipsecSaUsesKn3iwf.watch : Watch ipsecSaUsesKn3iwf where read := onOccasion "establishes the IPsec SA of untrusted non-3GPP access" ipsecSaUsesKn3iwfCases

def establishedSaIsAnsweredCases : List SecurityCase :=
  [{ who := ["N3IWF", "TNGF"], so := ["the IPsec SA is established"], deeds := ["sends the NGAP Initial Context Setup Response to the AMF"] }]

/-- Once the IPsec SA with the UE is there, the N3IWF or the TNGF answers the AMF with the NGAP Initial Context Setup Response. -/
abbrev establishedSaIsAnswered : Rule (SecurityStep "has tried to establish the IPsec SA with a UE after a NGAP Initial Context Setup Request") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF"]
  applies x := x.inCase establishedSaIsAnsweredCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], facts := [("the IPsec SA is established", true)], deed := "sends the NGAP Initial Context Setup Response to the AMF", done := true }
  broken := { roles := ["N3IWF"], facts := [("the IPsec SA is established", true)], deed := "sends the NGAP Initial Context Setup Response to the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishedSaIsAnswered.watch : Watch establishedSaIsAnswered where read := onOccasion "has tried to establish the IPsec SA with a UE after a NGAP Initial Context Setup Request" establishedSaIsAnsweredCases

def missingSaIsNotAnsweredCases : List SecurityCase :=
  [{ who := ["N3IWF", "TNGF"], no := ["the IPsec SA is established"], deeds := ["sends the NGAP Initial Context Setup Response to the AMF"] }]

/-- Without the SA, this response is not sent. -/
abbrev missingSaIsNotAnswered : Rule (SecurityStep "has tried to establish the IPsec SA with a UE after a NGAP Initial Context Setup Request") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF"]
  applies x := x.inCase missingSaIsNotAnsweredCases
  demands x := x.done = false
  respected := { roles := ["N3IWF"], facts := [("the IPsec SA is established", false)], deed := "sends the NGAP Initial Context Setup Response to the AMF", done := false }
  broken := { roles := ["N3IWF"], facts := [("the IPsec SA is established", false)], deed := "sends the NGAP Initial Context Setup Response to the AMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingSaIsNotAnswered.watch : Watch missingSaIsNotAnswered where read := onOccasion "has tried to establish the IPsec SA with a UE after a NGAP Initial Context Setup Request" missingSaIsNotAnsweredCases

def acceptGoesThroughTheSaCases : List SecurityCase :=
  [{ who := ["N3IWF", "TNGF"], deeds := ["forwards it to the UE over the established IPsec SA"] }]

/-- The N3IWF or the TNGF passes the Registration Accept to the UE through the IPsec SA. -/
abbrev acceptGoesThroughTheSa : Rule (SecurityStep "receives the NAS Registration Accept for a UE from the AMF") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF"]
  applies x := x.inCase acceptGoesThroughTheSaCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "forwards it to the UE over the established IPsec SA", done := true }
  broken := { roles := ["N3IWF"], deed := "forwards it to the UE over the established IPsec SA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptGoesThroughTheSa.watch : Watch acceptGoesThroughTheSa where read := onOccasion "receives the NAS Registration Accept for a UE from the AMF" acceptGoesThroughTheSaCases

def laterNasGoesThroughTheSaCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF", "TNGF"], deeds := ["sends the message over the established IPsec SA"] }]

/-- So do all the NAS messages that follow. -/
abbrev laterNasGoesThroughTheSa : Rule (SecurityStep "sends a NAS message between a UE and its N3IWF or TNGF after the IPsec SA is established") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "N3IWF", "TNGF"]
  applies x := x.inCase laterNasGoesThroughTheSaCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends the message over the established IPsec SA", done := true }
  broken := { roles := ["UE"], deed := "sends the message over the established IPsec SA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterNasGoesThroughTheSa.watch : Watch laterNasGoesThroughTheSa where read := onOccasion "sends a NAS message between a UE and its N3IWF or TNGF after the IPsec SA is established" laterNasGoesThroughTheSaCases

end FiveG.Security
