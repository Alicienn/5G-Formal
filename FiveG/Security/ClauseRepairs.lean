import FiveG.Security.Messages
import FiveG.Security.KeyDerivation

/-! What the readings of 33.501 of 1 and 2 January 2027 found missing: what conditions exclude, what must not follow a failed check, and demands that a rule over several clauses had stated with the scope of another clause. Their pairs are in `RepairPairs.lean`. -/
namespace FiveG.Security
open FiveG.Ausf FiveG.Sbi
open FiveG.Nrf (textAt)

/-! ## Mobility, identity and N2 and N3 (33.501 6.10 to 9.3) -/

def firstKsnTravelsOverXnCCases : List SecurityCase :=
  [{ who := ["MN"], so := ["it is the first time for the AS security context that the MN shares with the UE"], deeds := ["generates a KSN for the SN", "sends the KSN to the SN over the Xn-C"] }]

/-- For the first security context of an SN and the UE under an AS security context of its own, the MN makes a KSN and hands it to the SN on the control plane of Xn. -/
abbrev firstKsnTravelsOverXnC : Rule (SecurityStep "establishes the security context between an SN and a UE") where
  sources := [⟨"33.501", "6.10.1.2"⟩]
  strength := .must
  actors := ["MN", "gNB", "ng-eNB"]
  applies x := x.inCase firstKsnTravelsOverXnCCases
  demands x := x.done = true
  respected := { roles := ["MN"], facts := [("it is the first time for the AS security context that the MN shares with the UE", true)], deed := "generates a KSN for the SN", done := true }
  broken := { roles := ["MN"], facts := [("it is the first time for the AS security context that the MN shares with the UE", true)], deed := "generates a KSN for the SN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstKsnTravelsOverXnC.watch : Watch firstKsnTravelsOverXnC where read := onOccasion "establishes the security context between an SN and a UE" firstKsnTravelsOverXnCCases

def usimKeepsToTheCasesOfTheNullSchemeCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the USIM calculates the SUCI", "the Home Network Public Key is provisioned"], no := ["the ME calculates the SUCI", "it is for an unauthenticated emergency session without a 5G-GUTI to the chosen PLMN", "the home network has configured the null-scheme", "it answers an Identity Request during a registration for emergency services"], deeds := ["uses the null-scheme"] }]

/-- The cases of the null-scheme bind a calculation in the USIM too, where the ME gets no list of schemes: with the public key there, no emergency and no decision of the home network for it, the SUCI is not made with the null-scheme. -/
abbrev usimKeepsToTheCasesOfTheNullScheme : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE", "USIM"]
  applies x := x.inCase usimKeepsToTheCasesOfTheNullSchemeCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the USIM calculates the SUCI", true), ("the Home Network Public Key is provisioned", true), ("the ME calculates the SUCI", false), ("it is for an unauthenticated emergency session without a 5G-GUTI to the chosen PLMN", false), ("the home network has configured the null-scheme", false), ("it answers an Identity Request during a registration for emergency services", false)], deed := "uses the null-scheme", done := false }
  broken := { roles := ["UE"], facts := [("the USIM calculates the SUCI", true), ("the Home Network Public Key is provisioned", true), ("the ME calculates the SUCI", false), ("it is for an unauthenticated emergency session without a 5G-GUTI to the chosen PLMN", false), ("the home network has configured the null-scheme", false), ("it answers an Identity Request during a registration for emergency services", false)], deed := "uses the null-scheme", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimKeepsToTheCasesOfTheNullScheme.watch : Watch usimKeepsToTheCasesOfTheNullScheme where read := onOccasion "generates a SUCI" usimKeepsToTheCasesOfTheNullSchemeCases

def unusedPairsStayWithoutANewOneCases : List SecurityCase :=
  [{ who := ["ng-eNB"], no := ["it includes an {NH, NCC} pair"], deeds := ["removes the existing unused {NH, NCC} pairs"] }]

/-- Only a pair that comes in the response puts the unused ones out: when the AMF gave none, the ng-eNB keeps those that it has. -/
abbrev unusedPairsStayWithoutANewOne : Rule (SecurityStep "receives an N2 Suspend Response or an N2 Resume Response") where
  sources := [⟨"33.501", "6.16.2.2"⟩, ⟨"33.501", "6.16.2.4"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase unusedPairsStayWithoutANewOneCases
  demands x := x.done = false
  respected := { roles := ["ng-eNB"], facts := [("it includes an {NH, NCC} pair", false)], deed := "removes the existing unused {NH, NCC} pairs", done := false }
  broken := { roles := ["ng-eNB"], facts := [("it includes an {NH, NCC} pair", false)], deed := "removes the existing unused {NH, NCC} pairs", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedPairsStayWithoutANewOne.watch : Watch unusedPairsStayWithoutANewOne where read := onOccasion "receives an N2 Suspend Response or an N2 Resume Response" unusedPairsStayWithoutANewOneCases

def unvalidatedUeIsCheckedByTheOldAmfCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the request indicates that the UE is validated"], deeds := ["skips the integrity check"] }]

/-- The old AMF leaves the integrity check out only on the word of the target AMF that the UE is validated. -/
abbrev unvalidatedUeIsCheckedByTheOldAmf : Rule (SecurityStep "receives a context request for a UE that was handed over from EPS") where
  sources := [⟨"33.501", "8.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unvalidatedUeIsCheckedByTheOldAmfCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the request indicates that the UE is validated", false)], deed := "skips the integrity check", done := false }
  broken := { roles := ["AMF"], facts := [("the request indicates that the UE is validated", false)], deed := "skips the integrity check", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unvalidatedUeIsCheckedByTheOldAmf.watch : Watch unvalidatedUeIsCheckedByTheOldAmf where read := onOccasion "receives a context request for a UE that was handed over from EPS" unvalidatedUeIsCheckedByTheOldAmfCases

def otherAccessNodesSecureN2Cases : List SecurityCase :=
  [{ who := ["N3IWF", "TNGF", "TWIF", "5G-AN"], deeds := ["implements IPsec ESP and IKEv2 with certificates as in 9.1.2 for N2", "supports DTLS as in RFC 6083 for N2", "supports mutual authentication over N2 by DTLS or IKEv2"] }]

/-- The access network has other ends of N2 than the nodes of NG-RAN: an N3IWF, a TNGF or a TWIF has IPsec with certificates and DTLS for it as well, and can authenticate itself and the AMF. -/
abbrev otherAccessNodesSecureN2 : Rule (SecurityStep "declares the security that it has for its interfaces") where
  sources := [⟨"33.501", "9.2"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF", "5G-AN"]
  applies x := x.inCase otherAccessNodesSecureN2Cases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "implements IPsec ESP and IKEv2 with certificates as in 9.1.2 for N2", done := true }
  broken := { roles := ["N3IWF"], deed := "implements IPsec ESP and IKEv2 with certificates as in 9.1.2 for N2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAccessNodesSecureN2.watch : Watch otherAccessNodesSecureN2 where read := onOccasion "declares the security that it has for its interfaces" otherAccessNodesSecureN2Cases

def otherAccessNodesSecureN3Cases : List SecurityCase :=
  [{ who := ["N3IWF", "TNGF", "TWIF", "5G-AN"], deeds := ["implements IPsec ESP and IKEv2 with certificates as in 9.1.2 for N3, with confidentiality, integrity and replay protection"] }]

/-- An N3IWF, a TNGF or a TWIF is an end of N3 in the access network, so it has IPsec with certificates for it, with the three kinds of protection. -/
abbrev otherAccessNodesSecureN3 : Rule (SecurityStep "declares the security that it has for its interfaces") where
  sources := [⟨"33.501", "9.3"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF", "5G-AN"]
  applies x := x.inCase otherAccessNodesSecureN3Cases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "implements IPsec ESP and IKEv2 with certificates as in 9.1.2 for N3, with confidentiality, integrity and replay protection", done := true }
  broken := { roles := ["N3IWF"], deed := "implements IPsec ESP and IKEv2 with certificates as in 9.1.2 for N3, with confidentiality, integrity and replay protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAccessNodesSecureN3.watch : Watch otherAccessNodesSecureN3 where read := onOccasion "declares the security that it has for its interfaces" otherAccessNodesSecureN3Cases

def otherAccessNodesUseDtlsWellCases : List SecurityCase :=
  [{ who := ["N3IWF", "TNGF", "TWIF", "5G-AN"], so := ["it is for N2"], deeds := ["authenticates the other end and is authenticated", "protects integrity, confidentiality and against replay", "follows the TLS profile of 6.2 of 33.210", "follows the certificate profile of 6.1.3a of 33.310", "uses the identities in the end entity certificates for authentication and policy checks"] }]

/-- What DTLS gives on N2, and the profiles that it follows, are the same for the nodes of the access network that are not of NG-RAN. -/
abbrev otherAccessNodesUseDtlsWell : Rule (SecurityStep "protects N2, Xn-C, F1-C or E1 by DTLS") where
  sources := [⟨"33.501", "9.2"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF", "5G-AN"]
  applies x := x.inCase otherAccessNodesUseDtlsWellCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], facts := [("it is for N2", true)], deed := "authenticates the other end and is authenticated", done := true }
  broken := { roles := ["N3IWF"], facts := [("it is for N2", true)], deed := "authenticates the other end and is authenticated", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAccessNodesUseDtlsWell.watch : Watch otherAccessNodesUseDtlsWell where read := onOccasion "protects N2, Xn-C, F1-C or E1 by DTLS" otherAccessNodesUseDtlsWellCases

def otherAccessNodesProtectTheirDataCases : List SecurityCase :=
  [{ who := ["N3IWF", "TNGF", "TWIF", "5G-AN"], so := ["it is control plane data over N2"], deeds := ["protects the integrity of the data", "protects the confidentiality of the data", "protects the data against replay"] },
   { who := ["N3IWF", "TNGF", "TWIF", "5G-AN"], so := ["it is user data over N3"], deeds := ["protects the integrity of the data", "protects the confidentiality of the data", "protects the data against replay"] }]

/-- What an N3IWF, a TNGF or a TWIF sends over N2 and N3 has its integrity and confidentiality protected, and cannot be replayed. -/
abbrev otherAccessNodesProtectTheirData : Rule (SecurityStep "sends data over an interface that is not service based") where
  sources := [⟨"33.501", "9.2"⟩, ⟨"33.501", "9.3"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF", "5G-AN"]
  applies x := x.inCase otherAccessNodesProtectTheirDataCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], facts := [("it is control plane data over N2", true)], deed := "protects the integrity of the data", done := true }
  broken := { roles := ["N3IWF"], facts := [("it is control plane data over N2", true)], deed := "protects the integrity of the data", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAccessNodesProtectTheirData.watch : Watch otherAccessNodesProtectTheirData where read := onOccasion "sends data over an interface that is not service based" otherAccessNodesProtectTheirDataCases

/-! ## Access that is not of 3GPP (33.501 7 to 7B) -/

def homeOperatorDecidesTheTrustCases : List SecurityCase :=
  [{ who := ["home operator"], deeds := ["decides whether the access network is used as trusted or untrusted"] }]

/-- For a UE at home, whether an access network counts as trusted is for the operator of the HPLMN to decide; the network itself does not say it. -/
abbrev homeOperatorDecidesTheTrust : Rule (SecurityStep "has a UE that does not roam and uses a non-3GPP access network") where
  sources := [⟨"33.501", "7.1"⟩]
  strength := .must
  actors := ["home operator", "HPLMN"]
  applies x := x.inCase homeOperatorDecidesTheTrustCases
  demands x := x.done = true
  respected := { roles := ["home operator"], deed := "decides whether the access network is used as trusted or untrusted", done := true }
  broken := { roles := ["home operator"], deed := "decides whether the access network is used as trusted or untrusted", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeOperatorDecidesTheTrust.watch : Watch homeOperatorDecidesTheTrust where read := onOccasion "has a UE that does not roam and uses a non-3GPP access network" homeOperatorDecidesTheTrustCases

def acceptWaitsForTheResponseCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the NGAP Initial Context Setup Response has come"], deeds := ["sends the NAS Registration Accept over N2 towards the node"] }]

/-- The AMF holds the Registration Accept back until the N3IWF has answered: before that there is no IPsec SA to carry it. -/
abbrev acceptWaitsForTheResponse : Rule (SecurityStep "has sent an N3IWF the NGAP Initial Context Setup Request for a UE") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase acceptWaitsForTheResponseCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the NGAP Initial Context Setup Response has come", false)], deed := "sends the NAS Registration Accept over N2 towards the node", done := false }
  broken := { roles := ["AMF"], facts := [("the NGAP Initial Context Setup Response has come", false)], deed := "sends the NAS Registration Accept over N2 towards the node", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptWaitsForTheResponse.watch : Watch acceptWaitsForTheResponse where read := onOccasion "has sent an N3IWF the NGAP Initial Context Setup Request for a UE" acceptWaitsForTheResponseCases

def unansweredSessionFailsCases : List SecurityCase :=
  [{ who := ["N3IWF"], deeds := ["sends an EAP-Failure to the UE"] }]

/-- The UE is told the failure also when the AMF sends nothing at all, and not only when its request lacks the key. -/
abbrev unansweredSessionFails : Rule (SecurityStep "gets no KN3IWF from the AMF for a UE in an EAP-5G session") where
  sources := [⟨"33.501", "7.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase unansweredSessionFailsCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "sends an EAP-Failure to the UE", done := true }
  broken := { roles := ["N3IWF"], deed := "sends an EAP-Failure to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unansweredSessionFails.watch : Watch unansweredSessionFails where read := onOccasion "gets no KN3IWF from the AMF for a UE in an EAP-5G session" unansweredSessionFailsCases

def notificationWaitsForTheKeyCases : List SecurityCase :=
  [{ who := ["TNGF"], no := ["it has received KTNGF from the AMF"], deeds := ["sends the UE an EAP-Request/5G-Notification with the TNGF Contact Info"] }]

/-- The TNGF gives its address to the UE after the AMF gave it KTNGF, and not before. -/
abbrev notificationWaitsForTheKey : Rule (SecurityStep "runs the EAP-5G session of a UE over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase notificationWaitsForTheKeyCases
  demands x := x.done = false
  respected := { roles := ["TNGF"], facts := [("it has received KTNGF from the AMF", false)], deed := "sends the UE an EAP-Request/5G-Notification with the TNGF Contact Info", done := false }
  broken := { roles := ["TNGF"], facts := [("it has received KTNGF from the AMF", false)], deed := "sends the UE an EAP-Request/5G-Notification with the TNGF Contact Info", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationWaitsForTheKey.watch : Watch notificationWaitsForTheKey where read := onOccasion "runs the EAP-5G session of a UE over trusted non-3GPP access" notificationWaitsForTheKeyCases

def nullSecurityNeedsTheWaiverCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the answer indicates that authentication is not required"], deeds := ["establishes NAS security with the W-AGF with NULL encryption and NULL integrity protection"] }]

/-- The NULL algorithms towards the W-AGF rest on the word of the home network that it asks for no authentication; without it the AMF does not set them up. -/
abbrev nullSecurityNeedsTheWaiver : Rule (SecurityStep "receives the answer of the AUSF for an FN-RG") where
  sources := [⟨"33.501", "7B.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nullSecurityNeedsTheWaiverCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the answer indicates that authentication is not required", false)], deed := "establishes NAS security with the W-AGF with NULL encryption and NULL integrity protection", done := false }
  broken := { roles := ["AMF"], facts := [("the answer indicates that authentication is not required", false)], deed := "establishes NAS security with the W-AGF with NULL encryption and NULL integrity protection", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSecurityNeedsTheWaiver.watch : Watch nullSecurityNeedsTheWaiver where read := onOccasion "receives the answer of the AUSF for an FN-RG" nullSecurityNeedsTheWaiverCases

def failedDeviceGetsNoMskCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the verification of the message is successful"], deeds := ["generates the MSK", "includes the EAP-Success in its answer to the AMF", "includes the MSK in its answer to the AMF"] }]

/-- A response that fails the verification brings neither an MSK nor an EAP-Success. -/
abbrev failedDeviceGetsNoMsk : Rule (SecurityStep "receives the EAP-Response/AKA'-Challenge of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase failedDeviceGetsNoMskCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the verification of the message is successful", false)], deed := "generates the MSK", done := false }
  broken := { roles := ["AUSF"], facts := [("the verification of the message is successful", false)], deed := "generates the MSK", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDeviceGetsNoMsk.watch : Watch failedDeviceGetsNoMsk where read := onOccasion "receives the EAP-Response/AKA'-Challenge of an AUN3 device" failedDeviceGetsNoMskCases

def failedDeviceGetsNoKausfCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the verification of the message is successful"], deeds := ["generates KAUSF", "includes the EAP-Success in its answer to the AMF", "includes the anchor key in its answer to the AMF"] }]

/-- For a device with the key hierarchy of 5G, a response that fails the verification brings no KAUSF, no anchor key and no EAP-Success. -/
abbrev failedDeviceGetsNoKausf : Rule (SecurityStep "receives the EAP-Response/AKA'-Challenge of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase failedDeviceGetsNoKausfCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the verification of the message is successful", false)], deed := "generates KAUSF", done := false }
  broken := { roles := ["AUSF"], facts := [("the verification of the message is successful", false)], deed := "generates KAUSF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedDeviceGetsNoKausf.watch : Watch failedDeviceGetsNoKausf where read := onOccasion "receives the EAP-Response/AKA'-Challenge of an AUN3 device" failedDeviceGetsNoKausfCases

def concealedIdentityIsLeftAloneCases : List SecurityCase :=
  [{ who := ["5G-RG"], so := ["the identity is a SUCI"], no := ["the identity is a NAI-based SUPI"], deeds := ["constructs a SUCI with the null scheme from the SUPI"] }]

/-- The 5G-RG makes a SUCI itself only out of a SUPI in the form of a NAI. A device that conceals its identity already gave the SUCI that goes into the registration. -/
abbrev concealedIdentityIsLeftAlone : Rule (SecurityStep "receives the EAP response/Identity of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase concealedIdentityIsLeftAloneCases
  demands x := x.done = false
  respected := { roles := ["5G-RG"], facts := [("the identity is a SUCI", true), ("the identity is a NAI-based SUPI", false)], deed := "constructs a SUCI with the null scheme from the SUPI", done := false }
  broken := { roles := ["5G-RG"], facts := [("the identity is a SUCI", true), ("the identity is a NAI-based SUPI", false)], deed := "constructs a SUCI with the null scheme from the SUPI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def concealedIdentityIsLeftAlone.watch : Watch concealedIdentityIsLeftAlone where read := onOccasion "receives the EAP response/Identity of an AUN3 device" concealedIdentityIsLeftAloneCases

/-! ## Emergency and secondary authentication (33.501 10, 11) -/

def emergencyUeKnowsItsIntentCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the serving network policy allows unauthenticated emergency sessions"], deeds := ["knows that it intends to establish an unauthenticated IMS emergency session"] }]

/-- The UE remembers what it asked for: from the request on, it knows that it means to have an emergency session without authentication. -/
abbrev emergencyUeKnowsItsIntent : Rule (SecurityStep "has sent an Emergency Registration Request") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyUeKnowsItsIntentCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "knows that it intends to establish an unauthenticated IMS emergency session", done := true }
  broken := { roles := ["UE"], facts := [("the serving network policy allows unauthenticated emergency sessions", true)], deed := "knows that it intends to establish an unauthenticated IMS emergency session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyUeKnowsItsIntent.watch : Watch emergencyUeKnowsItsIntent where read := onOccasion "has sent an Emergency Registration Request" emergencyUeKnowsItsIntentCases

def nullCommandNeedsAFailureCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it can identify the subscriber", "it can obtain an authentication vector"], no := ["the verification of the UE was unsuccessful", "it received an AUTHENTICATION FAILURE with a cause of 24.501 5.4.1.2.4.5 or 5.4.1.3.7"], deeds := ["sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports"] }]

/-- Outside the cases listed, as after an authentication that succeeded, the AMF does not choose the NULL algorithms for an emergency registration. -/
abbrev nullCommandNeedsAFailure : Rule (SecurityStep "serves an Emergency Registration under a policy that allows unauthenticated emergency sessions") where
  sources := [⟨"33.501", "10.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nullCommandNeedsAFailureCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it can identify the subscriber", true), ("it can obtain an authentication vector", true), ("the verification of the UE was unsuccessful", false), ("it received an AUTHENTICATION FAILURE with a cause of 24.501 5.4.1.2.4.5 or 5.4.1.3.7", false)], deed := "sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports", done := false }
  broken := { roles := ["AMF"], facts := [("it can identify the subscriber", true), ("it can obtain an authentication vector", true), ("the verification of the UE was unsuccessful", false), ("it received an AUTHENTICATION FAILURE with a cause of 24.501 5.4.1.2.4.5 or 5.4.1.3.7", false)], deed := "sends a NAS Security Mode Command with the NULL algorithms regardless of what the UE supports", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullCommandNeedsAFailure.watch : Watch nullCommandNeedsAFailure where read := onOccasion "serves an Emergency Registration under a policy that allows unauthenticated emergency sessions" nullCommandNeedsAFailureCases

def failedReauthenticationBringsNoSuccessCases : List SecurityCase :=
  [{ who := ["SMF"], no := ["the authentication succeeded"], deeds := ["sends the EAP Success to the UE"] }]

/-- A re-authentication that failed is not told to the UE as a success. -/
abbrev failedReauthenticationBringsNoSuccess : Rule (SecurityStep "receives the result of a secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase failedReauthenticationBringsNoSuccessCases
  demands x := x.done = false
  respected := { roles := ["SMF"], facts := [("the authentication succeeded", false)], deed := "sends the EAP Success to the UE", done := false }
  broken := { roles := ["SMF"], facts := [("the authentication succeeded", false)], deed := "sends the EAP Success to the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedReauthenticationBringsNoSuccess.watch : Watch failedReauthenticationBringsNoSuccess where read := onOccasion "receives the result of a secondary re-authentication" failedReauthenticationBringsNoSuccessCases

def failureWaitsForTheUpfCases : List SecurityCase :=
  [{ who := ["SMF"], no := ["the authentication succeeded", "the N4 Session Modification with the selected UPF is completed"], deeds := ["sends the EAP Failure to the UE via the AMF"] }]

/-- The UE learns of the failure once the UPF has been told and the N4 session is modified; until then the SMF keeps the EAP-Failure. -/
abbrev failureWaitsForTheUpf : Rule (SecurityStep "receives the result of a secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase failureWaitsForTheUpfCases
  demands x := x.done = false
  respected := { roles := ["SMF"], facts := [("the authentication succeeded", false), ("the N4 Session Modification with the selected UPF is completed", false)], deed := "sends the EAP Failure to the UE via the AMF", done := false }
  broken := { roles := ["SMF"], facts := [("the authentication succeeded", false), ("the N4 Session Modification with the selected UPF is completed", false)], deed := "sends the EAP Failure to the UE via the AMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureWaitsForTheUpf.watch : Watch failureWaitsForTheUpf where read := onOccasion "receives the result of a secondary re-authentication" failureWaitsForTheUpfCases

/-! ## Exposure and management: each interface with its own scope (33.501 12, 15) -/

def outsideAfIsAuthenticatedByTlsCases : List SecurityCase :=
  [{ who := ["NEF", "AF"], so := ["the AF is outside the 3GPP operator domain"], deeds := ["authenticates both sides by TLS"] }]

/-- With an AF outside the domain of the operator, TLS authenticates the NEF and the AF to each other. For an AF inside, this clause says nothing. -/
abbrev outsideAfIsAuthenticatedByTls : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "12.2"⟩]
  strength := .must
  actors := ["NEF", "AF"]
  applies x := x.inCase outsideAfIsAuthenticatedByTlsCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the AF is outside the 3GPP operator domain", true)], deed := "authenticates both sides by TLS", done := true }
  broken := { roles := ["NEF"], facts := [("the AF is outside the 3GPP operator domain", true)], deed := "authenticates both sides by TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outsideAfIsAuthenticatedByTls.watch : Watch outsideAfIsAuthenticatedByTls where read := onOccasion "communicates over an interface of exposure, management or monitoring" outsideAfIsAuthenticatedByTlsCases

def nefCertificatesFollowTheProfileCases : List SecurityCase :=
  [{ who := ["NEF", "AF"], deeds := ["follows the certificate profile of 33.310 6.1.3a", "uses the identities in the end entity certificates for authentication and policy checks"] }]

/-- Where the NEF and an AF authenticate with certificates, these have the profile of 33.310 6.1.3a, and the identities in those of the ends serve for the authentication and the checks of policy. -/
abbrev nefCertificatesFollowTheProfile : Rule (SecurityStep "uses certificates on an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "12.2"⟩]
  strength := .must
  actors := ["NEF", "AF"]
  applies x := x.inCase nefCertificatesFollowTheProfileCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "follows the certificate profile of 33.310 6.1.3a", done := true }
  broken := { roles := ["NEF"], deed := "follows the certificate profile of 33.310 6.1.3a", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefCertificatesFollowTheProfile.watch : Watch nefCertificatesFollowTheProfile where read := onOccasion "uses certificates on an interface of exposure, management or monitoring" nefCertificatesFollowTheProfileCases

def nefInterfaceIsProtectedByTlsCases : List SecurityCase :=
  [{ who := ["NEF", "AF"], deeds := ["protects integrity, confidentiality and against replay by TLS"] }]

/-- Between the NEF and any AF, TLS protects what is sent: its integrity, its confidentiality, and against replay. -/
abbrev nefInterfaceIsProtectedByTls : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "12.3"⟩]
  strength := .must
  actors := ["NEF", "AF"]
  applies x := x.inCase nefInterfaceIsProtectedByTlsCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "protects integrity, confidentiality and against replay by TLS", done := true }
  broken := { roles := ["NEF"], deed := "protects integrity, confidentiality and against replay by TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefInterfaceIsProtectedByTls.watch : Watch nefInterfaceIsProtectedByTls where read := onOccasion "communicates over an interface of exposure, management or monitoring" nefInterfaceIsProtectedByTlsCases

def outsideManagementIsAuthenticatedByTlsCases : List SecurityCase :=
  [{ who := ["management service producer", "management service consumer"], so := ["the consumer is outside the trust domain of the operator"], deeds := ["authenticates both sides by TLS"] }]

/-- A consumer of management services outside the trust domain of the operator and the producer authenticate each other by TLS. -/
abbrev outsideManagementIsAuthenticatedByTls : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "15.2"⟩, ⟨"33.501", "15.3"⟩]
  strength := .must
  actors := ["management service producer", "management service consumer"]
  applies x := x.inCase outsideManagementIsAuthenticatedByTlsCases
  demands x := x.done = true
  respected := { roles := ["management service producer"], facts := [("the consumer is outside the trust domain of the operator", true)], deed := "authenticates both sides by TLS", done := true }
  broken := { roles := ["management service producer"], facts := [("the consumer is outside the trust domain of the operator", true)], deed := "authenticates both sides by TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outsideManagementIsAuthenticatedByTls.watch : Watch outsideManagementIsAuthenticatedByTls where read := onOccasion "communicates over an interface of exposure, management or monitoring" outsideManagementIsAuthenticatedByTlsCases

def outsideManagementIsProtectedByTlsCases : List SecurityCase :=
  [{ who := ["management service producer", "management service consumer"], so := ["the consumer is outside the trust domain of the operator"], deeds := ["protects integrity, confidentiality and against replay by TLS"] }]

/-- With such a consumer, TLS also protects integrity and confidentiality, and against replay. -/
abbrev outsideManagementIsProtectedByTls : Rule (SecurityStep "communicates over an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "15.3"⟩]
  strength := .must
  actors := ["management service producer", "management service consumer"]
  applies x := x.inCase outsideManagementIsProtectedByTlsCases
  demands x := x.done = true
  respected := { roles := ["management service producer"], facts := [("the consumer is outside the trust domain of the operator", true)], deed := "protects integrity, confidentiality and against replay by TLS", done := true }
  broken := { roles := ["management service producer"], facts := [("the consumer is outside the trust domain of the operator", true)], deed := "protects integrity, confidentiality and against replay by TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outsideManagementIsProtectedByTls.watch : Watch outsideManagementIsProtectedByTls where read := onOccasion "communicates over an interface of exposure, management or monitoring" outsideManagementIsProtectedByTlsCases

def outsideManagementCertificatesFollowTheProfileCases : List SecurityCase :=
  [{ who := ["management service producer", "management service consumer"], so := ["the consumer is outside the trust domain of the operator"], deeds := ["follows the certificate profile of 33.310 6.1.3a", "uses the identities in the end entity certificates for authentication and policy checks"] }]

/-- The certificates used with a consumer outside the trust domain have the profile of 33.310 6.1.3a, and the identities in those of the ends serve for the authentication and the checks of policy. -/
abbrev outsideManagementCertificatesFollowTheProfile : Rule (SecurityStep "uses certificates on an interface of exposure, management or monitoring") where
  sources := [⟨"33.501", "15.2"⟩, ⟨"33.501", "15.3"⟩]
  strength := .must
  actors := ["management service producer", "management service consumer"]
  applies x := x.inCase outsideManagementCertificatesFollowTheProfileCases
  demands x := x.done = true
  respected := { roles := ["management service producer"], facts := [("the consumer is outside the trust domain of the operator", true)], deed := "follows the certificate profile of 33.310 6.1.3a", done := true }
  broken := { roles := ["management service producer"], facts := [("the consumer is outside the trust domain of the operator", true)], deed := "follows the certificate profile of 33.310 6.1.3a", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outsideManagementCertificatesFollowTheProfile.watch : Watch outsideManagementCertificatesFollowTheProfile where read := onOccasion "uses certificates on an interface of exposure, management or monitoring" outsideManagementCertificatesFollowTheProfileCases

/-! ## Services, slices and annexes (33.501 14, 16, B, C) -/

def failedAuthenticationClearsNothingCases : List SecurityCase :=
  [{ who := ["UDM"], no := ["the authentication was successful"], deeds := ["requests the old AUSF to clear the stale security parameters with Nausf_UEAuthentication_deregister"] }]

/-- As long as the authentication in the other instance has not succeeded, the parameters in the old AUSF are not stale, and the UDM does not have them cleared. -/
abbrev failedAuthenticationClearsNothing : Rule (SecurityStep "has a UE authenticated in another AUSF instance") where
  sources := [⟨"33.501", "14.1.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase failedAuthenticationClearsNothingCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the authentication was successful", false)], deed := "requests the old AUSF to clear the stale security parameters with Nausf_UEAuthentication_deregister", done := false }
  broken := { roles := ["UDM"], facts := [("the authentication was successful", false)], deed := "requests the old AUSF to clear the stale security parameters with Nausf_UEAuthentication_deregister", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedAuthenticationClearsNothing.watch : Watch failedAuthenticationClearsNothing where read := onOccasion "has a UE authenticated in another AUSF instance" failedAuthenticationClearsNothingCases

def steeringCodesAreThoseOfTheAnnexCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["calculates SoR-MAC-IAUSF as in A.17 from KAUSF, the Steering Information List and the ACK Indication"] },
   { who := ["AUSF"], so := ["the ACK Indication asks for the acknowledgement"], deeds := ["computes SoR-XMAC-IUE as in A.18"] }]

/-- The AUSF makes the code of the steering information by the function of A.17, out of KAUSF and of what the requester gave; for an acknowledgement, it makes the expected code by that of A.18. -/
abbrev steeringCodesAreThoseOfTheAnnex : Rule (SecurityStep "protects steering information for a requester") where
  sources := [⟨"33.501", "14.1.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase steeringCodesAreThoseOfTheAnnexCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "calculates SoR-MAC-IAUSF as in A.17 from KAUSF, the Steering Information List and the ACK Indication", done := true }
  broken := { roles := ["AUSF"], deed := "calculates SoR-MAC-IAUSF as in A.17 from KAUSF, the Steering Information List and the ACK Indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringCodesAreThoseOfTheAnnex.watch : Watch steeringCodesAreThoseOfTheAnnex where read := onOccasion "protects steering information for a requester" steeringCodesAreThoseOfTheAnnexCases

def updateCodesAreThoseOfTheAnnexCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["calculates UPU-MAC-IAUSF as in A.19 from KAUSF and the UE Parameters Update Data"] },
   { who := ["AUSF"], so := ["the request has an ACK Indication"], deeds := ["computes UPU-XMAC-IUE as in A.20"] }]

/-- The AUSF makes the code of the update by the function of A.19, out of KAUSF and the data of the requester; for an acknowledgement, it makes the expected code by that of A.20. -/
abbrev updateCodesAreThoseOfTheAnnex : Rule (SecurityStep "protects an update of the UE parameters for a requester") where
  sources := [⟨"33.501", "14.1.4"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase updateCodesAreThoseOfTheAnnexCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "calculates UPU-MAC-IAUSF as in A.19 from KAUSF and the UE Parameters Update Data", done := true }
  broken := { roles := ["AUSF"], deed := "calculates UPU-MAC-IAUSF as in A.19 from KAUSF and the UE Parameters Update Data", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateCodesAreThoseOfTheAnnex.watch : Watch updateCodesAreThoseOfTheAnnex where read := onOccasion "protects an update of the UE parameters for a requester" updateCodesAreThoseOfTheAnnexCases

def sliceMethodHidesTheEapIdCases : List SecurityCase :=
  [{ who := ["UE", "AAA-S"], so := ["the privacy of the EAP ID has to be protected"], deeds := ["uses an EAP method that can protect privacy"] }]

/-- If the EAP ID is to stay private, the EAP method for the slice is best one that is able to hide it. -/
abbrev sliceMethodHidesTheEapId : Rule (SecurityStep "takes part in the NSSAA of a UE") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .should
  actors := ["UE", "AAA-S"]
  applies x := x.inCase sliceMethodHidesTheEapIdCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the privacy of the EAP ID has to be protected", true)], deed := "uses an EAP method that can protect privacy", done := true }
  broken := { roles := ["UE"], facts := [("the privacy of the EAP ID has to be protected", true)], deed := "uses an EAP method that can protect privacy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceMethodHidesTheEapId.watch : Watch sliceMethodHidesTheEapId where read := onOccasion "takes part in the NSSAA of a UE" sliceMethodHidesTheEapIdCases

def proxyMayBeInTheNssaafCases : List SecurityCase :=
  [{ who := ["NSSAAF", "AAA-P"], deeds := ["is co-located with the other of the NSSAAF and the AAA-P"] }]

/-- The NSSAAF and the AAA proxy can be one and the same place. -/
abbrev proxyMayBeInTheNssaaf : Rule (SecurityStep "takes part in the NSSAA of a UE") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .may
  actors := ["NSSAAF", "AAA-P"]
  applies x := x.inCase proxyMayBeInTheNssaafCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "is co-located with the other of the NSSAAF and the AAA-P", done := true }
  broken := { roles := ["NSSAAF"], deed := "is co-located with the other of the NSSAAF and the AAA-P", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyMayBeInTheNssaaf.watch : Watch proxyMayBeInTheNssaaf where read := onOccasion "takes part in the NSSAA of a UE" proxyMayBeInTheNssaafCases

def nsacfIsToldTheEventCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the AF is authorized"], deeds := ["includes the Event ID, the Event Filter and the Event Reporting information in the request to the NSACF"] }]

/-- The request that the NEF passes on to the NSACF holds the event, its filter and how to report it. -/
abbrev nsacfIsToldTheEvent : Rule (SecurityStep "has checked an AF for a subscription to the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nsacfIsToldTheEventCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the AF is authorized", true)], deed := "includes the Event ID, the Event Filter and the Event Reporting information in the request to the NSACF", done := true }
  broken := { roles := ["NEF"], facts := [("the AF is authorized", true)], deed := "includes the Event ID, the Event Filter and the Event Reporting information in the request to the NSACF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsacfIsToldTheEvent.watch : Watch nsacfIsToldTheEvent where read := onOccasion "has checked an AF for a subscription to the use of a slice" nsacfIsToldTheEventCases

def quotaTokenWaitsForTheChecksCases : List SecurityCase :=
  [{ who := ["NRF", "NEF", "CAPIF core function"], no := ["the AF is authenticated"], deeds := ["generates a token for the AF"] },
   { who := ["NRF", "NEF", "CAPIF core function"], no := ["the AF is authorized"], deeds := ["generates a token for the AF"] }]

/-- No token is made for an AF before it is both authenticated and authorized. -/
abbrev quotaTokenWaitsForTheChecks : Rule (SecurityStep "serves an AF that wants to subscribe to the use of a slice") where
  sources := [⟨"33.501", "16.6.3"⟩]
  strength := .must
  actors := ["NRF", "NEF", "CAPIF core function"]
  applies x := x.inCase quotaTokenWaitsForTheChecksCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the AF is authenticated", false)], deed := "generates a token for the AF", done := false }
  broken := { roles := ["NRF"], facts := [("the AF is authenticated", false)], deed := "generates a token for the AF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quotaTokenWaitsForTheChecks.watch : Watch quotaTokenWaitsForTheChecks where read := onOccasion "serves an AF that wants to subscribe to the use of a slice" quotaTokenWaitsForTheChecksCases

def ueIsToldOfTheTlsPrivacyCases : List SecurityCase :=
  [{ who := ["home operator"], so := ["privacy is an option in the TLS layer"], deeds := ["configures the UE with the information that privacy is enabled in the TLS layer"] }]

/-- Where privacy in TLS is a choice and not built in, as in TLS 1.2, the operator has to let the UE know by configuration that it is on. -/
abbrev ueIsToldOfTheTlsPrivacy : Rule (SecurityStep "provides identifier privacy in the TLS layer of EAP-TLS") where
  sources := [⟨"33.501", "B.2.1.2.2"⟩]
  strength := .must
  actors := ["home operator"]
  applies x := x.inCase ueIsToldOfTheTlsPrivacyCases
  demands x := x.done = true
  respected := { roles := ["home operator"], facts := [("privacy is an option in the TLS layer", true)], deed := "configures the UE with the information that privacy is enabled in the TLS layer", done := true }
  broken := { roles := ["home operator"], facts := [("privacy is an option in the TLS layer", true)], deed := "configures the UE with the information that privacy is enabled in the TLS layer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIsToldOfTheTlsPrivacy.watch : Watch ueIsToldOfTheTlsPrivacy where read := onOccasion "provides identifier privacy in the TLS layer of EAP-TLS" ueIsToldOfTheTlsPrivacyCases

def uniqueSchemesAreUsedWithCareCases : List SecurityCase :=
  [{ who := ["home operator"], so := ["the scheme is unique to the group"], deeds := ["considers that the scheme may weaken the privacy of these users"] }]

/-- A scheme that only a few users have sets them apart from all others, so the operator should weigh this before it gives them one. -/
abbrev uniqueSchemesAreUsedWithCare : Rule (SecurityStep "chooses a protection scheme for a small group of users") where
  sources := [⟨"33.501", "C.1"⟩]
  strength := .should
  actors := ["home operator"]
  applies x := x.inCase uniqueSchemesAreUsedWithCareCases
  demands x := x.done = true
  respected := { roles := ["home operator"], facts := [("the scheme is unique to the group", true)], deed := "considers that the scheme may weaken the privacy of these users", done := true }
  broken := { roles := ["home operator"], facts := [("the scheme is unique to the group", true)], deed := "considers that the scheme may weaken the privacy of these users", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uniqueSchemesAreUsedWithCare.watch : Watch uniqueSchemesAreUsedWithCare where read := onOccasion "chooses a protection scheme for a small group of users" uniqueSchemesAreUsedWithCareCases

/-! ## Between networks (33.501 13) -/

def otherSecurityMayReplaceTlsCases : List SecurityCase :=
  [{ who := ["NF"], so := ["network security is provided by other means"], deeds := ["leaves TLS out"] }]

/-- Inside a PLMN that secures its network by other means, the functions can do without TLS. -/
abbrev otherSecurityMayReplaceTls : Rule (SecurityStep "exchanges messages with another network function of its PLMN") where
  sources := [⟨"33.501", "13.1.0"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase otherSecurityMayReplaceTlsCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("network security is provided by other means", true)], deed := "leaves TLS out", done := true }
  broken := { roles := ["NF"], facts := [("network security is provided by other means", true)], deed := "leaves TLS out", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherSecurityMayReplaceTls.watch : Watch otherSecurityMayReplaceTls where read := onOccasion "exchanges messages with another network function of its PLMN" otherSecurityMayReplaceTlsCases

def protectedRequestGoesByPostCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message is a request"], deeds := ["sends this message with HTTP POST"] }]

/-- A protected request leaves the cSEPP by a POST, whatever its own method was. The answer comes back in the response to it, so this is not asked of a response. -/
abbrev protectedRequestGoesByPost : Rule (SecurityStep "sends over N32-f with PRINS a message received from an NF or an SCP") where
  sources := [⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase protectedRequestGoesByPostCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is a request", true)], deed := "sends this message with HTTP POST", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is a request", true)], deed := "sends this message with HTTP POST", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectedRequestGoesByPost.watch : Watch protectedRequestGoesByPost where read := onOccasion "sends over N32-f with PRINS a message received from an NF or an SCP" protectedRequestGoesByPostCases

def policiesMayBeExchangedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["exchanges data-type encryption policies and modification policies"] }]

/-- In the exchange of parameters, the two policies are what the SEPPs are free to exchange; the cipher suites and the context identifiers are not left to them. -/
abbrev policiesMayBeExchanged : Rule (SecurityStep "negotiates the parameters of PRINS with another SEPP") where
  sources := [⟨"33.501", "13.2.2.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase policiesMayBeExchangedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "exchanges data-type encryption policies and modification policies", done := true }
  broken := { roles := ["SEPP"], deed := "exchanges data-type encryption policies and modification policies", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesMayBeExchanged.watch : Watch policiesMayBeExchanged where read := onOccasion "negotiates the parameters of PRINS with another SEPP" policiesMayBeExchangedCases

def modificationPolicyIsAgreedBeforeCases : List SecurityCase :=
  [{ who := ["PLMN operator"], so := ["it has a business relationship with the provider of the Roaming Intermediary"], deeds := ["has agreed the modification policy with this provider"] }]

/-- What the intermediary may change is settled between the operator and its own provider before there is an N32 connection. -/
abbrev modificationPolicyIsAgreedBefore : Rule (SecurityStep "is about to have an N32 connection established that passes by a Roaming Intermediary") where
  sources := [⟨"33.501", "13.2.3.4"⟩]
  strength := .must
  actors := ["PLMN operator"]
  applies x := x.inCase modificationPolicyIsAgreedBeforeCases
  demands x := x.done = true
  respected := { roles := ["PLMN operator"], facts := [("it has a business relationship with the provider of the Roaming Intermediary", true)], deed := "has agreed the modification policy with this provider", done := true }
  broken := { roles := ["PLMN operator"], facts := [("it has a business relationship with the provider of the Roaming Intermediary", true)], deed := "has agreed the modification policy with this provider", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationPolicyIsAgreedBefore.watch : Watch modificationPolicyIsAgreedBefore where read := onOccasion "is about to have an N32 connection established that passes by a Roaming Intermediary" modificationPolicyIsAgreedBeforeCases

def intermediarySignaturesAreReadByTheProfileCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["follows the JWS profile of 33.210"] }]

/-- The JWS profile binds the SEPP as well when it handles what the intermediaries signed. -/
abbrev intermediarySignaturesAreReadByTheProfile : Rule (SecurityStep "verifies the JWS signature of a Roaming Intermediary") where
  sources := [⟨"33.501", "13.2.4.9"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase intermediarySignaturesAreReadByTheProfileCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "follows the JWS profile of 33.210", done := true }
  broken := { roles := ["SEPP"], deed := "follows the JWS profile of 33.210", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediarySignaturesAreReadByTheProfile.watch : Watch intermediarySignaturesAreReadByTheProfile where read := onOccasion "verifies the JWS signature of a Roaming Intermediary" intermediarySignaturesAreReadByTheProfileCases

/-! ## Messages and a derivation (33.501 14, A.19) -/

/-- The answer of the AUSF to a later request of an authentication by EAP-AKA' has the EAP packet that goes on to the UE, the last one too. -/
abbrev laterAnswerHasItsPacket : Rule (AusfSent "33.501 14: EAP packet in a later answer") where
  sources := [⟨"33.501", "14.1.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.continueEap] 200 = true
  demands x := x.json.has "eapPayload" = true
  respected := { sent := ausfAnswer (ausfAsk .continueEap "{\"eapPayload\":\"AgEACDIBAAA=\"}") 200 "{\"eapPayload\":\"AwEABA==\",\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kSeaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}" }
  broken := { sent := ausfAnswer (ausfAsk .continueEap "{\"eapPayload\":\"AgEACDIBAAA=\"}") 200 "{\"authResult\":\"AUTHENTICATION_SUCCESS\",\"kSeaf\":\"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterAnswerHasItsPacket.watch : Watch laterAnswerHasItsPacket where read := ausfMessages "33.501 14: EAP packet in a later answer"

/-- To a request that gives the SUPI, the UDM does not give it back: the SUPI is there for a requester that had only a SUCI. -/
abbrev supiNeedsASuciAtTheUdm : Rule (AusfSent "33.501 14: SUPI for a SUPI") where
  sources := [⟨"33.501", "14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := givesAuthenticationData x = true ∧ namesUe (udmUser x.request) = true ∧ (udmUser x.request).startsWith "suci-" = false
  demands x := x.json.has "supi" = false
  respected := { sent := ausfAnswer (udmAsk "imsi-123450000000001" "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") 200 "{\"authType\":\"EAP_TLS\"}" (sender := anotherUdm) }
  broken := { sent := ausfAnswer (udmAsk "imsi-123450000000001" "generate-auth-data" "{\"servingNetworkName\":\"5G:mnc045.mcc123.3gppnetwork.org\",\"ausfInstanceId\":\"7c1d2e3f-2222-4bc1-b9da-47c9c5d14b01\"}") 200 "{\"authType\":\"EAP_TLS\",\"supi\":\"imsi-123450000000001\"}" (sender := anotherUdm) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiNeedsASuciAtTheUdm.watch : Watch supiNeedsASuciAtTheUdm where read := ausfMessages "33.501 14: SUPI for a SUPI"

/-- P0 of UPU-MAC-IAUSF is the list of the update as the UE parameters update transparent container of 24.501 9.11.3.53A holds it: what follows the octet 22 of this element, its first octet being the identifier. -/
abbrev updateDataAreThoseOfTheContainer : Rule (KeyDerivation "origin of the data of an update") where
  sources := [⟨"33.501", "A.19"⟩]
  strength := .must
  actors := ["AUSF", "UE"]
  applies x := x.product = "UPU-MAC-IAUSF" ∧ (∃ w ∈ ["AUSF", "UE"], x.hasRole w) ∧ (x.values.lookup "UE Parameters Update Data").isSome = true ∧ (x.values.lookup "UE parameters update transparent container").isSome = true
  demands x := x.values.lookup "UE Parameters Update Data" = (x.values.lookup "UE parameters update transparent container").map (·.drop 22)
  respected := { roles := ["AUSF"], product := "UPU-MAC-IAUSF", key := "KAUSF", values := [("UE Parameters Update Data", [0x12, 0, 1, 7]), ("UE parameters update transparent container", [0x73, 0, 23, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 9, 0x12, 0, 1, 7])] }
  broken := { roles := ["AUSF"], product := "UPU-MAC-IAUSF", key := "KAUSF", values := [("UE Parameters Update Data", [0, 9, 0x12, 0, 1, 7]), ("UE parameters update transparent container", [0x73, 0, 23, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 9, 0x12, 0, 1, 7])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateDataAreThoseOfTheContainer.watch : Watch updateDataAreThoseOfTheContainer where read := derivations "origin of the data of an update"

/-! ## The rules together -/

def repairSubject1 : Subject where
  title := "5G security: what the readings found missing: mobility, identity, N2, N3 and access that is not of 3GPP (33.501)"
  members := [⟨firstKsnTravelsOverXnC.watch⟩, ⟨usimKeepsToTheCasesOfTheNullScheme.watch⟩, ⟨unusedPairsStayWithoutANewOne.watch⟩, ⟨unvalidatedUeIsCheckedByTheOldAmf.watch⟩, ⟨otherAccessNodesSecureN2.watch⟩, ⟨otherAccessNodesSecureN3.watch⟩, ⟨otherAccessNodesUseDtlsWell.watch⟩, ⟨otherAccessNodesProtectTheirData.watch⟩, ⟨homeOperatorDecidesTheTrust.watch⟩, ⟨acceptWaitsForTheResponse.watch⟩, ⟨unansweredSessionFails.watch⟩]
  scenario := securityCourse 1 firstKsnTravelsOverXnC.respected ++
    securityCourse 2 usimKeepsToTheCasesOfTheNullScheme.respected ++
    securityCourse 3 unusedPairsStayWithoutANewOne.respected ++
    securityCourse 4 unvalidatedUeIsCheckedByTheOldAmf.respected ++
    securityCourse 5 otherAccessNodesSecureN2.respected ++
    securityCourse 6 otherAccessNodesSecureN3.respected ++
    securityCourse 7 otherAccessNodesUseDtlsWell.respected ++
    securityCourse 8 otherAccessNodesProtectTheirData.respected ++
    securityCourse 9 homeOperatorDecidesTheTrust.respected ++
    securityCourse 10 acceptWaitsForTheResponse.respected ++
    securityCourse 11 unansweredSessionFails.respected
  together := Or.inr (by decide +kernel)

def repairSubject2 : Subject where
  title := "5G security: what the readings found missing: access, emergency sessions and secondary authentication (33.501)"
  members := [⟨notificationWaitsForTheKey.watch⟩, ⟨nullSecurityNeedsTheWaiver.watch⟩, ⟨failedDeviceGetsNoMsk.watch⟩, ⟨failedDeviceGetsNoKausf.watch⟩, ⟨concealedIdentityIsLeftAlone.watch⟩, ⟨emergencyUeKnowsItsIntent.watch⟩, ⟨nullCommandNeedsAFailure.watch⟩, ⟨failedReauthenticationBringsNoSuccess.watch⟩, ⟨failureWaitsForTheUpf.watch⟩, ⟨outsideAfIsAuthenticatedByTls.watch⟩, ⟨nefCertificatesFollowTheProfile.watch⟩]
  scenario := securityCourse 1 notificationWaitsForTheKey.respected ++
    securityCourse 2 nullSecurityNeedsTheWaiver.respected ++
    securityCourse 3 failedDeviceGetsNoMsk.respected ++
    securityCourse 4 failedDeviceGetsNoKausf.respected ++
    securityCourse 5 concealedIdentityIsLeftAlone.respected ++
    securityCourse 6 emergencyUeKnowsItsIntent.respected ++
    securityCourse 7 nullCommandNeedsAFailure.respected ++
    securityCourse 8 failedReauthenticationBringsNoSuccess.respected ++
    securityCourse 9 failureWaitsForTheUpf.respected ++
    securityCourse 10 outsideAfIsAuthenticatedByTls.respected ++
    securityCourse 11 nefCertificatesFollowTheProfile.respected
  together := Or.inr (by decide +kernel)

def repairSubject3 : Subject where
  title := "5G security: what the readings found missing: exposure, management, services and slices (33.501)"
  members := [⟨nefInterfaceIsProtectedByTls.watch⟩, ⟨outsideManagementIsAuthenticatedByTls.watch⟩, ⟨outsideManagementIsProtectedByTls.watch⟩, ⟨outsideManagementCertificatesFollowTheProfile.watch⟩, ⟨failedAuthenticationClearsNothing.watch⟩, ⟨steeringCodesAreThoseOfTheAnnex.watch⟩, ⟨updateCodesAreThoseOfTheAnnex.watch⟩, ⟨sliceMethodHidesTheEapId.watch⟩, ⟨proxyMayBeInTheNssaaf.watch⟩, ⟨nsacfIsToldTheEvent.watch⟩, ⟨quotaTokenWaitsForTheChecks.watch⟩]
  scenario := securityCourse 1 nefInterfaceIsProtectedByTls.respected ++
    securityCourse 2 outsideManagementIsAuthenticatedByTls.respected ++
    securityCourse 3 outsideManagementIsProtectedByTls.respected ++
    securityCourse 4 outsideManagementCertificatesFollowTheProfile.respected ++
    securityCourse 5 failedAuthenticationClearsNothing.respected ++
    securityCourse 6 steeringCodesAreThoseOfTheAnnex.respected ++
    securityCourse 7 updateCodesAreThoseOfTheAnnex.respected ++
    securityCourse 8 sliceMethodHidesTheEapId.respected ++
    securityCourse 9 proxyMayBeInTheNssaaf.respected ++
    securityCourse 10 nsacfIsToldTheEvent.respected ++
    securityCourse 11 quotaTokenWaitsForTheChecks.respected
  together := Or.inr (by decide +kernel)

def repairSubject4 : Subject where
  title := "5G security: what the readings found missing: annexes, and the connections between networks (33.501)"
  members := [⟨ueIsToldOfTheTlsPrivacy.watch⟩, ⟨uniqueSchemesAreUsedWithCare.watch⟩, ⟨otherSecurityMayReplaceTls.watch⟩, ⟨protectedRequestGoesByPost.watch⟩, ⟨policiesMayBeExchanged.watch⟩, ⟨modificationPolicyIsAgreedBefore.watch⟩, ⟨intermediarySignaturesAreReadByTheProfile.watch⟩]
  scenario := securityCourse 1 ueIsToldOfTheTlsPrivacy.respected ++
    securityCourse 2 uniqueSchemesAreUsedWithCare.respected ++
    securityCourse 3 otherSecurityMayReplaceTls.respected ++
    securityCourse 4 protectedRequestGoesByPost.respected ++
    securityCourse 5 policiesMayBeExchanged.respected ++
    securityCourse 6 modificationPolicyIsAgreedBefore.respected ++
    securityCourse 7 intermediarySignaturesAreReadByTheProfile.respected
  together := Or.inr (by decide +kernel)

def repairMessagesSubject : Subject where
  title := "5G security: what the readings found missing: the messages of the AUSF and the UDM (33.501 14)"
  members := [⟨laterAnswerHasItsPacket.watch⟩, ⟨supiNeedsASuciAtTheUdm.watch⟩]
  scenario := ausfCourseOfMessage 1 laterAnswerHasItsPacket.respected ++
    ausfCourseOfMessage 2 supiNeedsASuciAtTheUdm.respected
  together := Or.inr (by decide +kernel)

def repairDerivationSubject : Subject where
  title := "5G security: where the data of an update come from (33.501 A.19)"
  members := [⟨updateDataAreThoseOfTheContainer.watch⟩]
  scenario := derivationCourse 1 updateDataAreThoseOfTheContainer.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
