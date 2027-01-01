import FiveG.Security.Events

/-! The two authentication procedures, EAP-AKA' (33.501 6.1.3.1) and 5G AKA (6.1.3.2), and what follows a failure (6.1.3.2.2, 6.1.3.3).
The occasions "asks the UE to authenticate", "sends an EAP-Success to the UE", "answers a challenge that its USIM accepted" and "has a challenge that its USIM refused" are also read in NAS messages (`toldByNas`). The derivations that the text places in Annex A are named by their clause, and not computed.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the home network in an authentication (33.501 6.1.3) -/

def vectorHasTheSeparationBitCases : List SecurityCase :=
  [{ who := ["UDM", "ARPF"], so := ["EAP-AKA' is used"], deeds := ["generates a vector with the separation bit set to 1"] },
   { who := ["UDM", "ARPF"], so := ["5G AKA is used"], deeds := ["generates a vector with the separation bit set to 1"] }]

/-- For both methods, the UDM/ARPF makes an authentication vector whose AMF field has its separation bit at 1. -/
abbrev vectorHasTheSeparationBit : Rule (SecurityStep "makes an authentication vector for the AUSF") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UDM", "ARPF"]
  applies x := x.inCase vectorHasTheSeparationBitCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("EAP-AKA' is used", true)], deed := "generates a vector with the separation bit set to 1", done := true }
  broken := { roles := ["UDM"], facts := [("EAP-AKA' is used", true)], deed := "generates a vector with the separation bit set to 1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vectorHasTheSeparationBit.watch : Watch vectorHasTheSeparationBit where read := onOccasion "makes an authentication vector for the AUSF" vectorHasTheSeparationBitCases

def eapVectorIsTransformedCases : List SecurityCase :=
  [{ who := ["UDM", "ARPF"], so := ["EAP-AKA' is used"], deeds := ["derives CK' and IK' as in A.3", "replaces CK and IK by CK' and IK'"] },
   { who := ["UDM"], so := ["EAP-AKA' is used"], deeds := ["sends RAND, AUTN, XRES, CK' and IK' to the AUSF that asked", "tells that the vector is for EAP-AKA'"] }]

/-- For EAP-AKA', the UDM/ARPF computes CK' and IK' as Annex A says, puts them in place of CK and IK, and sends the AUSF that asked RAND, AUTN, XRES, CK' and IK', saying that they are for EAP-AKA'. -/
abbrev eapVectorIsTransformed : Rule (SecurityStep "makes an authentication vector for the AUSF") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["UDM", "ARPF"]
  applies x := x.inCase eapVectorIsTransformedCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("EAP-AKA' is used", true)], deed := "derives CK' and IK' as in A.3", done := true }
  broken := { roles := ["UDM"], facts := [("EAP-AKA' is used", true)], deed := "derives CK' and IK' as in A.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapVectorIsTransformed.watch : Watch eapVectorIsTransformed where read := onOccasion "makes an authentication vector for the AUSF" eapVectorIsTransformedCases

def homeEnvironmentVectorIsMadeCases : List SecurityCase :=
  [{ who := ["UDM", "ARPF"], so := ["5G AKA is used"], deeds := ["creates a new 5G HE AV for the request", "derives KAUSF as in A.2", "calculates XRES* as in A.4"] },
   { who := ["UDM"], so := ["5G AKA is used"], deeds := ["sends RAND, AUTN, XRES* and KAUSF to the AUSF that asked", "tells that the vector is for 5G AKA"] }]

/-- For 5G AKA, the UDM/ARPF makes a new 5G HE AV at each request: it derives KAUSF and XRES* as Annex A says, and sends the AUSF RAND, AUTN, XRES* and KAUSF, saying that they are for 5G AKA. -/
abbrev homeEnvironmentVectorIsMade : Rule (SecurityStep "makes an authentication vector for the AUSF") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UDM", "ARPF"]
  applies x := x.inCase homeEnvironmentVectorIsMadeCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("5G AKA is used", true)], deed := "creates a new 5G HE AV for the request", done := true }
  broken := { roles := ["UDM"], facts := [("5G AKA is used", true)], deed := "creates a new 5G HE AV for the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeEnvironmentVectorIsMade.watch : Watch homeEnvironmentVectorIsMade where read := onOccasion "makes an authentication vector for the AUSF" homeEnvironmentVectorIsMadeCases

def udmGivesTheSupiCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the request has a SUCI"], deeds := ["gives the SUPI"] }]

/-- The UDM gives the SUPI with the vector when the AUSF asked with a SUCI. -/
abbrev udmGivesTheSupi : Rule (SecurityStep "makes an authentication vector for the AUSF") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmGivesTheSupiCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the request has a SUCI", true)], deed := "gives the SUPI", done := true }
  broken := { roles := ["UDM"], facts := [("the request has a SUCI", true)], deed := "gives the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmGivesTheSupi.watch : Watch udmGivesTheSupi where read := onOccasion "makes an authentication vector for the AUSF" udmGivesTheSupiCases

def udmTellsAkmaCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the subscriber has an AKMA subscription"], deeds := ["gives the AKMA indication", "gives the Routing Indicator"] }]

/-- For a subscriber with an AKMA subscription, the UDM adds the AKMA indication and the Routing Indicator. -/
abbrev udmTellsAkma : Rule (SecurityStep "makes an authentication vector for the AUSF") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmTellsAkmaCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the subscriber has an AKMA subscription", true)], deed := "gives the AKMA indication", done := true }
  broken := { roles := ["UDM"], facts := [("the subscriber has an AKMA subscription", true)], deed := "gives the AKMA indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmTellsAkma.watch : Watch udmTellsAkma where read := onOccasion "makes an authentication vector for the AUSF" udmTellsAkmaCases

def udmResynchronisesCases : List SecurityCase :=
  [{ who := ["UDM", "ARPF"], deeds := ["acts as the HE/AuC of 33.102 6.3.5", "sends a new authentication vector for the method of the user"] }]

/-- The UDM/ARPF does what 33.102 6.3.5 asks of the HE/AuC, and sends the AUSF a new vector, for the method that applies to the user. -/
abbrev udmResynchronises : Rule (SecurityStep "is told of a synchronisation failure by the AUSF") where
  sources := [⟨"33.501", "6.1.3.3.2"⟩]
  strength := .must
  actors := ["UDM", "ARPF"]
  applies x := x.inCase udmResynchronisesCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "acts as the HE/AuC of 33.102 6.3.5", done := true }
  broken := { roles := ["UDM"], deed := "acts as the HE/AuC of 33.102 6.3.5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmResynchronises.watch : Watch udmResynchronises where read := onOccasion "is told of a synchronisation failure by the AUSF" udmResynchronisesCases

def ausfSendsTheChallengeCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["EAP-AKA' is used"], deeds := ["sends the EAP-Request/AKA'-Challenge to the SEAF"] }]

/-- For EAP-AKA', the AUSF sends the SEAF the EAP-Request/AKA'-Challenge in its answer. -/
abbrev ausfSendsTheChallenge : Rule (SecurityStep "receives an authentication vector from the UDM") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfSendsTheChallengeCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true)], deed := "sends the EAP-Request/AKA'-Challenge to the SEAF", done := true }
  broken := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true)], deed := "sends the EAP-Request/AKA'-Challenge to the SEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfSendsTheChallenge.watch : Watch ausfSendsTheChallenge where read := onOccasion "receives an authentication vector from the UDM" ausfSendsTheChallengeCases

def ausfMakesTheServingVectorCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used"], deeds := ["stores XRES* temporarily with the SUCI or the SUPI", "computes HXRES* as in A.5", "derives KSEAF as in A.6", "sends RAND, AUTN and HXRES* to the SEAF"] }]

/-- For 5G AKA, the AUSF keeps XRES* for a time with the SUCI or the SUPI; it computes HXRES* and KSEAF as Annex A says and puts them in place of XRES* and KAUSF; it sends the SEAF RAND, AUTN and HXRES*. -/
abbrev ausfMakesTheServingVector : Rule (SecurityStep "receives an authentication vector from the UDM") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfMakesTheServingVectorCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true)], deed := "stores XRES* temporarily with the SUCI or the SUPI", done := true }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true)], deed := "stores XRES* temporarily with the SUCI or the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfMakesTheServingVector.watch : Watch ausfMakesTheServingVector where read := onOccasion "receives an authentication vector from the UDM" ausfMakesTheServingVectorCases

def ausfHoldsKseafBackCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used"], deeds := ["sends KSEAF to the SEAF", "sends XRES* to the SEAF", "sends KAUSF to the SEAF"] }]

/-- KSEAF, and XRES* and KAUSF that were replaced, are not in what the AUSF sends then. -/
abbrev ausfHoldsKseafBack : Rule (SecurityStep "receives an authentication vector from the UDM") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfHoldsKseafBackCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true)], deed := "sends KSEAF to the SEAF", done := false }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true)], deed := "sends KSEAF to the SEAF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfHoldsKseafBack.watch : Watch ausfHoldsKseafBack where read := onOccasion "receives an authentication vector from the UDM" ausfHoldsKseafBackCases

def notificationsMayBeExchangedCases : List SecurityCase :=
  [{ who := ["AUSF", "UE"], deeds := ["exchanges EAP-AKA' notifications"] }]

/-- The AUSF and the UE may exchange AKA'-Notification requests and responses through the SEAF. -/
abbrev notificationsMayBeExchanged : Rule (SecurityStep "runs EAP-AKA'") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .may
  actors := ["AUSF", "UE"]
  applies x := x.inCase notificationsMayBeExchangedCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "exchanges EAP-AKA' notifications", done := true }
  broken := { roles := ["AUSF"], deed := "exchanges EAP-AKA' notifications", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationsMayBeExchanged.watch : Watch notificationsMayBeExchanged where read := onOccasion "runs EAP-AKA'" notificationsMayBeExchangedCases

def ausfComparesTheResponsesCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["EAP-AKA' is used"], deeds := ["compares XRES and RES"] },
   { who := ["AUSF"], so := ["5G AKA is used"], deeds := ["compares RES* with the stored XRES*"] }]

/-- The AUSF compares what the UE answered with what it expects: RES with XRES for EAP-AKA', RES* with the XRES* that it stored for 5G AKA. -/
abbrev ausfComparesTheResponses : Rule (SecurityStep "receives the answer of the UE to the challenge") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfComparesTheResponsesCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true)], deed := "compares XRES and RES", done := true }
  broken := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true)], deed := "compares XRES and RES", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfComparesTheResponses.watch : Watch ausfComparesTheResponses where read := onOccasion "receives the answer of the UE to the challenge" ausfComparesTheResponsesCases

def ausfMayCheckExpiryCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used"], deeds := ["checks whether the 5G AV has expired"] },
   { who := ["AUSF"], so := ["5G AKA is used", "the 5G AV has expired"], deeds := ["considers the authentication unsuccessful"] }]

/-- The AUSF may look whether the 5G AV has expired, and may then consider the authentication unsuccessful for the home network. -/
abbrev ausfMayCheckExpiry : Rule (SecurityStep "receives the answer of the UE to the challenge") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.inCase ausfMayCheckExpiryCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true)], deed := "checks whether the 5G AV has expired", done := true }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true)], deed := "checks whether the 5G AV has expired", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfMayCheckExpiry.watch : Watch ausfMayCheckExpiry where read := onOccasion "receives the answer of the UE to the challenge" ausfMayCheckExpiryCases

def equalResponsesMeanSuccessCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used", "RES* equals the stored XRES*"], no := ["the 5G AV has expired"], deeds := ["considers the authentication successful"] }]

/-- RES* equals XRES* and the 5G AV has not expired: for the home network, the authentication is successful. -/
abbrev equalResponsesMeanSuccess : Rule (SecurityStep "receives the answer of the UE to the challenge") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase equalResponsesMeanSuccessCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("RES* equals the stored XRES*", true), ("the 5G AV has expired", false)], deed := "considers the authentication successful", done := true }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("RES* equals the stored XRES*", true), ("the 5G AV has expired", false)], deed := "considers the authentication successful", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equalResponsesMeanSuccess.watch : Watch equalResponsesMeanSuccess where read := onOccasion "receives the answer of the UE to the challenge" equalResponsesMeanSuccessCases

def equalResponsesMeanNoFailureCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used", "RES* equals the stored XRES*"], no := ["the 5G AV has expired"], deeds := ["considers the authentication unsuccessful"] }]

/-- It is not considered unsuccessful when RES* equals XRES* in time. -/
abbrev equalResponsesMeanNoFailure : Rule (SecurityStep "receives the answer of the UE to the challenge") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase equalResponsesMeanNoFailureCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("RES* equals the stored XRES*", true), ("the 5G AV has expired", false)], deed := "considers the authentication unsuccessful", done := false }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("RES* equals the stored XRES*", true), ("the 5G AV has expired", false)], deed := "considers the authentication unsuccessful", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equalResponsesMeanNoFailure.watch : Watch equalResponsesMeanNoFailure where read := onOccasion "receives the answer of the UE to the challenge" equalResponsesMeanNoFailureCases

def unequalResponsesMeanNoSuccessCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used"], no := ["RES* equals the stored XRES*"], deeds := ["considers the authentication successful"] },
   { who := ["AUSF"], so := ["EAP-AKA' is used"], no := ["XRES and RES are equal", "5G AKA is used"], deeds := ["considers the authentication successful", "sends an EAP-Success to the SEAF"] }]

/-- When the responses differ, the authentication is not successful: no success is considered, no EAP-Success is sent. -/
abbrev unequalResponsesMeanNoSuccess : Rule (SecurityStep "receives the answer of the UE to the challenge") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase unequalResponsesMeanNoSuccessCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("RES* equals the stored XRES*", false)], deed := "considers the authentication successful", done := false }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("RES* equals the stored XRES*", false)], deed := "considers the authentication successful", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unequalResponsesMeanNoSuccess.watch : Watch unequalResponsesMeanNoSuccess where read := onOccasion "receives the answer of the UE to the challenge" unequalResponsesMeanNoSuccessCases

def ausfReturnsAnErrorCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["EAP-AKA' is used"], no := ["XRES and RES are equal"], deeds := ["returns an error to the SEAF"] }]

/-- For EAP-AKA', when RES is not the one expected, the SEAF gets an error. -/
abbrev ausfReturnsAnError : Rule (SecurityStep "receives the answer of the UE to the challenge") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfReturnsAnErrorCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true), ("XRES and RES are equal", false)], deed := "returns an error to the SEAF", done := true }
  broken := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true), ("XRES and RES are equal", false)], deed := "returns an error to the SEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfReturnsAnError.watch : Watch ausfReturnsAnError where read := onOccasion "receives the answer of the UE to the challenge" ausfReturnsAnErrorCases

def ausfReportsToTheUdmCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["EAP-AKA' is used"], deeds := ["informs the UDM of the result"] },
   { who := ["AUSF"], so := ["5G AKA is used"], deeds := ["informs the UDM of the result"] }]

/-- The AUSF tells the UDM how the authentication ended. -/
abbrev ausfReportsToTheUdm : Rule (SecurityStep "receives the answer of the UE to the challenge") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfReportsToTheUdmCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true)], deed := "informs the UDM of the result", done := true }
  broken := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true)], deed := "informs the UDM of the result", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfReportsToTheUdm.watch : Watch ausfReportsToTheUdm where read := onOccasion "receives the answer of the UE to the challenge" ausfReportsToTheUdmCases

def ausfEndsEapCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["EAP-AKA' is used", "XRES and RES are equal"], deeds := ["derives EMSK from CK' and IK'", "takes the 256 most significant bits of EMSK as KAUSF", "derives KSEAF as in A.6", "sends an EAP-Success to the SEAF"] }]

/-- The right response has come, for EAP-AKA': the AUSF derives EMSK from CK' and IK', takes its 256 most significant bits as KAUSF, calculates KSEAF from it, and sends an EAP-Success to the SEAF. -/
abbrev ausfEndsEap : Rule (SecurityStep "receives the answer of the UE to the challenge") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfEndsEapCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true), ("XRES and RES are equal", true)], deed := "derives EMSK from CK' and IK'", done := true }
  broken := { roles := ["AUSF"], facts := [("EAP-AKA' is used", true), ("XRES and RES are equal", true)], deed := "derives EMSK from CK' and IK'", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfEndsEap.watch : Watch ausfEndsEap where read := onOccasion "receives the answer of the UE to the challenge" ausfEndsEapCases

def ausfTellsTheResultCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used"], deeds := ["tells the SEAF whether the authentication was successful"] }]

/-- For 5G AKA, the AUSF tells the SEAF whether the authentication succeeded for the home network. -/
abbrev ausfTellsTheResult : Rule (SecurityStep "answers the confirmation of an authentication") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfTellsTheResultCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true)], deed := "tells the SEAF whether the authentication was successful", done := true }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true)], deed := "tells the SEAF whether the authentication was successful", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfTellsTheResult.watch : Watch ausfTellsTheResult where read := onOccasion "answers the confirmation of an authentication" ausfTellsTheResultCases

def successGivesKseafCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the AUSF considers the authentication successful"], deeds := ["gives KSEAF to the SEAF"] },
   { who := ["AUSF"], so := ["the AUSF considers the authentication successful", "the serving network asked with a SUCI"], deeds := ["gives the SUPI to the SEAF"] }]

/-- After a success the answer of the AUSF holds KSEAF, and the SUPI too if the SEAF had asked with a SUCI. -/
abbrev successGivesKseaf : Rule (SecurityStep "answers the confirmation of an authentication") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase successGivesKseafCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the AUSF considers the authentication successful", true)], deed := "gives KSEAF to the SEAF", done := true }
  broken := { roles := ["AUSF"], facts := [("the AUSF considers the authentication successful", true)], deed := "gives KSEAF to the SEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successGivesKseaf.watch : Watch successGivesKseaf where read := onOccasion "answers the confirmation of an authentication" successGivesKseafCases

def failureGivesNoKseafCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the AUSF considers the authentication successful"], deeds := ["gives KSEAF to the SEAF"] },
   { who := ["AUSF"], so := ["the serving network asked with a SUCI"], no := ["the AUSF considers the authentication successful"], deeds := ["gives the SUPI to the SEAF"] }]

/-- Without success, KSEAF is not given, nor the SUPI of a UE that the SEAF knows by its SUCI. -/
abbrev failureGivesNoKseaf : Rule (SecurityStep "answers the confirmation of an authentication") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase failureGivesNoKseafCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the AUSF considers the authentication successful", false)], deed := "gives KSEAF to the SEAF", done := false }
  broken := { roles := ["AUSF"], facts := [("the AUSF considers the authentication successful", false)], deed := "gives KSEAF to the SEAF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureGivesNoKseaf.watch : Watch failureGivesNoKseaf where read := onOccasion "answers the confirmation of an authentication" failureGivesNoKseafCases

def ausfPassesResynchronisationCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends the UDM an authentication request with RAND and AUTS", "runs a new authentication with the new vector"] }]

/-- The AUSF asks the UDM/ARPF again, with the RAND that was sent to the UE and the AUTS that the SEAF received; with the new vector, it runs a new authentication with the UE, for the method that applies to the user. -/
abbrev ausfPassesResynchronisation : Rule (SecurityStep "is told of a synchronisation failure by the SEAF") where
  sources := [⟨"33.501", "6.1.3.3.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfPassesResynchronisationCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends the UDM an authentication request with RAND and AUTS", done := true }
  broken := { roles := ["AUSF"], deed := "sends the UDM an authentication request with RAND and AUTS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfPassesResynchronisation.watch : Watch ausfPassesResynchronisation where read := onOccasion "is told of a synchronisation failure by the SEAF" ausfPassesResynchronisationCases

/-! ## the serving network in an authentication (33.501 6.1.3) -/

def challengeIsCompleteCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used"], deeds := ["gives the ngKSI", "gives the ABBA parameter"] },
   { who := ["SEAF"], so := ["an EAP method is used"], deeds := ["gives the ngKSI", "gives the ABBA parameter"] }]

/-- The AUTHENTICATION REQUEST holds the ngKSI and the ABBA parameter, with an EAP message as with 5G AKA. -/
abbrev challengeIsComplete : Rule (SecurityStep "asks the UE to authenticate") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase challengeIsCompleteCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true)], deed := "gives the ngKSI", done := true }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true)], deed := "gives the ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def challengeIsComplete.watch : Watch challengeIsComplete where read := onOccasion "asks the UE to authenticate" challengeIsCompleteCases

def challengeGivesRandAndAutnCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used"], deeds := ["gives RAND and AUTN"] }]

/-- For 5G AKA, the AUTHENTICATION REQUEST holds RAND and AUTN. -/
abbrev challengeGivesRandAndAutn : Rule (SecurityStep "asks the UE to authenticate") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase challengeGivesRandAndAutnCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true)], deed := "gives RAND and AUTN", done := true }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true)], deed := "gives RAND and AUTN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def challengeGivesRandAndAutn.watch : Watch challengeGivesRandAndAutn where read := onOccasion "asks the UE to authenticate" challengeGivesRandAndAutnCases

def abbaIsZeroCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used"], deeds := ["sets the ABBA parameter to 0x0000"] },
   { who := ["SEAF"], so := ["an EAP method is used"], deeds := ["sets the ABBA parameter to 0x0000"] }]

/-- The ABBA parameter is 0x0000, two octets. -/
abbrev abbaIsZero : Rule (SecurityStep "asks the UE to authenticate") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩, ⟨"33.501", "A.7.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase abbaIsZeroCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true)], deed := "sets the ABBA parameter to 0x0000", done := true }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true)], deed := "sets the ABBA parameter to 0x0000", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abbaIsZero.watch : Watch abbaIsZero where read := onOccasion "asks the UE to authenticate" abbaIsZeroCases

def eapSuccessIsCompleteCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["gives the ngKSI", "gives the ABBA parameter", "sets the ABBA parameter to 0x0000"] }]

/-- The NAS message that carries the EAP-Success holds the ngKSI and the ABBA parameter, which is 0x0000. -/
abbrev eapSuccessIsComplete : Rule (SecurityStep "sends an EAP-Success to the UE") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "A.7.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase eapSuccessIsCompleteCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "gives the ngKSI", done := true }
  broken := { roles := ["SEAF"], deed := "gives the ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapSuccessIsComplete.watch : Watch eapSuccessIsComplete where read := onOccasion "sends an EAP-Success to the UE" eapSuccessIsCompleteCases

def eapIsPassedUnchangedCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["forwards the EAP message unchanged"] }]

/-- The SEAF passes each EAP message on as it is: the challenge and the EAP-Success to the UE in a NAS message, the response to the AUSF in an authentication request, notifications both ways. -/
abbrev eapIsPassedUnchanged : Rule (SecurityStep "receives an EAP message to pass on between the AUSF and the UE") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase eapIsPassedUnchangedCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "forwards the EAP message unchanged", done := true }
  broken := { roles := ["SEAF"], deed := "forwards the EAP message unchanged", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapIsPassedUnchanged.watch : Watch eapIsPassedUnchanged where read := onOccasion "receives an EAP message to pass on between the AUSF and the UE" eapIsPassedUnchangedCases

def eapParametersAreKeptCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["changes the ngKSI", "changes the ABBA parameter"] }]

/-- During one EAP authentication, the SEAF changes neither the ngKSI nor the ABBA parameter that it sent. -/
abbrev eapParametersAreKept : Rule (SecurityStep "sends the UE a further EAP message of one authentication") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase eapParametersAreKeptCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], deed := "changes the ngKSI", done := false }
  broken := { roles := ["SEAF"], deed := "changes the ngKSI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapParametersAreKept.watch : Watch eapParametersAreKept where read := onOccasion "sends the UE a further EAP message of one authentication" eapParametersAreKeptCases

def seafChecksTheResponseCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["computes HRES* as in A.5", "compares HRES* and HXRES*"] },
   { who := ["SEAF"], so := ["HRES* and HXRES* are equal"], deeds := ["considers the authentication successful"] },
   { who := ["SEAF"], no := ["HRES* and HXRES* are equal"], deeds := ["considers the authentication unsuccessful"] }]

/-- The SEAF computes HRES* from RES* as Annex A says and compares it with HXRES*; equal, the authentication is successful for the serving network, and otherwise it is not. -/
abbrev seafChecksTheResponse : Rule (SecurityStep "receives RES* from the UE") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩, ⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafChecksTheResponseCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "computes HRES* as in A.5", done := true }
  broken := { roles := ["SEAF"], deed := "computes HRES* as in A.5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafChecksTheResponse.watch : Watch seafChecksTheResponse where read := onOccasion "receives RES* from the UE" seafChecksTheResponseCases

def seafDoesNotMistakeTheResponseCases : List SecurityCase :=
  [{ who := ["SEAF"], no := ["HRES* and HXRES* are equal"], deeds := ["considers the authentication successful"] },
   { who := ["SEAF"], so := ["HRES* and HXRES* are equal"], deeds := ["considers the authentication unsuccessful"] }]

/-- The SEAF sees no success when the two differ, and no failure when they are equal. -/
abbrev seafDoesNotMistakeTheResponse : Rule (SecurityStep "receives RES* from the UE") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩, ⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafDoesNotMistakeTheResponseCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("HRES* and HXRES* are equal", false)], deed := "considers the authentication successful", done := false }
  broken := { roles := ["SEAF"], facts := [("HRES* and HXRES* are equal", false)], deed := "considers the authentication successful", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafDoesNotMistakeTheResponse.watch : Watch seafDoesNotMistakeTheResponse where read := onOccasion "receives RES* from the UE" seafDoesNotMistakeTheResponseCases

def seafForwardsTheResponseCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["sends RES* to the AUSF as received"] }]

/-- Whatever its own comparison gave, the SEAF sends RES* to the AUSF as the UE gave it. -/
abbrev seafForwardsTheResponse : Rule (SecurityStep "receives RES* from the UE") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩, ⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafForwardsTheResponseCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "sends RES* to the AUSF as received", done := true }
  broken := { roles := ["SEAF"], deed := "sends RES* to the AUSF as received", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafForwardsTheResponse.watch : Watch seafForwardsTheResponse where read := onOccasion "receives RES* from the UE" seafForwardsTheResponseCases

def silentUeIsAFailureCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["RES* never comes"], deeds := ["considers the authentication failed", "indicates a failure to the AUSF"] }]

/-- When the UE is not reached and RES* never comes, the SEAF considers the authentication failed, and tells the AUSF of a failure. -/
abbrev silentUeIsAFailure : Rule (SecurityStep "waits for the RES* of a UE") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase silentUeIsAFailureCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("RES* never comes", true)], deed := "considers the authentication failed", done := true }
  broken := { roles := ["SEAF"], facts := [("RES* never comes", true)], deed := "considers the authentication failed", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silentUeIsAFailure.watch : Watch silentUeIsAFailure where read := onOccasion "waits for the RES* of a UE" silentUeIsAFailureCases

def seafMakesKamfCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used", "the AUSF indicates success", "HRES* and HXRES* are equal"], deeds := ["takes the received key as KSEAF", "derives KAMF from KSEAF, the ABBA parameter and the SUPI", "gives the ngKSI and KAMF to the AMF"] },
   { who := ["SEAF"], so := ["EAP-AKA' is used", "the AUSF indicates success"], deeds := ["takes the received key as KSEAF", "derives KAMF from KSEAF, the ABBA parameter and the SUPI", "gives the ngKSI and KAMF to the AMF"] }]

/-- After a success, the key that the AUSF gave is the anchor key KSEAF; the SEAF derives KAMF from it, the ABBA parameter and the SUPI as Annex A says, and gives the AMF the ngKSI and KAMF. -/
abbrev seafMakesKamf : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafMakesKamfCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the AUSF indicates success", true), ("HRES* and HXRES* are equal", true)], deed := "takes the received key as KSEAF", done := true }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the AUSF indicates success", true), ("HRES* and HXRES* are equal", true)], deed := "takes the received key as KSEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafMakesKamf.watch : Watch seafMakesKamf where read := onOccasion "receives the result of an authentication from the AUSF" seafMakesKamfCases

def failureGivesNoKamfCases : List SecurityCase :=
  [{ who := ["SEAF"], no := ["the AUSF indicates success"], deeds := ["gives the ngKSI and KAMF to the AMF"] },
   { who := ["SEAF"], so := ["5G AKA is used"], no := ["HRES* and HXRES* are equal", "EAP-AKA' is used"], deeds := ["gives the ngKSI and KAMF to the AMF"] }]

/-- Without success for the AUSF, or for the SEAF, no KAMF is given to the AMF. -/
abbrev failureGivesNoKamf : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase failureGivesNoKamfCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("the AUSF indicates success", false)], deed := "gives the ngKSI and KAMF to the AMF", done := false }
  broken := { roles := ["SEAF"], facts := [("the AUSF indicates success", false)], deed := "gives the ngKSI and KAMF to the AMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureGivesNoKamf.watch : Watch failureGivesNoKamf where read := onOccasion "receives the result of an authentication from the AUSF" failureGivesNoKamfCases

def securityModeFollowsSuccessCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["5G AKA is used", "the AUSF indicates success", "HRES* and HXRES* are equal"], deeds := ["starts the NAS security mode command procedure"] }]

/-- After a 5G AKA that the AUSF finds successful, the AMF starts the NAS security mode command procedure with the UE, which takes the new partial native context into use. -/
abbrev securityModeFollowsSuccess : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.1.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase securityModeFollowsSuccessCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("5G AKA is used", true), ("the AUSF indicates success", true), ("HRES* and HXRES* are equal", true)], deed := "starts the NAS security mode command procedure", done := true }
  broken := { roles := ["AMF"], facts := [("5G AKA is used", true), ("the AUSF indicates success", true), ("HRES* and HXRES* are equal", true)], deed := "starts the NAS security mode command procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityModeFollowsSuccess.watch : Watch securityModeFollowsSuccess where read := onOccasion "receives the result of an authentication from the AUSF" securityModeFollowsSuccessCases

def kamfWaitsForTheSupiCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used"], no := ["the AUSF gave KSEAF and the SUPI"], deeds := ["gives the ngKSI and KAMF to the AMF"] }]

/-- For a UE that is known by its SUCI, the SEAF gives no ngKSI and KAMF to the AMF before the AUSF gave it KSEAF and the SUPI. -/
abbrev kamfWaitsForTheSupi : Rule (SecurityStep "works with a UE that gave a SUCI") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase kamfWaitsForTheSupiCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the AUSF gave KSEAF and the SUPI", false)], deed := "gives the ngKSI and KAMF to the AMF", done := false }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the AUSF gave KSEAF and the SUPI", false)], deed := "gives the ngKSI and KAMF to the AMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kamfWaitsForTheSupi.watch : Watch kamfWaitsForTheSupi where read := onOccasion "works with a UE that gave a SUCI" kamfWaitsForTheSupiCases

def noServiceBeforeTheSupiCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["5G AKA is used"], no := ["the AUSF gave KSEAF and the SUPI"], deeds := ["provides communication services to the UE"] }]

/-- Until the serving network knows the SUPI, the UE gets no communication service. -/
abbrev noServiceBeforeTheSupi : Rule (SecurityStep "works with a UE that gave a SUCI") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noServiceBeforeTheSupiCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("5G AKA is used", true), ("the AUSF gave KSEAF and the SUPI", false)], deed := "provides communication services to the UE", done := false }
  broken := { roles := ["AMF"], facts := [("5G AKA is used", true), ("the AUSF gave KSEAF and the SUPI", false)], deed := "provides communication services to the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServiceBeforeTheSupi.watch : Watch noServiceBeforeTheSupi where read := onOccasion "works with a UE that gave a SUCI" noServiceBeforeTheSupiCases

def failureIsAnsweredCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used", "the UE used its SUCI in the initial NAS message"], no := ["the AUSF indicates success"], deeds := ["sends an AUTHENTICATION REJECT"] },
   { who := ["SEAF"], so := ["5G AKA is used", "the UE used its SUCI in the initial NAS message"], no := ["HRES* and HXRES* are equal"], deeds := ["sends an AUTHENTICATION REJECT"] },
   { who := ["SEAF"], so := ["5G AKA is used", "the UE used its 5G-GUTI in the initial NAS message"], no := ["the AUSF indicates success"], deeds := ["starts an identification procedure"] },
   { who := ["SEAF"], so := ["5G AKA is used", "the UE used its 5G-GUTI in the initial NAS message"], no := ["HRES* and HXRES* are equal"], deeds := ["starts an identification procedure"] }]

/-- When RES* was found wrong by the AUSF or by the SEAF, a UE that had named itself with its SUCI gets an AUTHENTICATION REJECT; one that had used its 5G-GUTI is asked for its SUCI with an identification procedure. -/
abbrev failureIsAnswered : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase failureIsAnsweredCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the UE used its SUCI in the initial NAS message", true), ("the AUSF indicates success", false)], deed := "sends an AUTHENTICATION REJECT", done := true }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the UE used its SUCI in the initial NAS message", true), ("the AUSF indicates success", false)], deed := "sends an AUTHENTICATION REJECT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIsAnswered.watch : Watch failureIsAnswered where read := onOccasion "receives the result of an authentication from the AUSF" failureIsAnsweredCases

def rejectionNeedsAFailureCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used", "the AUSF indicates success", "HRES* and HXRES* are equal"], deeds := ["sends an AUTHENTICATION REJECT", "starts an identification procedure"] }]

/-- Neither of these follows an authentication that succeeded on both sides. -/
abbrev rejectionNeedsAFailure : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase rejectionNeedsAFailureCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the AUSF indicates success", true), ("HRES* and HXRES* are equal", true)], deed := "sends an AUTHENTICATION REJECT", done := false }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the AUSF indicates success", true), ("HRES* and HXRES* are equal", true)], deed := "sends an AUTHENTICATION REJECT", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectionNeedsAFailure.watch : Watch rejectionNeedsAFailure where read := onOccasion "receives the result of an authentication from the AUSF" rejectionNeedsAFailureCases

def anotherAttemptMayFollowCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["5G AKA is used", "the UE used its 5G-GUTI in the initial NAS message"], no := ["the AUSF indicates success"], deeds := ["starts another authentication after the identification"] },
   { who := ["SEAF"], so := ["5G AKA is used", "the UE used its 5G-GUTI in the initial NAS message"], no := ["HRES* and HXRES* are equal"], deeds := ["starts another authentication after the identification"] }]

/-- After this identification, the SEAF may try another authentication. -/
abbrev anotherAttemptMayFollow : Rule (SecurityStep "receives the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.2.2"⟩]
  strength := .may
  actors := ["SEAF", "AMF"]
  applies x := x.inCase anotherAttemptMayFollowCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the UE used its 5G-GUTI in the initial NAS message", true), ("the AUSF indicates success", false)], deed := "starts another authentication after the identification", done := true }
  broken := { roles := ["SEAF"], facts := [("5G AKA is used", true), ("the UE used its 5G-GUTI in the initial NAS message", true), ("the AUSF indicates success", false)], deed := "starts another authentication after the identification", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anotherAttemptMayFollow.watch : Watch anotherAttemptMayFollow where read := onOccasion "receives the result of an authentication from the AUSF" anotherAttemptMayFollowCases

def missingResultIsAnsweredCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["the AUSF does not answer"], deeds := ["rejects the authentication or starts an identification procedure"] }]

/-- When the answer of the AUSF does not come, the SEAF rejects the authentication, or starts an identification procedure with the UE. -/
abbrev missingResultIsAnswered : Rule (SecurityStep "waits for the result of an authentication from the AUSF") where
  sources := [⟨"33.501", "6.1.3.2.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase missingResultIsAnsweredCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("the AUSF does not answer", true)], deed := "rejects the authentication or starts an identification procedure", done := true }
  broken := { roles := ["SEAF"], facts := [("the AUSF does not answer", true)], deed := "rejects the authentication or starts an identification procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingResultIsAnswered.watch : Watch missingResultIsAnswered where read := onOccasion "waits for the result of an authentication from the AUSF" missingResultIsAnsweredCases

def failureMayBringANewAuthenticationCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it answers an authentication request that is pending"], no := ["it tells of a synchronisation failure"], deeds := ["starts a new authentication"] }]

/-- After an AUTHENTICATION FAILURE for a reason other than synchronisation, the AMF/SEAF may start a new authentication. -/
abbrev failureMayBringANewAuthentication : Rule (SecurityStep "receives an authentication failure from the UE") where
  sources := [⟨"33.501", "6.1.3.3.1"⟩]
  strength := .may
  actors := ["SEAF", "AMF"]
  applies x := x.inCase failureMayBringANewAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("it answers an authentication request that is pending", true), ("it tells of a synchronisation failure", false)], deed := "starts a new authentication", done := true }
  broken := { roles := ["SEAF"], facts := [("it answers an authentication request that is pending", true), ("it tells of a synchronisation failure", false)], deed := "starts a new authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureMayBringANewAuthentication.watch : Watch failureMayBringANewAuthentication where read := onOccasion "receives an authentication failure from the UE" failureMayBringANewAuthenticationCases

def synchronisationFailureGoesToTheAusfCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it tells of a synchronisation failure", "it answers an authentication request that is pending"], deeds := ["sends the AUSF a synchronisation failure indication", "gives the RAND of the preceding request", "gives the received AUTS"] }]

/-- After a synchronisation failure, the SEAF tells the AUSF of it, with the RAND that it had sent the UE and the AUTS that the UE gave. -/
abbrev synchronisationFailureGoesToTheAusf : Rule (SecurityStep "receives an authentication failure from the UE") where
  sources := [⟨"33.501", "6.1.3.3.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase synchronisationFailureGoesToTheAusfCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("it tells of a synchronisation failure", true), ("it answers an authentication request that is pending", true)], deed := "sends the AUSF a synchronisation failure indication", done := true }
  broken := { roles := ["SEAF"], facts := [("it tells of a synchronisation failure", true), ("it answers an authentication request that is pending", true)], deed := "sends the AUSF a synchronisation failure indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def synchronisationFailureGoesToTheAusf.watch : Watch synchronisationFailureGoesToTheAusf where read := onOccasion "receives an authentication failure from the UE" synchronisationFailureGoesToTheAusfCases

def unsolicitedFailureIsIgnoredCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["it tells of a synchronisation failure"], no := ["it answers an authentication request that is pending"], deeds := ["sends the AUSF a synchronisation failure indication", "starts a new authentication"] }]

/-- A synchronisation failure that answers no request moves the SEAF to nothing. -/
abbrev unsolicitedFailureIsIgnored : Rule (SecurityStep "receives an authentication failure from the UE") where
  sources := [⟨"33.501", "6.1.3.3.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase unsolicitedFailureIsIgnoredCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("it tells of a synchronisation failure", true), ("it answers an authentication request that is pending", false)], deed := "sends the AUSF a synchronisation failure indication", done := false }
  broken := { roles := ["SEAF"], facts := [("it tells of a synchronisation failure", true), ("it answers an authentication request that is pending", false)], deed := "sends the AUSF a synchronisation failure indication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsolicitedFailureIsIgnored.watch : Watch unsolicitedFailureIsIgnored where read := onOccasion "receives an authentication failure from the UE" unsolicitedFailureIsIgnoredCases

def seafWaitsForTheNewVectorCases : List SecurityCase :=
  [{ who := ["SEAF"], no := ["the AUSF answered", "the wait for the AUSF timed out"], deeds := ["sends a new authentication request to the UE"] }]

/-- The SEAF sends the UE no new authentication request before the AUSF answered, or was waited for long enough. -/
abbrev seafWaitsForTheNewVector : Rule (SecurityStep "has told the AUSF of a synchronisation failure") where
  sources := [⟨"33.501", "6.1.3.3.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase seafWaitsForTheNewVectorCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], facts := [("the AUSF answered", false), ("the wait for the AUSF timed out", false)], deed := "sends a new authentication request to the UE", done := false }
  broken := { roles := ["SEAF"], facts := [("the AUSF answered", false), ("the wait for the AUSF timed out", false)], deed := "sends a new authentication request to the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seafWaitsForTheNewVector.watch : Watch seafWaitsForTheNewVector where read := onOccasion "has told the AUSF of a synchronisation failure" seafWaitsForTheNewVectorCases

/-! ## the UE in an authentication (33.501 6.1.3) -/

def meAsksTheUsimCases : List SecurityCase :=
  [{ who := ["ME"], so := ["EAP-AKA' is used"], deeds := ["gives RAND and AUTN to the USIM"] },
   { who := ["ME"], so := ["5G AKA is used"], deeds := ["gives RAND and AUTN to the USIM", "checks that the separation bit of AUTN is 1"] }]

/-- For both methods, the ME gives RAND and AUTN to the USIM, and checks that the separation bit, bit 0 of the AMF field of AUTN, is 1. -/
abbrev meAsksTheUsim : Rule (SecurityStep "receives RAND and AUTN") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meAsksTheUsimCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("EAP-AKA' is used", true)], deed := "gives RAND and AUTN to the USIM", done := true }
  broken := { roles := ["ME"], facts := [("EAP-AKA' is used", true)], deed := "gives RAND and AUTN to the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meAsksTheUsim.watch : Watch meAsksTheUsim where read := onOccasion "receives RAND and AUTN" meAsksTheUsimCases

def usimAnswersTheMeCases : List SecurityCase :=
  [{ who := ["USIM"], deeds := ["checks whether AUTN can be accepted as in 33.102"] },
   { who := ["USIM"], so := ["AUTN can be accepted"], deeds := ["computes RES", "returns RES, CK and IK to the ME"] }]

/-- The USIM checks whether the challenge is fresh, by AUTN as 33.102 says. If it accepts AUTN, it computes RES, and returns RES, CK and IK to the ME. -/
abbrev usimAnswersTheMe : Rule (SecurityStep "is given RAND and AUTN by the ME") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase usimAnswersTheMeCases
  demands x := x.done = true
  respected := { roles := ["USIM"], deed := "checks whether AUTN can be accepted as in 33.102", done := true }
  broken := { roles := ["USIM"], deed := "checks whether AUTN can be accepted as in 33.102", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimAnswersTheMe.watch : Watch usimAnswersTheMe where read := onOccasion "is given RAND and AUTN by the ME" usimAnswersTheMeCases

def usimGivesNothingOnFailureCases : List SecurityCase :=
  [{ who := ["USIM"], no := ["AUTN can be accepted"], deeds := ["returns RES, CK and IK to the ME"] }]

/-- If it does not accept AUTN, it gives the ME neither RES nor keys. -/
abbrev usimGivesNothingOnFailure : Rule (SecurityStep "is given RAND and AUTN by the ME") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase usimGivesNothingOnFailureCases
  demands x := x.done = false
  respected := { roles := ["USIM"], facts := [("AUTN can be accepted", false)], deed := "returns RES, CK and IK to the ME", done := false }
  broken := { roles := ["USIM"], facts := [("AUTN can be accepted", false)], deed := "returns RES, CK and IK to the ME", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimGivesNothingOnFailure.watch : Watch usimGivesNothingOnFailure where read := onOccasion "is given RAND and AUTN by the ME" usimGivesNothingOnFailureCases

def usimTellsTheFailureCases : List SecurityCase :=
  [{ who := ["USIM"], no := ["AUTN can be accepted"], deeds := ["tells the ME the reason of the failure"] },
   { who := ["USIM"], so := ["it is a synchronisation failure"], no := ["AUTN can be accepted"], deeds := ["gives AUTS to the ME"] }]

/-- If it does not accept AUTN, it tells the ME why; for a synchronisation failure, it gives AUTS. -/
abbrev usimTellsTheFailure : Rule (SecurityStep "is given RAND and AUTN by the ME") where
  sources := [⟨"33.501", "6.1.3.3.1"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase usimTellsTheFailureCases
  demands x := x.done = true
  respected := { roles := ["USIM"], facts := [("AUTN can be accepted", false)], deed := "tells the ME the reason of the failure", done := true }
  broken := { roles := ["USIM"], facts := [("AUTN can be accepted", false)], deed := "tells the ME the reason of the failure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimTellsTheFailure.watch : Watch usimTellsTheFailure where read := onOccasion "is given RAND and AUTN by the ME" usimTellsTheFailureCases

def meDerivesAfterTheChallengeCases : List SecurityCase :=
  [{ who := ["ME"], so := ["5G AKA is used"], deeds := ["computes RES* as in A.4", "calculates KAUSF as in A.2", "calculates KSEAF as in A.6"] },
   { who := ["ME"], so := ["EAP-AKA' is used"], deeds := ["derives CK' and IK' as in A.3"] }]

/-- For 5G AKA, the ME computes RES* from RES, KAUSF from CK and IK, and KSEAF from KAUSF; for EAP-AKA', it derives CK' and IK'; each as Annex A says. -/
abbrev meDerivesAfterTheChallenge : Rule (SecurityStep "receives RES, CK and IK from the USIM") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meDerivesAfterTheChallengeCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("5G AKA is used", true)], deed := "computes RES* as in A.4", done := true }
  broken := { roles := ["ME"], facts := [("5G AKA is used", true)], deed := "computes RES* as in A.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meDerivesAfterTheChallenge.watch : Watch meDerivesAfterTheChallenge where read := onOccasion "receives RES, CK and IK from the USIM" meDerivesAfterTheChallengeCases

def gprsKeyIsIgnoredCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM gave a GPRS Kc"], deeds := ["uses the GPRS Kc", "stores the GPRS Kc"] }]

/-- If the USIM gives a GPRS Kc besides, the ME ignores it, and stores it neither on the USIM nor in the ME. -/
abbrev gprsKeyIsIgnored : Rule (SecurityStep "receives RES, CK and IK from the USIM") where
  sources := [⟨"33.501", "6.1.3.1"⟩, ⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase gprsKeyIsIgnoredCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the USIM gave a GPRS Kc", true)], deed := "uses the GPRS Kc", done := false }
  broken := { roles := ["ME"], facts := [("the USIM gave a GPRS Kc", true)], deed := "uses the GPRS Kc", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gprsKeyIsIgnored.watch : Watch gprsKeyIsIgnored where read := onOccasion "receives RES, CK and IK from the USIM" gprsKeyIsIgnoredCases

def ueReturnsResStarCases : List SecurityCase :=
  [{ who := ["UE"], so := ["5G AKA is used"], deeds := ["returns RES* to the SEAF in an Authentication Response"] }]

/-- For 5G AKA, the UE returns RES* in an AUTHENTICATION RESPONSE. -/
abbrev ueReturnsResStar : Rule (SecurityStep "answers a challenge that its USIM accepted") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueReturnsResStarCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("5G AKA is used", true)], deed := "returns RES* to the SEAF in an Authentication Response", done := true }
  broken := { roles := ["UE"], facts := [("5G AKA is used", true)], deed := "returns RES* to the SEAF in an Authentication Response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReturnsResStar.watch : Watch ueReturnsResStar where read := onOccasion "answers a challenge that its USIM accepted" ueReturnsResStarCases

def ueReturnsTheEapResponseCases : List SecurityCase :=
  [{ who := ["UE"], so := ["EAP-AKA' is used"], deeds := ["sends the EAP-Response/AKA'-Challenge to the SEAF in a NAS message"] }]

/-- For EAP-AKA', the UE sends the EAP-Response/AKA'-Challenge to the SEAF in a NAS message. -/
abbrev ueReturnsTheEapResponse : Rule (SecurityStep "answers a challenge that its USIM accepted") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueReturnsTheEapResponseCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("EAP-AKA' is used", true)], deed := "sends the EAP-Response/AKA'-Challenge to the SEAF in a NAS message", done := true }
  broken := { roles := ["UE"], facts := [("EAP-AKA' is used", true)], deed := "sends the EAP-Response/AKA'-Challenge to the SEAF in a NAS message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReturnsTheEapResponse.watch : Watch ueReturnsTheEapResponse where read := onOccasion "answers a challenge that its USIM accepted" ueReturnsTheEapResponseCases

def meTellsTheFailureCases : List SecurityCase :=
  [{ who := ["ME"], so := ["5G AKA is used"], deeds := ["sends an Authentication Failure with the cause"] },
   { who := ["ME"], so := ["5G AKA is used", "it is a synchronisation failure"], deeds := ["gives AUTS in the Authentication Failure"] }]

/-- For 5G AKA, the ME answers with an AUTHENTICATION FAILURE whose cause tells the reason; after a synchronisation failure, it adds the AUTS that the USIM gave. -/
abbrev meTellsTheFailure : Rule (SecurityStep "has a challenge that its USIM refused") where
  sources := [⟨"33.501", "6.1.3.3.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meTellsTheFailureCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("5G AKA is used", true)], deed := "sends an Authentication Failure with the cause", done := true }
  broken := { roles := ["ME"], facts := [("5G AKA is used", true)], deed := "sends an Authentication Failure with the cause", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meTellsTheFailure.watch : Watch meTellsTheFailure where read := onOccasion "has a challenge that its USIM refused" meTellsTheFailureCases

def meFollowsEapOnFailureCases : List SecurityCase :=
  [{ who := ["ME"], so := ["EAP-AKA' is used"], deeds := ["proceeds as in RFC 4187 and RFC 5448"] }]

/-- For EAP-AKA', the ME does what RFC 4187 and RFC 5448 say. -/
abbrev meFollowsEapOnFailure : Rule (SecurityStep "has a challenge that its USIM refused") where
  sources := [⟨"33.501", "6.1.3.3.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meFollowsEapOnFailureCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("EAP-AKA' is used", true)], deed := "proceeds as in RFC 4187 and RFC 5448", done := true }
  broken := { roles := ["ME"], facts := [("EAP-AKA' is used", true)], deed := "proceeds as in RFC 4187 and RFC 5448", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meFollowsEapOnFailure.watch : Watch meFollowsEapOnFailure where read := onOccasion "has a challenge that its USIM refused" meFollowsEapOnFailureCases

def ueDerivesOnEapSuccessCases : List SecurityCase :=
  [{ who := ["UE"], so := ["EAP-AKA' is used"], deeds := ["derives EMSK from CK' and IK'", "derives KAMF from KSEAF, the ABBA parameter and the SUPI"] },
   { who := ["ME"], so := ["EAP-AKA' is used"], deeds := ["takes the 256 most significant bits of EMSK as KAUSF", "derives KSEAF as in A.6"] }]

/-- When the EAP-Success comes, the UE derives EMSK from CK' and IK'; its ME takes the 256 most significant bits as KAUSF and calculates KSEAF as the AUSF does; the UE derives KAMF from KSEAF, the ABBA parameter and the SUPI. -/
abbrev ueDerivesOnEapSuccess : Rule (SecurityStep "receives an EAP-Success") where
  sources := [⟨"33.501", "6.1.3.1"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase ueDerivesOnEapSuccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("EAP-AKA' is used", true)], deed := "derives EMSK from CK' and IK'", done := true }
  broken := { roles := ["UE"], facts := [("EAP-AKA' is used", true)], deed := "derives EMSK from CK' and IK'", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDerivesOnEapSuccess.watch : Watch ueDerivesOnEapSuccess where read := onOccasion "receives an EAP-Success" ueDerivesOnEapSuccessCases

def securityModeMeansSuccessCases : List SecurityCase :=
  [{ who := ["UE"], so := ["5G AKA is used"], deeds := ["considers the authentication successful"] }]

/-- For 5G AKA, a valid NAS SECURITY MODE COMMAND that takes the new context into use tells the UE that the authentication was successful. -/
abbrev securityModeMeansSuccess : Rule (SecurityStep "receives a valid NAS SECURITY MODE COMMAND for the new context") where
  sources := [⟨"33.501", "6.1.3.2.0"⟩, ⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase securityModeMeansSuccessCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("5G AKA is used", true)], deed := "considers the authentication successful", done := true }
  broken := { roles := ["UE"], facts := [("5G AKA is used", true)], deed := "considers the authentication successful", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityModeMeansSuccess.watch : Watch securityModeMeansSuccess where read := onOccasion "receives a valid NAS SECURITY MODE COMMAND for the new context" securityModeMeansSuccessCases

end FiveG.Security
