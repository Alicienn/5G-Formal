import FiveG.Security.Events

/-! The keys of the 5G system: from which key each comes, who derives it, who holds it, what it is used for and when it ends (33.501 6.2).
Each key goes by the name of the text. A derivation is the deed `derives X from Y`; handing a key over is `gives X to the Z`.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## keys of the home network and of the authentication (33.501 6.2) -/

def homeKeysAreDerivedCases : List SecurityCase :=
  [{ who := ["ARPF"], so := ["EAP-AKA' is used"], deeds := ["derives CK' and IK' from K", "gives CK' and IK' to the AUSF"] },
   { who := ["ARPF"], so := ["5G AKA is used"], deeds := ["derives KAUSF from K", "gives KAUSF to the AUSF"] },
   { who := ["AUSF"], so := ["EAP-AKA' is used"], deeds := ["derives KAUSF from CK' and IK'", "derives KSEAF from KAUSF"] },
   { who := ["AUSF"], so := ["5G AKA is used"], deeds := ["derives KSEAF from KAUSF"] }]

/-- For EAP-AKA', the ARPF derives CK' and IK' from K and the AUSF KAUSF from them; for 5G AKA, the ARPF derives KAUSF from K. The ARPF gives the AUSF what it derived, and the AUSF derives KSEAF from KAUSF. -/
abbrev homeKeysAreDerived : Rule (SecurityStep "derives keys during an authentication") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["ARPF", "UDM", "AUSF"]
  applies x := x.inCase homeKeysAreDerivedCases
  demands x := x.done = true
  respected := { roles := ["ARPF"], facts := [("EAP-AKA' is used", true)], deed := "derives CK' and IK' from K", done := true }
  broken := { roles := ["ARPF"], facts := [("EAP-AKA' is used", true)], deed := "derives CK' and IK' from K", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeKeysAreDerived.watch : Watch homeKeysAreDerived where read := onOccasion "derives keys during an authentication" homeKeysAreDerivedCases

def longTermKeyIsProcessedSafelyCases : List SecurityCase :=
  [{ who := ["ARPF"], deeds := ["keeps the processing in its secure environment"] }]

/-- The ARPF handles K, and anything else that is sensitive, in its secure environment only. -/
abbrev longTermKeyIsProcessedSafely : Rule (SecurityStep "processes the long-term key K") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["ARPF", "UDM"]
  applies x := x.inCase longTermKeyIsProcessedSafelyCases
  demands x := x.done = true
  respected := { roles := ["ARPF"], deed := "keeps the processing in its secure environment", done := true }
  broken := { roles := ["ARPF"], deed := "keeps the processing in its secure environment", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longTermKeyIsProcessedSafely.watch : Watch longTermKeyIsProcessedSafely where read := onOccasion "processes the long-term key K" longTermKeyIsProcessedSafelyCases

def longTermKeyHasItsLengthCases : List SecurityCase :=
  [{ who := ["ARPF"], deeds := ["has a K of 128 or 256 bits"] }]

/-- K has 128 bits or 256 bits. -/
abbrev longTermKeyHasItsLength : Rule (SecurityStep "stores the long-term key K") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["ARPF", "UDM"]
  applies x := x.inCase longTermKeyHasItsLengthCases
  demands x := x.done = true
  respected := { roles := ["ARPF"], deed := "has a K of 128 or 256 bits", done := true }
  broken := { roles := ["ARPF"], deed := "has a K of 128 or 256 bits", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longTermKeyHasItsLength.watch : Watch longTermKeyHasItsLength where read := onOccasion "stores the long-term key K" longTermKeyHasItsLengthCases

def longTermKeyIsTheSameCases : List SecurityCase :=
  [{ who := ["USIM"], deeds := ["has the same K as the ARPF"] }]

/-- The USIM holds the same K as the ARPF. -/
abbrev longTermKeyIsTheSame : Rule (SecurityStep "stores the long-term key K") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase longTermKeyIsTheSameCases
  demands x := x.done = true
  respected := { roles := ["USIM"], deed := "has the same K as the ARPF", done := true }
  broken := { roles := ["USIM"], deed := "has the same K as the ARPF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def longTermKeyIsTheSame.watch : Watch longTermKeyIsTheSame where read := onOccasion "stores the long-term key K" longTermKeyIsTheSameCases

def homeNetworkPrivateKeyIsHeldCases : List SecurityCase :=
  [{ who := ["ARPF"], deeds := ["holds the Home Network Private Key"] }]

/-- The ARPF holds the private key of the home network, with which the SIDF finds the SUPI. -/
abbrev homeNetworkPrivateKeyIsHeld : Rule (SecurityStep "serves the SIDF") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["ARPF", "UDM"]
  applies x := x.inCase homeNetworkPrivateKeyIsHeldCases
  demands x := x.done = true
  respected := { roles := ["ARPF"], deed := "holds the Home Network Private Key", done := true }
  broken := { roles := ["ARPF"], deed := "holds the Home Network Private Key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeNetworkPrivateKeyIsHeld.watch : Watch homeNetworkPrivateKeyIsHeld where read := onOccasion "serves the SIDF" homeNetworkPrivateKeyIsHeldCases

def latestKausfIsStoredCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used", "it stores KAUSF", "RES* and XRES* are equal"], deeds := ["stores the new KAUSF in place of the old one"] },
   { who := ["AUSF"], so := ["EAP-AKA' is used", "it stores KAUSF", "it sends an EAP-Success to the SEAF"], deeds := ["stores the new KAUSF in place of the old one"] }]

/-- An AUSF that stores KAUSF stores the latest one, in place of the old one: for 5G AKA once RES* equals XRES*, for EAP-AKA' once it sends the EAP-Success. -/
abbrev latestKausfIsStored : Rule (SecurityStep "ends a primary authentication with a new KAUSF") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase latestKausfIsStoredCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("it stores KAUSF", true), ("RES* and XRES* are equal", true)], deed := "stores the new KAUSF in place of the old one", done := true }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("it stores KAUSF", true), ("RES* and XRES* are equal", true)], deed := "stores the new KAUSF in place of the old one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def latestKausfIsStored.watch : Watch latestKausfIsStored where read := onOccasion "ends a primary authentication with a new KAUSF" latestKausfIsStoredCases

def failedKausfIsNotStoredCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["5G AKA is used"], no := ["RES* and XRES* are equal", "EAP-AKA' is used"], deeds := ["stores the new KAUSF in place of the old one"] },
   { who := ["AUSF"], so := ["EAP-AKA' is used"], no := ["it sends an EAP-Success to the SEAF", "5G AKA is used"], deeds := ["stores the new KAUSF in place of the old one"] }]

/-- The KAUSF of an authentication that did not succeed does not take the place of the old one. -/
abbrev failedKausfIsNotStored : Rule (SecurityStep "ends a primary authentication with a new KAUSF") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase failedKausfIsNotStoredCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("RES* and XRES* are equal", false), ("EAP-AKA' is used", false)], deed := "stores the new KAUSF in place of the old one", done := false }
  broken := { roles := ["AUSF"], facts := [("5G AKA is used", true), ("RES* and XRES* are equal", false), ("EAP-AKA' is used", false)], deed := "stores the new KAUSF in place of the old one", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedKausfIsNotStored.watch : Watch failedKausfIsNotStored where read := onOccasion "ends a primary authentication with a new KAUSF" failedKausfIsNotStoredCases

/-! ## keys of the serving network (33.501 6.2) -/

def kseafStaysInTheSeafCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["transfers KSEAF to an entity outside the SEAF"] }]

/-- The SEAF gives KSEAF to nobody. -/
abbrev kseafStaysInTheSeaf : Rule (SecurityStep "holds KSEAF") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase kseafStaysInTheSeafCases
  demands x := x.done = false
  respected := { roles := ["SEAF"], deed := "transfers KSEAF to an entity outside the SEAF", done := false }
  broken := { roles := ["SEAF"], deed := "transfers KSEAF to an entity outside the SEAF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kseafStaysInTheSeaf.watch : Watch kseafStaysInTheSeaf where read := onOccasion "holds KSEAF" kseafStaysInTheSeafCases

def kseafIsDeletedCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["KAMF has been derived from it"], deeds := ["deletes KSEAF"] }]

/-- KSEAF is deleted once KAMF has been derived from it. -/
abbrev kseafIsDeleted : Rule (SecurityStep "holds KSEAF") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase kseafIsDeletedCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("KAMF has been derived from it", true)], deed := "deletes KSEAF", done := true }
  broken := { roles := ["SEAF"], facts := [("KAMF has been derived from it", true)], deed := "deletes KSEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kseafIsDeleted.watch : Watch kseafIsDeleted where read := onOccasion "holds KSEAF" kseafIsDeletedCases

def kamfIsDerivedAtOnceCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["the authentication has just succeeded"], deeds := ["derives KAMF from KSEAF at once", "gives KAMF to the AMF"] }]

/-- The SEAF derives KAMF from KSEAF right after the authentication, and gives it to the AMF. -/
abbrev kamfIsDerivedAtOnce : Rule (SecurityStep "holds KSEAF") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase kamfIsDerivedAtOnceCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("the authentication has just succeeded", true)], deed := "derives KAMF from KSEAF at once", done := true }
  broken := { roles := ["SEAF"], facts := [("the authentication has just succeeded", true)], deed := "derives KAMF from KSEAF at once", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kamfIsDerivedAtOnce.watch : Watch kamfIsDerivedAtOnce where read := onOccasion "holds KSEAF" kamfIsDerivedAtOnceCases

def kamfIsRenewedForTransferCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["its policy asks for a new KAMF"], deeds := ["derives KAMF' from KAMF", "gives KAMF' to the other AMF"] }]

/-- When its policy asks for it, the AMF derives KAMF' from KAMF before it transfers the context to another AMF. -/
abbrev kamfIsRenewedForTransfer : Rule (SecurityStep "transfers the context of a UE to another AMF") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase kamfIsRenewedForTransferCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("its policy asks for a new KAMF", true)], deed := "derives KAMF' from KAMF", done := true }
  broken := { roles := ["AMF"], facts := [("its policy asks for a new KAMF", true)], deed := "derives KAMF' from KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kamfIsRenewedForTransfer.watch : Watch kamfIsRenewedForTransfer where read := onOccasion "transfers the context of a UE to another AMF" kamfIsRenewedForTransferCases

def kamfIsNotRenewedAgainstThePolicyCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["its policy asks for a new KAMF"], deeds := ["derives KAMF' from KAMF"] }]

/-- It is the policy of the AMF that brings this derivation: without it, the AMF derives no KAMF'. -/
abbrev kamfIsNotRenewedAgainstThePolicy : Rule (SecurityStep "transfers the context of a UE to another AMF") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase kamfIsNotRenewedAgainstThePolicyCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("its policy asks for a new KAMF", false)], deed := "derives KAMF' from KAMF", done := false }
  broken := { roles := ["AMF"], facts := [("its policy asks for a new KAMF", false)], deed := "derives KAMF' from KAMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kamfIsNotRenewedAgainstThePolicy.watch : Watch kamfIsNotRenewedAgainstThePolicy where read := onOccasion "transfers the context of a UE to another AMF" kamfIsNotRenewedAgainstThePolicyCases

def receivedKamfIsUsedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["uses KAMF' as its KAMF"] }]

/-- The AMF that receives KAMF' uses it as its KAMF. -/
abbrev receivedKamfIsUsed : Rule (SecurityStep "receives KAMF' from another AMF") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase receivedKamfIsUsedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "uses KAMF' as its KAMF", done := true }
  broken := { roles := ["AMF"], deed := "uses KAMF' as its KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedKamfIsUsed.watch : Watch receivedKamfIsUsed where read := onOccasion "receives KAMF' from another AMF" receivedKamfIsUsedCases

def amfDerivesNasKeysCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it needs the keys of NAS"], deeds := ["derives KNASint from KAMF", "derives KNASenc from KAMF"] }]

/-- The AMF derives KNASint and KNASenc from KAMF, for NAS. -/
abbrev amfDerivesNasKeys : Rule (SecurityStep "derives keys from KAMF") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDerivesNasKeysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it needs the keys of NAS", true)], deed := "derives KNASint from KAMF", done := true }
  broken := { roles := ["AMF"], facts := [("it needs the keys of NAS", true)], deed := "derives KNASint from KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDerivesNasKeys.watch : Watch amfDerivesNasKeys where read := onOccasion "derives keys from KAMF" amfDerivesNasKeysCases

def amfDerivesAccessKeysCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it needs the keys of the NG-RAN"], deeds := ["derives KgNB from KAMF", "gives KgNB to the gNB"] },
   { who := ["AMF"], so := ["it needs an NH"], deeds := ["derives NH", "gives NH to the gNB with its NCC"] },
   { who := ["AMF"], so := ["it needs the key of untrusted non-3GPP access", "it received KAMF from the SEAF"], deeds := ["derives KN3IWF from KAMF", "gives KN3IWF to the N3IWF"] },
   { who := ["AMF"], so := ["it needs the key of untrusted non-3GPP access", "it received KAMF' from another AMF"], deeds := ["derives KN3IWF from KAMF", "gives KN3IWF to the N3IWF"] }]

/-- The AMF derives KgNB and NH, and gives them to the gNB, NH with its NCC; it derives KN3IWF and gives it to the N3IWF, when it got KAMF from the SEAF or KAMF' from another AMF. -/
abbrev amfDerivesAccessKeys : Rule (SecurityStep "derives keys from KAMF") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDerivesAccessKeysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it needs the keys of the NG-RAN", true)], deed := "derives KgNB from KAMF", done := true }
  broken := { roles := ["AMF"], facts := [("it needs the keys of the NG-RAN", true)], deed := "derives KgNB from KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDerivesAccessKeys.watch : Watch amfDerivesAccessKeys where read := onOccasion "derives keys from KAMF" amfDerivesAccessKeysCases

def nhMayGoToAnotherAmfCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["gives NH to the other AMF with its NCC"] }]

/-- The AMF may also give another AMF an NH, with its NCC. -/
abbrev nhMayGoToAnotherAmf : Rule (SecurityStep "transfers the context of a UE to another AMF") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase nhMayGoToAnotherAmfCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "gives NH to the other AMF with its NCC", done := true }
  broken := { roles := ["AMF"], deed := "gives NH to the other AMF with its NCC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nhMayGoToAnotherAmf.watch : Watch nhMayGoToAnotherAmf where read := onOccasion "transfers the context of a UE to another AMF" nhMayGoToAnotherAmfCases

def ranDerivesItsKeysCases : List SecurityCase :=
  [{ who := ["NG-RAN"], deeds := ["derives them from KgNB or NH"] },
   { who := ["ng-eNB"], deeds := ["uses KgNB as KeNB"] }]

/-- The gNB and the ng-eNB derive every further key of the AS from KgNB, NH or both. The ng-eNB uses KgNB as KeNB. -/
abbrev ranDerivesItsKeys : Rule (SecurityStep "derives the keys of the access stratum") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase ranDerivesItsKeysCases
  demands x := x.done = true
  respected := { roles := ["NG-RAN"], deed := "derives them from KgNB or NH", done := true }
  broken := { roles := ["NG-RAN"], deed := "derives them from KgNB or NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranDerivesItsKeys.watch : Watch ranDerivesItsKeys where read := onOccasion "derives the keys of the access stratum" ranDerivesItsKeysCases

def gnbDerivesTrafficKeysCases : List SecurityCase :=
  [{ who := ["gNB"], so := ["there is a new KgNB"], deeds := ["derives KRRCint, KRRCenc, KUPint and KUPenc from KgNB"] }]

/-- The gNB derives KRRCint, KRRCenc, KUPint and KUPenc from KgNB, again each time that there is a new KgNB. -/
abbrev gnbDerivesTrafficKeys : Rule (SecurityStep "derives the keys of the access stratum") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.3.3"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase gnbDerivesTrafficKeysCases
  demands x := x.done = true
  respected := { roles := ["gNB"], facts := [("there is a new KgNB", true)], deed := "derives KRRCint, KRRCenc, KUPint and KUPenc from KgNB", done := true }
  broken := { roles := ["gNB"], facts := [("there is a new KgNB", true)], deed := "derives KRRCint, KRRCenc, KUPint and KUPenc from KgNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbDerivesTrafficKeys.watch : Watch gnbDerivesTrafficKeys where read := onOccasion "derives the keys of the access stratum" gnbDerivesTrafficKeysCases

def n3iwfUsesItsKeyCases : List SecurityCase :=
  [{ who := ["N3IWF"], deeds := ["uses KN3IWF as the MSK"] }]

/-- The N3IWF uses KN3IWF as the MSK of IKEv2. -/
abbrev n3iwfUsesItsKey : Rule (SecurityStep "runs IKEv2 with a UE over untrusted non-3GPP access") where
  sources := [⟨"33.501", "6.2.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase n3iwfUsesItsKeyCases
  demands x := x.done = true
  respected := { roles := ["N3IWF"], deed := "uses KN3IWF as the MSK", done := true }
  broken := { roles := ["N3IWF"], deed := "uses KN3IWF as the MSK", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfUsesItsKey.watch : Watch n3iwfUsesItsKey where read := onOccasion "runs IKEv2 with a UE over untrusted non-3GPP access" n3iwfUsesItsKeyCases

def n3iwfKeyStaysCases : List SecurityCase :=
  [{ who := ["N3IWF"], deeds := ["forwards KN3IWF to another N3IWF"] }]

/-- An N3IWF forwards KN3IWF to no other N3IWF. -/
abbrev n3iwfKeyStays : Rule (SecurityStep "holds KN3IWF") where
  sources := [⟨"33.501", "6.2.1"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.inCase n3iwfKeyStaysCases
  demands x := x.done = false
  respected := { roles := ["N3IWF"], deed := "forwards KN3IWF to another N3IWF", done := false }
  broken := { roles := ["N3IWF"], deed := "forwards KN3IWF to another N3IWF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfKeyStays.watch : Watch n3iwfKeyStays where read := onOccasion "holds KN3IWF" n3iwfKeyStaysCases

def eachKeyHasOneUseCases : List SecurityCase :=
  [{ who := ["ME", "AMF"], so := ["the key is KNASint"], deeds := ["uses it for something else than the integrity of NAS signalling", "uses it with another algorithm than its own"] },
   { who := ["ME", "AMF"], so := ["the key is KNASenc"], deeds := ["uses it for something else than the ciphering of NAS signalling", "uses it with another algorithm than its own"] },
   { who := ["ME", "gNB"], so := ["the key is KUPenc"], deeds := ["uses it for something else than the ciphering of user plane traffic", "uses it with another algorithm than its own"] },
   { who := ["ME", "gNB"], so := ["the key is KUPint"], deeds := ["uses it for something else than the integrity of user plane traffic", "uses it with another algorithm than its own"] },
   { who := ["ME", "gNB"], so := ["the key is KRRCint"], deeds := ["uses it for something else than the integrity of RRC signalling", "uses it with another algorithm than its own"] },
   { who := ["ME", "gNB"], so := ["the key is KRRCenc"], deeds := ["uses it for something else than the ciphering of RRC signalling", "uses it with another algorithm than its own"] }]

/-- KNASint, KNASenc, KUPenc, KUPint, KRRCint and KRRCenc serve each for one thing, with one algorithm: none protects anything else, nor is used with another algorithm than the one that it was derived for. -/
abbrev eachKeyHasOneUse : Rule (SecurityStep "protects traffic with a key") where
  sources := [⟨"33.501", "6.2.1"⟩]
  strength := .must
  actors := ["ME", "UE", "AMF", "gNB"]
  applies x := x.inCase eachKeyHasOneUseCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the key is KNASint", true)], deed := "uses it for something else than the integrity of NAS signalling", done := false }
  broken := { roles := ["ME"], facts := [("the key is KNASint", true)], deed := "uses it for something else than the integrity of NAS signalling", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachKeyHasOneUse.watch : Watch eachKeyHasOneUse where read := onOccasion "protects traffic with a key" eachKeyHasOneUseCases

/-! ## keys in the UE (33.501 6.2) -/

def usimGivesKeyMaterialCases : List SecurityCase :=
  [{ who := ["USIM"], deeds := ["generates key material from K", "gives the key material to the ME"] }]

/-- During an authentication, the USIM makes key material from K and gives it to the ME. -/
abbrev usimGivesKeyMaterial : Rule (SecurityStep "derives keys during an authentication") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase usimGivesKeyMaterialCases
  demands x := x.done = true
  respected := { roles := ["USIM"], deed := "generates key material from K", done := true }
  broken := { roles := ["USIM"], deed := "generates key material from K", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimGivesKeyMaterial.watch : Watch usimGivesKeyMaterial where read := onOccasion "derives keys during an authentication" usimGivesKeyMaterialCases

def meDerivesAuthenticationKeysCases : List SecurityCase :=
  [{ who := ["ME"], so := ["EAP-AKA' is used"], deeds := ["derives KAUSF from CK' and IK'", "derives KSEAF from KAUSF", "derives KAMF from KSEAF"] },
   { who := ["ME"], so := ["5G AKA is used"], deeds := ["derives KAUSF from CK and IK", "derives KSEAF from KAUSF", "derives KAMF from KSEAF", "derives RES* from RES"] }]

/-- The ME derives KAUSF, from CK' and IK' for EAP-AKA' and from CK and IK for 5G AKA; then KSEAF from KAUSF, and KAMF from KSEAF. For 5G AKA it is the ME that makes RES* from RES. -/
abbrev meDerivesAuthenticationKeys : Rule (SecurityStep "derives keys during an authentication") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meDerivesAuthenticationKeysCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("EAP-AKA' is used", true)], deed := "derives KAUSF from CK' and IK'", done := true }
  broken := { roles := ["ME"], facts := [("EAP-AKA' is used", true)], deed := "derives KAUSF from CK' and IK'", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meDerivesAuthenticationKeys.watch : Watch meDerivesAuthenticationKeys where read := onOccasion "derives keys during an authentication" meDerivesAuthenticationKeysCases

def meDerivesFurtherKeysCases : List SecurityCase :=
  [{ who := ["ME"], so := ["it needs the keys of NAS"], deeds := ["derives KNASint and KNASenc from KAMF"] },
   { who := ["ME"], so := ["it needs the keys of the access stratum"], deeds := ["derives KgNB from KAMF", "derives KRRCint, KRRCenc, KUPint and KUPenc from KgNB"] },
   { who := ["ME"], so := ["it needs an NH"], deeds := ["derives NH"] },
   { who := ["ME"], so := ["it needs the key of untrusted non-3GPP access"], deeds := ["derives KN3IWF from KAMF"] }]

/-- All the keys below KAMF are derived by the ME: those of NAS, KgNB, NH and KN3IWF from KAMF, those of RRC and user plane from KgNB. -/
abbrev meDerivesFurtherKeys : Rule (SecurityStep "needs a key below KAMF") where
  sources := [⟨"33.501", "6.2.1"⟩, ⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meDerivesFurtherKeysCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("it needs the keys of NAS", true)], deed := "derives KNASint and KNASenc from KAMF", done := true }
  broken := { roles := ["ME"], facts := [("it needs the keys of NAS", true)], deed := "derives KNASint and KNASenc from KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meDerivesFurtherKeys.watch : Watch meDerivesFurtherKeys where read := onOccasion "needs a key below KAMF" meDerivesFurtherKeysCases

def furtherDerivationsMatchCases : List SecurityCase :=
  [{ who := ["ME", "NG-RAN"], so := ["it is a horizontal or vertical derivation for the NG-RAN"], deeds := ["derives KNG-RAN* as in A.11 or A.12"] },
   { who := ["ME", "AMF"], so := ["it is a horizontal derivation of KAMF"], deeds := ["derives KAMF' as in A.13"] }]

/-- The same derivation is done on both sides: KAMF anew by the ME and the source AMF in a horizontal derivation; KNG-RAN* by the ME and the gNB or the ng-eNB, in a horizontal or a vertical one, as A.11 and A.12 say; KAMF' as A.13 says. -/
abbrev furtherDerivationsMatch : Rule (SecurityStep "changes a key by a further derivation") where
  sources := [⟨"33.501", "6.2.1"⟩]
  strength := .must
  actors := ["ME", "UE", "NG-RAN", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase furtherDerivationsMatchCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("it is a horizontal or vertical derivation for the NG-RAN", true)], deed := "derives KNG-RAN* as in A.11 or A.12", done := true }
  broken := { roles := ["ME"], facts := [("it is a horizontal or vertical derivation for the NG-RAN", true)], deed := "derives KNG-RAN* as in A.11 or A.12", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def furtherDerivationsMatch.watch : Watch furtherDerivationsMatch where read := onOccasion "changes a key by a further derivation" furtherDerivationsMatchCases

def ueStoresTheLatestKausfCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["stores the new KAUSF in place of the old one"] }]

/-- The UE stores the KAUSF of the latest successful authentication, in place of the old one. -/
abbrev ueStoresTheLatestKausf : Rule (SecurityStep "ends a primary authentication with success") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStoresTheLatestKausfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "stores the new KAUSF in place of the old one", done := true }
  broken := { roles := ["UE"], deed := "stores the new KAUSF in place of the old one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStoresTheLatestKausf.watch : Watch ueStoresTheLatestKausf where read := onOccasion "ends a primary authentication with success" ueStoresTheLatestKausfCases

def keysAreStoredInTheRightPlaceCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM supports 5G parameters storage"], deeds := ["stores KAUSF in the USIM", "stores KSEAF in the USIM", "stores KAMF in the USIM"] },
   { who := ["ME"], no := ["the USIM supports 5G parameters storage"], deeds := ["stores KAUSF in the non-volatile memory of the ME", "stores KSEAF in the non-volatile memory of the ME", "stores KAMF in the non-volatile memory of the ME"] }]

/-- KAUSF, KSEAF and KAMF are stored in the USIM if it supports the storage of 5G parameters, in the non-volatile memory of the ME otherwise. -/
abbrev keysAreStoredInTheRightPlace : Rule (SecurityStep "ends a primary authentication with success") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase keysAreStoredInTheRightPlaceCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the USIM supports 5G parameters storage", true)], deed := "stores KAUSF in the USIM", done := true }
  broken := { roles := ["ME"], facts := [("the USIM supports 5G parameters storage", true)], deed := "stores KAUSF in the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysAreStoredInTheRightPlace.watch : Watch keysAreStoredInTheRightPlace where read := onOccasion "ends a primary authentication with success" keysAreStoredInTheRightPlaceCases

def keysAreNotStoredElsewhereCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM supports 5G parameters storage"], deeds := ["stores KAUSF in the non-volatile memory of the ME", "stores KSEAF in the non-volatile memory of the ME", "stores KAMF in the non-volatile memory of the ME"] }]

/-- The non-volatile memory of the ME is for a USIM that does not support this storage: with one that does, the three keys are not stored there in place of the USIM. -/
abbrev keysAreNotStoredElsewhere : Rule (SecurityStep "ends a primary authentication with success") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase keysAreNotStoredElsewhereCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("the USIM supports 5G parameters storage", true)], deed := "stores KAUSF in the non-volatile memory of the ME", done := false }
  broken := { roles := ["ME"], facts := [("the USIM supports 5G parameters storage", true)], deed := "stores KAUSF in the non-volatile memory of the ME", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysAreNotStoredElsewhere.watch : Watch keysAreNotStoredElsewhere where read := onOccasion "ends a primary authentication with success" keysAreNotStoredElsewhereCases

def kausfIsStoredAtTheRightMomentCases : List SecurityCase :=
  [{ who := ["UE"], so := ["5G AKA is used", "it is a valid NAS SECURITY MODE COMMAND for the new context"], deeds := ["considers the authentication successful", "stores the new KAUSF in place of the old one"] },
   { who := ["UE"], so := ["a key generating EAP method is used", "it is an EAP-Success"], deeds := ["considers the authentication successful", "stores the new KAUSF in place of the old one"] }]

/-- The UE takes the authentication for successful and stores the new KAUSF: for 5G AKA when the valid NAS SECURITY MODE COMMAND for the new context comes, for an EAP method that generates keys when the EAP-Success comes. -/
abbrev kausfIsStoredAtTheRightMoment : Rule (SecurityStep "receives the message that ends an authentication") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase kausfIsStoredAtTheRightMomentCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("5G AKA is used", true), ("it is a valid NAS SECURITY MODE COMMAND for the new context", true)], deed := "considers the authentication successful", done := true }
  broken := { roles := ["UE"], facts := [("5G AKA is used", true), ("it is a valid NAS SECURITY MODE COMMAND for the new context", true)], deed := "considers the authentication successful", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kausfIsStoredAtTheRightMoment.watch : Watch kausfIsStoredAtTheRightMoment where read := onOccasion "receives the message that ends an authentication" kausfIsStoredAtTheRightMomentCases

def kausfIsNotStoredBeforeCases : List SecurityCase :=
  [{ who := ["UE"], so := ["5G AKA is used"], no := ["it is a valid NAS SECURITY MODE COMMAND for the new context", "a key generating EAP method is used"], deeds := ["stores the new KAUSF in place of the old one"] },
   { who := ["UE"], so := ["a key generating EAP method is used"], no := ["it is an EAP-Success", "5G AKA is used"], deeds := ["stores the new KAUSF in place of the old one"] }]

/-- Before this message, the new KAUSF does not take the place of the old one. -/
abbrev kausfIsNotStoredBefore : Rule (SecurityStep "receives the message that ends an authentication") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase kausfIsNotStoredBeforeCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("5G AKA is used", true), ("it is a valid NAS SECURITY MODE COMMAND for the new context", false), ("a key generating EAP method is used", false)], deed := "stores the new KAUSF in place of the old one", done := false }
  broken := { roles := ["UE"], facts := [("5G AKA is used", true), ("it is a valid NAS SECURITY MODE COMMAND for the new context", false), ("a key generating EAP method is used", false)], deed := "stores the new KAUSF in place of the old one", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kausfIsNotStoredBefore.watch : Watch kausfIsNotStoredBefore where read := onOccasion "receives the message that ends an authentication" kausfIsNotStoredBeforeCases

def usimStoresTheHomeKeyCases : List SecurityCase :=
  [{ who := ["USIM"], so := ["the home network provisioned its public key"], deeds := ["stores the Home Network Public Key"] }]

/-- The USIM stores the public key of the home network, if the operator of this network provisioned one. -/
abbrev usimStoresTheHomeKey : Rule (SecurityStep "holds the data that conceals the SUPI") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase usimStoresTheHomeKeyCases
  demands x := x.done = true
  respected := { roles := ["USIM"], facts := [("the home network provisioned its public key", true)], deed := "stores the Home Network Public Key", done := true }
  broken := { roles := ["USIM"], facts := [("the home network provisioned its public key", true)], deed := "stores the Home Network Public Key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimStoresTheHomeKey.watch : Watch usimStoresTheHomeKey where read := onOccasion "holds the data that conceals the SUPI" usimStoresTheHomeKeyCases

def contextsAreDeletedWithTheUsimCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the USIM is removed while the ME is on"], deeds := ["deletes the 5G security contexts that it stores", "deletes the KAUSF that it stores", "deletes the KSEAF that it stores"] },
   { who := ["ME"], so := ["the ME is powered up with another USIM than the one of the context"], deeds := ["deletes the 5G security contexts that it stores", "deletes the KAUSF that it stores", "deletes the KSEAF that it stores"] },
   { who := ["ME"], so := ["the ME is powered up without a USIM"], deeds := ["deletes the 5G security contexts that it stores", "deletes the KAUSF that it stores", "deletes the KSEAF that it stores"] }]

/-- The ME deletes each 5G security context, KAUSF and KSEAF that it stores when the USIM is taken out while it is on, or when it is powered up and finds another USIM than the one of the context, or none. -/
abbrev contextsAreDeletedWithTheUsim : Rule (SecurityStep "finds the USIM changed or gone") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase contextsAreDeletedWithTheUsimCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the USIM is removed while the ME is on", true)], deed := "deletes the 5G security contexts that it stores", done := true }
  broken := { roles := ["ME"], facts := [("the USIM is removed while the ME is on", true)], deed := "deletes the 5G security contexts that it stores", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextsAreDeletedWithTheUsim.watch : Watch contextsAreDeletedWithTheUsim where read := onOccasion "finds the USIM changed or gone" contextsAreDeletedWithTheUsimCases

def oldUsimKeysMayBeDeletedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the USIM supports 5G parameters storage", "the USIM holds a KAUSF"], no := ["the USIM supports 5G parameters extended storage"], deeds := ["deletes the KAUSF and its 5G security context from the USIM", "sets the value of ngKSI to 111"] }]

/-- With a USIM that has the storage of 5G parameters but not the extended one, and that holds a KAUSF, the UE may delete this KAUSF and its security context from the USIM, and set the value of ngKSI to 111. -/
abbrev oldUsimKeysMayBeDeleted : Rule (SecurityStep "is powered up") where
  sources := [⟨"33.501", "6.2.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase oldUsimKeysMayBeDeletedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the USIM supports 5G parameters storage", true), ("the USIM holds a KAUSF", true), ("the USIM supports 5G parameters extended storage", false)], deed := "deletes the KAUSF and its 5G security context from the USIM", done := true }
  broken := { roles := ["UE"], facts := [("the USIM supports 5G parameters storage", true), ("the USIM holds a KAUSF", true), ("the USIM supports 5G parameters extended storage", false)], deed := "deletes the KAUSF and its 5G security context from the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldUsimKeysMayBeDeleted.watch : Watch oldUsimKeysMayBeDeleted where read := onOccasion "is powered up" oldUsimKeysMayBeDeletedCases

/-! ## setting, naming and life of the keys (33.501 6.2.3) -/

def keysMaySetWhenTheNetworkWishesCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["starts authentication and key setting"] }]

/-- The network may authenticate the UE and set new keys as often as it wishes while a NAS connection is active, as soon as the AMF knows the UE by its 5G-GUTI or its SUPI. -/
abbrev keysMaySetWhenTheNetworkWishes : Rule (SecurityStep "has an active NAS connection with a UE that it can identify") where
  sources := [⟨"33.501", "6.2.3.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase keysMaySetWhenTheNetworkWishesCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "starts authentication and key setting", done := true }
  broken := { roles := ["AMF"], deed := "starts authentication and key setting", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysMaySetWhenTheNetworkWishes.watch : Watch keysMaySetWhenTheNetworkWishes where read := onOccasion "has an active NAS connection with a UE that it can identify" keysMaySetWhenTheNetworkWishesCases

def newKamfIsPartialCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["stores the new KAMF with a partial, non-current security context"] }]

/-- The new KAMF is stored in the UE and in the AMF with a new security context, which is partial and not current. -/
abbrev newKamfIsPartial : Rule (SecurityStep "ends a 5G AKA or EAP-AKA' with success") where
  sources := [⟨"33.501", "6.2.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase newKamfIsPartialCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "stores the new KAMF with a partial, non-current security context", done := true }
  broken := { roles := ["UE"], deed := "stores the new KAMF with a partial, non-current security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newKamfIsPartial.watch : Watch newKamfIsPartial where read := onOccasion "ends a 5G AKA or EAP-AKA' with success" newKamfIsPartialCases

def keysAreTakenIntoUseByTheirProcedureCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], so := ["they are the keys of NAS from a new KAMF"], deeds := ["does so with the NAS security mode command procedure"] },
   { who := ["UE", "NG-RAN"], so := ["they are the keys of the access stratum"], deeds := ["does so with the AS security mode command or a key change on the fly"] },
   { who := ["UE", "N3IWF"], so := ["they are KN3IWF and the keys of IPsec"], deeds := ["does so when the IPsec SA is established"] }]

/-- Each kind of key comes into use by its own procedure: those of NAS with the NAS security mode command, those of the AS with the AS security mode command or a key change on the fly, KN3IWF and the keys of IPsec when the IPsec SA is set up between the UE and the N3IWF. -/
abbrev keysAreTakenIntoUseByTheirProcedure : Rule (SecurityStep "takes new keys into use") where
  sources := [⟨"33.501", "6.2.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "NG-RAN", "gNB", "ng-eNB", "N3IWF"]
  applies x := x.inCase keysAreTakenIntoUseByTheirProcedureCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("they are the keys of NAS from a new KAMF", true)], deed := "does so with the NAS security mode command procedure", done := true }
  broken := { roles := ["UE"], facts := [("they are the keys of NAS from a new KAMF", true)], deed := "does so with the NAS security mode command procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysAreTakenIntoUseByTheirProcedure.watch : Watch keysAreTakenIntoUseByTheirProcedure where read := onOccasion "takes new keys into use" keysAreTakenIntoUseByTheirProcedureCases

def n3iwfKeyIsStoredCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], deeds := ["stores KN3IWF"] }]

/-- The UE and the N3IWF store KN3IWF. -/
abbrev n3iwfKeyIsStored : Rule (SecurityStep "has KN3IWF") where
  sources := [⟨"33.501", "6.2.3.1"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase n3iwfKeyIsStoredCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "stores KN3IWF", done := true }
  broken := { roles := ["UE"], deed := "stores KN3IWF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfKeyIsStored.watch : Watch n3iwfKeyIsStored where read := onOccasion "has KN3IWF" n3iwfKeyIsStoredCases

def kamfIsNamedByItsNgksiCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["stores the ngKSI with the KAMF"] },
   { who := ["UE", "AMF"], so := ["a 5G-GUTI is available"], deeds := ["stores the 5G-GUTI with the KAMF"] }]

/-- The UE and the AMF store an ngKSI with each KAMF, native or mapped, and the 5G-GUTI if there is one. -/
abbrev kamfIsNamedByItsNgksi : Rule (SecurityStep "stores a KAMF") where
  sources := [⟨"33.501", "6.2.3.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase kamfIsNamedByItsNgksiCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "stores the ngKSI with the KAMF", done := true }
  broken := { roles := ["UE"], deed := "stores the ngKSI with the KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kamfIsNamedByItsNgksi.watch : Watch kamfIsNamedByItsNgksi where read := onOccasion "stores a KAMF" kamfIsNamedByItsNgksiCases

def nativeNgksiComesFromTheSeafCases : List SecurityCase :=
  [{ who := ["SEAF"], deeds := ["allocates a native ngKSI", "sends the ngKSI with the authentication request"] }]

/-- The SEAF allocates the native ngKSI and sends it to the UE with the authentication request. -/
abbrev nativeNgksiComesFromTheSeaf : Rule (SecurityStep "starts an authentication that creates a native context") where
  sources := [⟨"33.501", "6.2.3.2"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase nativeNgksiComesFromTheSeafCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], deed := "allocates a native ngKSI", done := true }
  broken := { roles := ["SEAF"], deed := "allocates a native ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeNgksiComesFromTheSeaf.watch : Watch nativeNgksiComesFromTheSeaf where read := onOccasion "starts an authentication that creates a native context" nativeNgksiComesFromTheSeafCases

def mappedNgksiIsGeneratedCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["generates a mapped ngKSI", "stores the mapped ngKSI with the mapped KAMF"] }]

/-- The UE and the AMF each generate the mapped ngKSI when they derive the mapped KAMF from the keys of EPS, and store it with this key. -/
abbrev mappedNgksiIsGenerated : Rule (SecurityStep "derives a mapped KAMF in a move from EPS") where
  sources := [⟨"33.501", "6.2.3.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase mappedNgksiIsGeneratedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "generates a mapped ngKSI", done := true }
  broken := { roles := ["UE"], deed := "generates a mapped ngKSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedNgksiIsGenerated.watch : Watch mappedNgksiIsGenerated where read := onOccasion "derives a mapped KAMF in a move from EPS" mappedNgksiIsGeneratedCases

def ngksiShowsItsTypeCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["gives the type, native or mapped", "gives a value of three bits"] }]

/-- An ngKSI has a type, native or mapped, that whoever receives it can read, and a value of three bits. -/
abbrev ngksiShowsItsType : Rule (SecurityStep "writes an ngKSI") where
  sources := [⟨"33.501", "6.2.3.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase ngksiShowsItsTypeCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "gives the type, native or mapped", done := true }
  broken := { roles := ["UE"], deed := "gives the type, native or mapped", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngksiShowsItsType.watch : Watch ngksiShowsItsType where read := onOccasion "writes an ngKSI" ngksiShowsItsTypeCases

def noKeyIsNamed111Cases : List SecurityCase :=
  [{ who := ["UE"], so := ["no valid KAMF is available"], deeds := ["gives the value 111"] }]

/-- A UE without a valid KAMF sends the network the value 111. -/
abbrev noKeyIsNamed111 : Rule (SecurityStep "writes an ngKSI") where
  sources := [⟨"33.501", "6.2.3.2"⟩, ⟨"33.501", "6.2.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noKeyIsNamed111Cases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("no valid KAMF is available", true)], deed := "gives the value 111", done := true }
  broken := { roles := ["UE"], facts := [("no valid KAMF is available", true)], deed := "gives the value 111", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noKeyIsNamed111.watch : Watch noKeyIsNamed111 where read := onOccasion "writes an ngKSI" noKeyIsNamed111Cases

def value111NamesNoKeyCases : List SecurityCase :=
  [{ who := ["UE"], no := ["no valid KAMF is available"], deeds := ["gives the value 111"] },
   { who := ["AMF"], so := ["it names a key set"], no := ["no valid KAMF is available"], deeds := ["gives the value 111"] }]

/-- The value 111 names no key: neither the network, nor a UE that has a valid KAMF to use, gives it. -/
abbrev value111NamesNoKey : Rule (SecurityStep "writes an ngKSI") where
  sources := [⟨"33.501", "6.2.3.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase value111NamesNoKeyCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("no valid KAMF is available", false)], deed := "gives the value 111", done := false }
  broken := { roles := ["UE"], facts := [("no valid KAMF is available", false)], deed := "gives the value 111", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def value111NamesNoKey.watch : Watch value111NamesNoKey where read := onOccasion "writes an ngKSI" value111NamesNoKeyCases

def value111MayBringAnAuthenticationCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["starts a primary authentication"] }]

/-- The UE has no valid KAMF: the network may authenticate it, to have a new one. -/
abbrev value111MayBringAnAuthentication : Rule (SecurityStep "receives an ngKSI of value 111 from a UE") where
  sources := [⟨"33.501", "6.2.3.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase value111MayBringAnAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "starts a primary authentication", done := true }
  broken := { roles := ["AMF"], deed := "starts a primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def value111MayBringAnAuthentication.watch : Watch value111MayBringAnAuthentication where read := onOccasion "receives an ngKSI of value 111 from a UE" value111MayBringAnAuthenticationCases

def nccCountsTheNextHopsCases : List SecurityCase :=
  [{ who := ["AMF", "NG-RAN"], deeds := ["gives the three least significant bits of the count of NH derivations"] }]

/-- The NCC is made of the three least significant bits of the count of NH derivations already made from the initial KgNB. -/
abbrev nccCountsTheNextHops : Rule (SecurityStep "gives an NCC") where
  sources := [⟨"33.501", "6.2.3.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase nccCountsTheNextHopsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "gives the three least significant bits of the count of NH derivations", done := true }
  broken := { roles := ["AMF"], deed := "gives the three least significant bits of the count of NH derivations", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nccCountsTheNextHops.watch : Watch nccCountsTheNextHops where read := onOccasion "gives an NCC" nccCountsTheNextHopsCases

def kausfAndKseafComeFromAuthenticationCases : List SecurityCase :=
  [{ who := ["ME", "AUSF"], deeds := ["creates KAUSF and KSEAF"] }]

/-- KAUSF and KSEAF are created by a primary authentication that succeeds. -/
abbrev kausfAndKseafComeFromAuthentication : Rule (SecurityStep "runs a primary authentication with success") where
  sources := [⟨"33.501", "6.2.3.3"⟩]
  strength := .must
  actors := ["ME", "UE", "AUSF"]
  applies x := x.inCase kausfAndKseafComeFromAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "creates KAUSF and KSEAF", done := true }
  broken := { roles := ["ME"], deed := "creates KAUSF and KSEAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kausfAndKseafComeFromAuthentication.watch : Watch kausfAndKseafComeFromAuthentication where read := onOccasion "runs a primary authentication with success" kausfAndKseafComeFromAuthenticationCases

def kamfIsCreatedCases : List SecurityCase :=
  [{ who := ["ME", "AMF"], so := ["it is a primary authentication"], deeds := ["creates a KAMF"] },
   { who := ["ME", "AMF"], so := ["it is a NAS key re-keying"], deeds := ["creates a KAMF"] },
   { who := ["ME", "AMF"], so := ["it is a NAS key refresh"], deeds := ["creates a KAMF"] },
   { who := ["ME", "AMF"], so := ["it is interworking with EPS"], deeds := ["creates a KAMF"] }]

/-- A KAMF is created by a primary authentication, by a re-keying or a refresh of the NAS keys, and by interworking with EPS. -/
abbrev kamfIsCreated : Rule (SecurityStep "goes through an event that creates a KAMF") where
  sources := [⟨"33.501", "6.2.3.3"⟩]
  strength := .must
  actors := ["ME", "UE", "AMF"]
  applies x := x.inCase kamfIsCreatedCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("it is a primary authentication", true)], deed := "creates a KAMF", done := true }
  broken := { roles := ["ME"], facts := [("it is a primary authentication", true)], deed := "creates a KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kamfIsCreated.watch : Watch kamfIsCreated where read := onOccasion "goes through an event that creates a KAMF" kamfIsCreatedCases

def nasKeysComeWithSecurityModeCases : List SecurityCase :=
  [{ who := ["ME", "AMF"], deeds := ["derives KNASint and KNASenc from KAMF"] }]

/-- KNASint and KNASenc are derived from KAMF in a NAS security mode command procedure that succeeds. -/
abbrev nasKeysComeWithSecurityMode : Rule (SecurityStep "runs a NAS security mode command procedure with success") where
  sources := [⟨"33.501", "6.2.3.3"⟩]
  strength := .must
  actors := ["ME", "UE", "AMF"]
  applies x := x.inCase nasKeysComeWithSecurityModeCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "derives KNASint and KNASenc from KAMF", done := true }
  broken := { roles := ["ME"], deed := "derives KNASint and KNASenc from KAMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasKeysComeWithSecurityMode.watch : Watch nasKeysComeWithSecurityMode where read := onOccasion "runs a NAS security mode command procedure with success" nasKeysComeWithSecurityModeCases

def n3iwfKeyExpiresCases : List SecurityCase :=
  [{ who := ["UE", "N3IWF"], no := ["the UE is still connected over non-3GPP access"], deeds := ["goes on with KN3IWF as a valid key"] },
   { who := ["UE", "N3IWF"], so := ["the UE was re-authenticated since"], deeds := ["goes on with KN3IWF as a valid key"] }]

/-- KN3IWF is valid while the UE is connected to the 5GC over non-3GPP access, and until it is authenticated again: it does not serve after either. -/
abbrev n3iwfKeyExpires : Rule (SecurityStep "uses KN3IWF for a UE") where
  sources := [⟨"33.501", "6.2.3.3"⟩]
  strength := .must
  actors := ["UE", "N3IWF"]
  applies x := x.inCase n3iwfKeyExpiresCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the UE is still connected over non-3GPP access", false)], deed := "goes on with KN3IWF as a valid key", done := false }
  broken := { roles := ["UE"], facts := [("the UE is still connected over non-3GPP access", false)], deed := "goes on with KN3IWF as a valid key", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n3iwfKeyExpires.watch : Watch n3iwfKeyExpires where read := onOccasion "uses KN3IWF for a UE" n3iwfKeyExpiresCases

def ranKeysAreRenewedCases : List SecurityCase :=
  [{ who := ["ME", "NG-RAN", "AMF"], so := ["it is an inter-gNB-CU handover"], deeds := ["derives KgNB or NH from KAMF, KgNB or NH"] },
   { who := ["ME", "NG-RAN", "AMF"], so := ["it is a state transition"], deeds := ["derives KgNB or NH from KAMF, KgNB or NH"] },
   { who := ["ME", "NG-RAN", "AMF"], so := ["it is an AS key re-keying"], deeds := ["derives KgNB or NH from KAMF, KgNB or NH"] },
   { who := ["ME", "NG-RAN", "AMF"], so := ["it is an AS key refresh"], deeds := ["derives KgNB or NH from KAMF, KgNB or NH"] }]

/-- KgNB and NH are derived, from KAMF, KgNB or NH, at a handover between gNB-CUs, at a transition of state, at a re-keying and at a refresh of the AS keys. -/
abbrev ranKeysAreRenewed : Rule (SecurityStep "goes through an event that renews KgNB or NH") where
  sources := [⟨"33.501", "6.2.3.3"⟩]
  strength := .must
  actors := ["ME", "UE", "NG-RAN", "gNB", "ng-eNB", "AMF"]
  applies x := x.inCase ranKeysAreRenewedCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("it is an inter-gNB-CU handover", true)], deed := "derives KgNB or NH from KAMF, KgNB or NH", done := true }
  broken := { roles := ["ME"], facts := [("it is an inter-gNB-CU handover", true)], deed := "derives KgNB or NH from KAMF, KgNB or NH", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranKeysAreRenewed.watch : Watch ranKeysAreRenewed where read := onOccasion "goes through an event that renews KgNB or NH" ranKeysAreRenewedCases

end FiveG.Security
