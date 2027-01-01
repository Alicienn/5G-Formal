import FiveG.Security.Events

/-! Devices that are authenticated by EAP-AKA' behind a 5G-RG (AUN3): the 5G-RG registers them and carries their EAP messages (33.501 7B.7).
The two procedures, for a device without the key hierarchy of 5G (7B.7.2) and for one with it (7B.7.3), share most of their steps. Those are stated once, with both clauses; the others say by a circumstance which device it is. -/
namespace FiveG.Security

/-! ## General (33.501 7B.7.1 to 7B.7.3) -/

def deviceIsRegisteredByTheRgCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["registers the AUN3 device to the 5GC"] }]

/-- The 5G-RG registers the device to the 5GC. -/
abbrev deviceIsRegisteredByTheRg : Rule (SecurityStep "serves an AUN3 device that wants the 5GC") where
  sources := [⟨"33.501", "7B.7.1"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase deviceIsRegisteredByTheRgCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "registers the AUN3 device to the 5GC", done := true }
  broken := { roles := ["5G-RG"], deed := "registers the AUN3 device to the 5GC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceIsRegisteredByTheRg.watch : Watch deviceIsRegisteredByTheRg where read := onOccasion "serves an AUN3 device that wants the 5GC" deviceIsRegisteredByTheRgCases

def deviceIsAuthenticatedByEapAkaPrimeCases : List SecurityCase :=
  [{ who := ["AUSF", "UDM"], deeds := ["uses EAP-AKA' of RFC 5448"] }]

/-- The 5GC authenticates it by EAP-AKA' of RFC 5448. -/
abbrev deviceIsAuthenticatedByEapAkaPrime : Rule (SecurityStep "authenticates an AUN3 device") where
  sources := [⟨"33.501", "7B.7.1"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUSF", "UDM"]
  applies x := x.inCase deviceIsAuthenticatedByEapAkaPrimeCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "uses EAP-AKA' of RFC 5448", done := true }
  broken := { roles := ["AUSF"], deed := "uses EAP-AKA' of RFC 5448", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceIsAuthenticatedByEapAkaPrime.watch : Watch deviceIsAuthenticatedByEapAkaPrime where read := onOccasion "authenticates an AUN3 device" deviceIsAuthenticatedByEapAkaPrimeCases

def noOtherMethodForTheDeviceCases : List SecurityCase :=
  [{ who := ["AUSF", "UDM"], deeds := ["uses another authentication method than EAP-AKA'"] }]

/-- No other method is chosen for it. -/
abbrev noOtherMethodForTheDevice : Rule (SecurityStep "authenticates an AUN3 device") where
  sources := [⟨"33.501", "7B.7.1"⟩, ⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUSF", "UDM"]
  applies x := x.inCase noOtherMethodForTheDeviceCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], deed := "uses another authentication method than EAP-AKA'", done := false }
  broken := { roles := ["AUSF"], deed := "uses another authentication method than EAP-AKA'", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherMethodForTheDevice.watch : Watch noOtherMethodForTheDevice where read := onOccasion "authenticates an AUN3 device" noOtherMethodForTheDeviceCases

/-! ## Identity (33.501 7B.7.2, 7B.7.3, steps 1 to 8) -/

def deviceConnectsAtLayerTwoCases : List SecurityCase :=
  [{ who := ["AUN3 device"], deeds := ["initiates a layer-2 connection via Ethernet or WLAN"] }]

/-- The device opens a connection of layer 2 with the 5G-RG, over Ethernet or WLAN. -/
abbrev deviceConnectsAtLayerTwo : Rule (SecurityStep "connects an AUN3 device to the 5G-RG") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUN3 device"]
  applies x := x.inCase deviceConnectsAtLayerTwoCases
  demands x := x.done = true
  respected := { roles := ["AUN3 device"], deed := "initiates a layer-2 connection via Ethernet or WLAN", done := true }
  broken := { roles := ["AUN3 device"], deed := "initiates a layer-2 connection via Ethernet or WLAN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceConnectsAtLayerTwo.watch : Watch deviceConnectsAtLayerTwo where read := onOccasion "connects an AUN3 device to the 5G-RG" deviceConnectsAtLayerTwoCases

def rgAsksForTheIdentityCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["sends an EAP request/Identity to the AUN3 device in a layer-2 frame"] }]

/-- The 5G-RG starts EAP by asking for the identity in a frame of layer 2. -/
abbrev rgAsksForTheIdentity : Rule (SecurityStep "has a layer-2 connection with an AUN3 device that is not authenticated") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgAsksForTheIdentityCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "sends an EAP request/Identity to the AUN3 device in a layer-2 frame", done := true }
  broken := { roles := ["5G-RG"], deed := "sends an EAP request/Identity to the AUN3 device in a layer-2 frame", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgAsksForTheIdentity.watch : Watch rgAsksForTheIdentity where read := onOccasion "has a layer-2 connection with an AUN3 device that is not authenticated" rgAsksForTheIdentityCases

def auDeviceGivesItsNaiCases : List SecurityCase :=
  [{ who := ["AUN3 device"], deeds := ["sends an EAP response/Identity with its NAI in the form username@realm"] }]

/-- The device answers with a NAI of the form username@realm. -/
abbrev auDeviceGivesItsNai : Rule (SecurityStep "receives an EAP request/Identity as an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUN3 device"]
  applies x := x.inCase auDeviceGivesItsNaiCases
  demands x := x.done = true
  respected := { roles := ["AUN3 device"], deed := "sends an EAP response/Identity with its NAI in the form username@realm", done := true }
  broken := { roles := ["AUN3 device"], deed := "sends an EAP response/Identity with its NAI in the form username@realm", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def auDeviceGivesItsNai.watch : Watch auDeviceGivesItsNai where read := onOccasion "receives an EAP request/Identity as an AUN3 device" auDeviceGivesItsNaiCases

def auDeviceGivesItsSuciCases : List SecurityCase :=
  [{ who := ["AUN3 device"], so := ["it supports SUPI privacy"], deeds := ["sends the SUCI in the EAP response/Identity"] }]

/-- If it supports the privacy of the SUPI, what it gives is a SUCI. -/
abbrev auDeviceGivesItsSuci : Rule (SecurityStep "receives an EAP request/Identity as an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUN3 device"]
  applies x := x.inCase auDeviceGivesItsSuciCases
  demands x := x.done = true
  respected := { roles := ["AUN3 device"], facts := [("it supports SUPI privacy", true)], deed := "sends the SUCI in the EAP response/Identity", done := true }
  broken := { roles := ["AUN3 device"], facts := [("it supports SUPI privacy", true)], deed := "sends the SUCI in the EAP response/Identity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def auDeviceGivesItsSuci.watch : Watch auDeviceGivesItsSuci where read := onOccasion "receives an EAP request/Identity as an AUN3 device" auDeviceGivesItsSuciCases

def rgHidesTheSupiFormCases : List SecurityCase :=
  [{ who := ["5G-RG"], so := ["the identity is a NAI-based SUPI"], deeds := ["constructs a SUCI with the null scheme from the SUPI"] }]

/-- From a SUPI that is a NAI, the 5G-RG constructs a SUCI with the null scheme. -/
abbrev rgHidesTheSupiForm : Rule (SecurityStep "receives the EAP response/Identity of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgHidesTheSupiFormCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], facts := [("the identity is a NAI-based SUPI", true)], deed := "constructs a SUCI with the null scheme from the SUPI", done := true }
  broken := { roles := ["5G-RG"], facts := [("the identity is a NAI-based SUPI", true)], deed := "constructs a SUCI with the null scheme from the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgHidesTheSupiForm.watch : Watch rgHidesTheSupiForm where read := onOccasion "receives the EAP response/Identity of an AUN3 device" rgHidesTheSupiFormCases

def rgRegistersTheDeviceCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["sends a NAS Registration Request to the AMF", "includes the SUCI of the AUN3 device", "includes an AUN3 device indicator"] }]

/-- It sends the AMF a Registration Request with the SUCI of the device and an indicator that it is an AUN3 device. -/
abbrev rgRegistersTheDevice : Rule (SecurityStep "receives the EAP response/Identity of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgRegistersTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "sends a NAS Registration Request to the AMF", done := true }
  broken := { roles := ["5G-RG"], deed := "sends a NAS Registration Request to the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgRegistersTheDevice.watch : Watch rgRegistersTheDevice where read := onOccasion "receives the EAP response/Identity of an AUN3 device" rgRegistersTheDeviceCases

def amfAsksForTheDeviceCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["selects the AUSF based on the SUCI", "sends a Nausf_UEAuthentication_Authenticate Request to the AUSF", "includes the SUCI of the AUN3 device in the request", "includes the AUN3 device indicator in the request"] }]

/-- The AMF selects the AUSF by the SUCI, and asks it for the authentication with the SUCI and the indicator. -/
abbrev amfAsksForTheDevice : Rule (SecurityStep "receives the Registration Request of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAsksForTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "selects the AUSF based on the SUCI", done := true }
  broken := { roles := ["AMF"], deed := "selects the AUSF based on the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAsksForTheDevice.watch : Watch amfAsksForTheDevice where read := onOccasion "receives the Registration Request of an AUN3 device" amfAsksForTheDeviceCases

def ausfAsksForTheDeviceCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends a Nudm_UEAuthentication_Get Request to the UDM", "includes the SUCI of the AUN3 device in the request", "includes the AUN3 device indicator in the request"] }]

/-- The AUSF asks the UDM with both. -/
abbrev ausfAsksForTheDevice : Rule (SecurityStep "receives the first authentication request for an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfAsksForTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends a Nudm_UEAuthentication_Get Request to the UDM", done := true }
  broken := { roles := ["AUSF"], deed := "sends a Nudm_UEAuthentication_Get Request to the UDM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfAsksForTheDevice.watch : Watch ausfAsksForTheDevice where read := onOccasion "receives the first authentication request for an AUN3 device" ausfAsksForTheDeviceCases

def udmMakesTheVectorOfTheDeviceCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["invokes the SIDF to map the SUCI to the SUPI", "selects EAP-AKA' based on the SUPI and the AUN3 device indicator", "generates an authentication vector with the Access Network Identity as KDF input"] }]

/-- The UDM has the SIDF map the SUCI to the SUPI, selects EAP-AKA' by the SUPI and the indicator, and makes a vector whose derivation takes the Access Network Identity as input. -/
abbrev udmMakesTheVectorOfTheDevice : Rule (SecurityStep "receives the request for authentication data of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmMakesTheVectorOfTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "invokes the SIDF to map the SUCI to the SUPI", done := true }
  broken := { roles := ["UDM"], deed := "invokes the SIDF to map the SUCI to the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMakesTheVectorOfTheDevice.watch : Watch udmMakesTheVectorOfTheDevice where read := onOccasion "receives the request for authentication data of an AUN3 device" udmMakesTheVectorOfTheDeviceCases

def udmGivesTheVectorOfTheDeviceCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["sends a Nudm_UEAuthentication_Get Response to the AUSF", "includes RAND, AUTN, XRES, CK' and IK'", "includes the SUPI"] }]

/-- Its answer has the whole vector of EAP-AKA' and the SUPI. -/
abbrev udmGivesTheVectorOfTheDevice : Rule (SecurityStep "receives the request for authentication data of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmGivesTheVectorOfTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "sends a Nudm_UEAuthentication_Get Response to the AUSF", done := true }
  broken := { roles := ["UDM"], deed := "sends a Nudm_UEAuthentication_Get Response to the AUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmGivesTheVectorOfTheDevice.watch : Watch udmGivesTheVectorOfTheDevice where read := onOccasion "receives the request for authentication data of an AUN3 device" udmGivesTheVectorOfTheDeviceCases

def udmAsksForAnMskCases : List SecurityCase :=
  [{ who := ["UDM"], no := ["the AUN3 device supports the 5G key hierarchy"], deeds := ["includes the MSK indicator"] }]

/-- If the subscription says that the device lacks the key hierarchy of 5G, the answer has the MSK indicator. -/
abbrev udmAsksForAnMsk : Rule (SecurityStep "receives the request for authentication data of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmAsksForAnMskCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the AUN3 device supports the 5G key hierarchy", false)], deed := "includes the MSK indicator", done := true }
  broken := { roles := ["UDM"], facts := [("the AUN3 device supports the 5G key hierarchy", false)], deed := "includes the MSK indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmAsksForAnMsk.watch : Watch udmAsksForAnMsk where read := onOccasion "receives the request for authentication data of an AUN3 device" udmAsksForAnMskCases

def udmAsksForNoMskOtherwiseCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the AUN3 device supports the 5G key hierarchy"], deeds := ["includes the MSK indicator"] }]

/-- This indicator tells just that, so a device with the hierarchy does not bring it. -/
abbrev udmAsksForNoMskOtherwise : Rule (SecurityStep "receives the request for authentication data of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmAsksForNoMskOtherwiseCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the AUN3 device supports the 5G key hierarchy", true)], deed := "includes the MSK indicator", done := false }
  broken := { roles := ["UDM"], facts := [("the AUN3 device supports the 5G key hierarchy", true)], deed := "includes the MSK indicator", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmAsksForNoMskOtherwise.watch : Watch udmAsksForNoMskOtherwise where read := onOccasion "receives the request for authentication data of an AUN3 device" udmAsksForNoMskOtherwiseCases

/-! ## Challenge and response (33.501 7B.7.2, 7B.7.3, steps 9 to 15) -/

def ausfSendsTheDeviceChallengeCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["stores XRES", "sends the EAP-Request/AKA'-Challenge to the AMF in a Nausf_UEAuthentication_Authenticate Response"] }]

/-- The AUSF keeps XRES for the check to come, and sends the challenge to the AMF in its answer. -/
abbrev ausfSendsTheDeviceChallenge : Rule (SecurityStep "receives the authentication vector for an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfSendsTheDeviceChallengeCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "stores XRES", done := true }
  broken := { roles := ["AUSF"], deed := "stores XRES", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfSendsTheDeviceChallenge.watch : Watch ausfSendsTheDeviceChallenge where read := onOccasion "receives the authentication vector for an AUN3 device" ausfSendsTheDeviceChallengeCases

def challengeIsPassedOnCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends it to the 5G-RG in a NAS Authentication Request"] },
   { who := ["5G-RG"], deeds := ["sends it to the AUN3 device in a layer-2 message"] }]

/-- The AMF passes the challenge to the 5G-RG in a NAS Authentication Request, and the 5G-RG to the device in a message of layer 2. -/
abbrev challengeIsPassedOn : Rule (SecurityStep "receives the EAP-Request/AKA'-Challenge for an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AMF", "5G-RG"]
  applies x := x.inCase challengeIsPassedOnCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends it to the 5G-RG in a NAS Authentication Request", done := true }
  broken := { roles := ["AMF"], deed := "sends it to the 5G-RG in a NAS Authentication Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def challengeIsPassedOn.watch : Watch challengeIsPassedOn where read := onOccasion "receives the EAP-Request/AKA'-Challenge for an AUN3 device" challengeIsPassedOnCases

def deviceAnswersTheChallengeCases : List SecurityCase :=
  [{ who := ["AUN3 device"], deeds := ["verifies the message", "generates the authentication response", "derives keys as in RFC 5448", "sends the EAP-Response/AKA'-Challenge to the 5G-RG in a layer-2 message"] }]

/-- The device verifies the challenge, makes its response and derives keys as RFC 5448 says. The response goes to the 5G-RG at layer 2. -/
abbrev deviceAnswersTheChallenge : Rule (SecurityStep "receives the EAP-Request/AKA'-Challenge as an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUN3 device"]
  applies x := x.inCase deviceAnswersTheChallengeCases
  demands x := x.done = true
  respected := { roles := ["AUN3 device"], deed := "verifies the message", done := true }
  broken := { roles := ["AUN3 device"], deed := "verifies the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceAnswersTheChallenge.watch : Watch deviceAnswersTheChallenge where read := onOccasion "receives the EAP-Request/AKA'-Challenge as an AUN3 device" deviceAnswersTheChallengeCases

def responseIsPassedOnCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["sends it to the AMF in a NAS Authentication Response"] },
   { who := ["AMF"], deeds := ["sends it to the AUSF in a Nausf_UEAuthentication_Authenticate Request"] }]

/-- The 5G-RG passes the response on in a NAS Authentication Response, and the AMF in a request to the AUSF. -/
abbrev responseIsPassedOn : Rule (SecurityStep "receives the EAP-Response/AKA'-Challenge of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["5G-RG", "AMF"]
  applies x := x.inCase responseIsPassedOnCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "sends it to the AMF in a NAS Authentication Response", done := true }
  broken := { roles := ["5G-RG"], deed := "sends it to the AMF in a NAS Authentication Response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseIsPassedOn.watch : Watch responseIsPassedOn where read := onOccasion "receives the EAP-Response/AKA'-Challenge of an AUN3 device" responseIsPassedOnCases

def ausfVerifiesTheDeviceCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["verifies the message as in RFC 5448"] }]

/-- The AUSF verifies it as RFC 5448 says. -/
abbrev ausfVerifiesTheDevice : Rule (SecurityStep "receives the EAP-Response/AKA'-Challenge of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfVerifiesTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "verifies the message as in RFC 5448", done := true }
  broken := { roles := ["AUSF"], deed := "verifies the message as in RFC 5448", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfVerifiesTheDevice.watch : Watch ausfVerifiesTheDevice where read := onOccasion "receives the EAP-Response/AKA'-Challenge of an AUN3 device" ausfVerifiesTheDeviceCases

/-! ## Keys and end (33.501 7B.7.2 steps 16 to 21, 7B.7.3 steps 16 to 22) -/

def ausfMakesAnMskCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the UDM gave the MSK indicator"], deeds := ["generates the MSK as in RFC 5448", "includes the MSK in the answer to the AMF"] }]

/-- If the UDM gave the MSK indicator, the AUSF makes the MSK as RFC 5448 says and gives it in its answer. -/
abbrev ausfMakesAnMsk : Rule (SecurityStep "has verified with success the response of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfMakesAnMskCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the UDM gave the MSK indicator", true)], deed := "generates the MSK as in RFC 5448", done := true }
  broken := { roles := ["AUSF"], facts := [("the UDM gave the MSK indicator", true)], deed := "generates the MSK as in RFC 5448", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfMakesAnMsk.watch : Watch ausfMakesAnMsk where read := onOccasion "has verified with success the response of an AUN3 device" ausfMakesAnMskCases

def mskReplacesKausfCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the UDM gave the MSK indicator"], deeds := ["generates KAUSF"] }]

/-- It makes no KAUSF in this case. -/
abbrev mskReplacesKausf : Rule (SecurityStep "has verified with success the response of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase mskReplacesKausfCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("the UDM gave the MSK indicator", true)], deed := "generates KAUSF", done := false }
  broken := { roles := ["AUSF"], facts := [("the UDM gave the MSK indicator", true)], deed := "generates KAUSF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mskReplacesKausf.watch : Watch mskReplacesKausf where read := onOccasion "has verified with success the response of an AUN3 device" mskReplacesKausfCases

def ausfMakesKausfForTheDeviceCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["the UDM gave the MSK indicator"], deeds := ["generates KAUSF as in 6.1.3.1", "includes the anchor key in the answer to the AMF"] }]

/-- Without the indicator, it makes KAUSF as 6.1.3.1 says and gives the anchor key in its answer. -/
abbrev ausfMakesKausfForTheDevice : Rule (SecurityStep "has verified with success the response of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfMakesKausfForTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the UDM gave the MSK indicator", false)], deed := "generates KAUSF as in 6.1.3.1", done := true }
  broken := { roles := ["AUSF"], facts := [("the UDM gave the MSK indicator", false)], deed := "generates KAUSF as in 6.1.3.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfMakesKausfForTheDevice.watch : Watch ausfMakesKausfForTheDevice where read := onOccasion "has verified with success the response of an AUN3 device" ausfMakesKausfForTheDeviceCases

def ausfEndsTheAuthenticationCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends a Nausf_UEAuthentication_Authenticate Response to the AMF", "includes the EAP-Success in the answer to the AMF", "includes the SUPI in the answer to the AMF"] }]

/-- In both cases the answer has the EAP-Success and the SUPI. -/
abbrev ausfEndsTheAuthentication : Rule (SecurityStep "has verified with success the response of an AUN3 device") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfEndsTheAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends a Nausf_UEAuthentication_Authenticate Response to the AMF", done := true }
  broken := { roles := ["AUSF"], deed := "sends a Nausf_UEAuthentication_Authenticate Response to the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfEndsTheAuthentication.watch : Watch ausfEndsTheAuthentication where read := onOccasion "has verified with success the response of an AUN3 device" ausfEndsTheAuthenticationCases

def mskBringsNoKamfCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the answer has the MSK"], deeds := ["generates KAMF"] }]

/-- With an MSK, the AMF makes no KAMF. -/
abbrev mskBringsNoKamf : Rule (SecurityStep "receives the EAP-Success for an AUN3 device from the AUSF") where
  sources := [⟨"33.501", "7B.7.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase mskBringsNoKamfCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the answer has the MSK", true)], deed := "generates KAMF", done := false }
  broken := { roles := ["AMF"], facts := [("the answer has the MSK", true)], deed := "generates KAMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mskBringsNoKamf.watch : Watch mskBringsNoKamf where read := onOccasion "receives the EAP-Success for an AUN3 device from the AUSF" mskBringsNoKamfCases

def anchorKeyGivesKamfCases : List SecurityCase :=
  [{ who := ["SEAF"], so := ["the answer has the anchor key KSEAF"], deeds := ["derives KAMF from KSEAF and sends it to the AMF"] },
   { who := ["AMF"], so := ["the answer has the anchor key KSEAF"], deeds := ["derives KWAGF"] }]

/-- With the anchor key KSEAF, the SEAF derives KAMF and sends it to the AMF, which derives KWAGF from it. -/
abbrev anchorKeyGivesKamf : Rule (SecurityStep "receives the EAP-Success for an AUN3 device from the AUSF") where
  sources := [⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["SEAF", "AMF"]
  applies x := x.inCase anchorKeyGivesKamfCases
  demands x := x.done = true
  respected := { roles := ["SEAF"], facts := [("the answer has the anchor key KSEAF", true)], deed := "derives KAMF from KSEAF and sends it to the AMF", done := true }
  broken := { roles := ["SEAF"], facts := [("the answer has the anchor key KSEAF", true)], deed := "derives KAMF from KSEAF and sends it to the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorKeyGivesKamf.watch : Watch anchorKeyGivesKamf where read := onOccasion "receives the EAP-Success for an AUN3 device from the AUSF" anchorKeyGivesKamfCases

def amfGivesTheRgItsKeyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the answer has the MSK"], deeds := ["sends the EAP-Success and the MSK to the 5G-RG in an N1 message"] },
   { who := ["AMF"], so := ["the answer has the anchor key KSEAF"], deeds := ["sends the EAP-Success and KWAGF to the 5G-RG in an N1 message"] }]

/-- The AMF sends the 5G-RG, in an N1 message, the EAP-Success with the key that comes next: the MSK, or KWAGF. -/
abbrev amfGivesTheRgItsKey : Rule (SecurityStep "receives the EAP-Success for an AUN3 device from the AUSF") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfGivesTheRgItsKeyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the answer has the MSK", true)], deed := "sends the EAP-Success and the MSK to the 5G-RG in an N1 message", done := true }
  broken := { roles := ["AMF"], facts := [("the answer has the MSK", true)], deed := "sends the EAP-Success and the MSK to the 5G-RG in an N1 message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfGivesTheRgItsKey.watch : Watch amfGivesTheRgItsKey where read := onOccasion "receives the EAP-Success for an AUN3 device from the AUSF" amfGivesTheRgItsKeyCases

def resultMayComeInTwoMessagesCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["uses a NAS Security Mode Command", "uses an Authentication Result"] }]

/-- This message can be a NAS Security Mode Command or an Authentication Result. -/
abbrev resultMayComeInTwoMessages : Rule (SecurityStep "sends the EAP-Success for an AUN3 device to the 5G-RG") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase resultMayComeInTwoMessagesCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "uses a NAS Security Mode Command", done := true }
  broken := { roles := ["AMF"], deed := "uses a NAS Security Mode Command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resultMayComeInTwoMessages.watch : Watch resultMayComeInTwoMessages where read := onOccasion "sends the EAP-Success for an AUN3 device to the 5G-RG" resultMayComeInTwoMessagesCases

def commandForTheDeviceIsNullCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the message is a NAS Security Mode Command"], deeds := ["uses NULL encryption", "uses NULL integrity protection"] }]

/-- A NAS Security Mode Command for this has null ciphering and null integrity. -/
abbrev commandForTheDeviceIsNull : Rule (SecurityStep "sends the EAP-Success for an AUN3 device to the 5G-RG") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase commandForTheDeviceIsNullCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the message is a NAS Security Mode Command", true)], deed := "uses NULL encryption", done := true }
  broken := { roles := ["AMF"], facts := [("the message is a NAS Security Mode Command", true)], deed := "uses NULL encryption", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandForTheDeviceIsNull.watch : Watch commandForTheDeviceIsNull where read := onOccasion "sends the EAP-Success for an AUN3 device to the 5G-RG" commandForTheDeviceIsNullCases

def rgPassesTheEapSuccessCases : List SecurityCase :=
  [{ who := ["5G-RG"], deeds := ["sends the EAP-Success to the AUN3 device in a layer-2 frame"] }]

/-- The 5G-RG passes the EAP-Success to the device at layer 2. -/
abbrev rgPassesTheEapSuccess : Rule (SecurityStep "receives the EAP-Success for an AUN3 device from the AMF") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgPassesTheEapSuccessCases
  demands x := x.done = true
  respected := { roles := ["5G-RG"], deed := "sends the EAP-Success to the AUN3 device in a layer-2 frame", done := true }
  broken := { roles := ["5G-RG"], deed := "sends the EAP-Success to the AUN3 device in a layer-2 frame", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgPassesTheEapSuccess.watch : Watch rgPassesTheEapSuccess where read := onOccasion "receives the EAP-Success for an AUN3 device from the AMF" rgPassesTheEapSuccessCases

def wlanKeysComeFromThePmkCases : List SecurityCase :=
  [{ who := ["AUN3 device", "5G-RG"], so := ["the connection is over WLAN"], no := ["the AUN3 device supports the 5G key hierarchy"], deeds := ["uses the first 256 bits of the MSK as the PMK from which the WLAN keys are derived"] },
   { who := ["AUN3 device", "5G-RG"], so := ["the connection is over WLAN", "the AUN3 device supports the 5G key hierarchy"], deeds := ["uses KWAGF as the PMK from which the WLAN keys are derived"] },
   { who := ["AUN3 device", "5G-RG"], so := ["the connection is over WLAN"], deeds := ["performs the 4-way handshake"] }]

/-- Over WLAN, both use as PMK the first 256 bits of the MSK, or KWAGF for a device with the key hierarchy of 5G, derive the WLAN keys from it and go through the 4-way handshake. -/
abbrev wlanKeysComeFromThePmk : Rule (SecurityStep "secures the layer-2 connection between an AUN3 device and a 5G-RG") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUN3 device", "5G-RG"]
  applies x := x.inCase wlanKeysComeFromThePmkCases
  demands x := x.done = true
  respected := { roles := ["AUN3 device"], facts := [("the connection is over WLAN", true), ("the AUN3 device supports the 5G key hierarchy", false)], deed := "uses the first 256 bits of the MSK as the PMK from which the WLAN keys are derived", done := true }
  broken := { roles := ["AUN3 device"], facts := [("the connection is over WLAN", true), ("the AUN3 device supports the 5G key hierarchy", false)], deed := "uses the first 256 bits of the MSK as the PMK from which the WLAN keys are derived", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wlanKeysComeFromThePmk.watch : Watch wlanKeysComeFromThePmk where read := onOccasion "secures the layer-2 connection between an AUN3 device and a 5G-RG" wlanKeysComeFromThePmkCases

def ethernetHasNoHandshakeCases : List SecurityCase :=
  [{ who := ["AUN3 device", "5G-RG"], no := ["the connection is over WLAN"], deeds := ["uses the first 256 bits of the MSK as the PMK from which the WLAN keys are derived", "uses KWAGF as the PMK from which the WLAN keys are derived", "performs the 4-way handshake"] }]

/-- Over Ethernet these steps are skipped. -/
abbrev ethernetHasNoHandshake : Rule (SecurityStep "secures the layer-2 connection between an AUN3 device and a 5G-RG") where
  sources := [⟨"33.501", "7B.7.2"⟩, ⟨"33.501", "7B.7.3"⟩]
  strength := .must
  actors := ["AUN3 device", "5G-RG"]
  applies x := x.inCase ethernetHasNoHandshakeCases
  demands x := x.done = false
  respected := { roles := ["AUN3 device"], facts := [("the connection is over WLAN", false)], deed := "uses the first 256 bits of the MSK as the PMK from which the WLAN keys are derived", done := false }
  broken := { roles := ["AUN3 device"], facts := [("the connection is over WLAN", false)], deed := "uses the first 256 bits of the MSK as the PMK from which the WLAN keys are derived", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ethernetHasNoHandshake.watch : Watch ethernetHasNoHandshake where read := onOccasion "secures the layer-2 connection between an AUN3 device and a 5G-RG" ethernetHasNoHandshakeCases

end FiveG.Security
