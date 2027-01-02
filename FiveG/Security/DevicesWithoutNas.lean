import FiveG.Security.Events

/-! Devices with 3GPP credentials and no NAS of the 5GC (N5CW) over a trusted WLAN: an interworking function, the TWIF, speaks NAS for them (33.501 7A.1, 7A.2.4.1, 7B.6).
"TWAP" is the trusted WLAN access point. How the steps go on after the last one is in 23.502. -/
namespace FiveG.Security

/-! ## General (33.501 7A.2.4.1, 7B.5, 7B.6) -/

def oneAuthenticationServesBothCases : List SecurityCase :=
  [{ who := ["N5CW device"], deeds := ["is authenticated by a single EAP-AKA' procedure for the WLAN and the 5GC"] }]

/-- One run of EAP-AKA' authenticates the device to the WLAN and to the 5GC. -/
abbrev oneAuthenticationServesBoth : Rule (SecurityStep "connects an N5CW device to the trusted WLAN and to the 5GC") where
  sources := [⟨"33.501", "7A.1"⟩, ⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device"]
  applies x := x.inCase oneAuthenticationServesBothCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], deed := "is authenticated by a single EAP-AKA' procedure for the WLAN and the 5GC", done := true }
  broken := { roles := ["N5CW device"], deed := "is authenticated by a single EAP-AKA' procedure for the WLAN and the 5GC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneAuthenticationServesBoth.watch : Watch oneAuthenticationServesBoth where read := onOccasion "connects an N5CW device to the trusted WLAN and to the 5GC" oneAuthenticationServesBothCases

def noSecondRunForTheCoreCases : List SecurityCase :=
  [{ who := ["N5CW device"], deeds := ["is authenticated once for the WLAN and once more for the 5GC"] }]

/-- There is no separate run for each of them. -/
abbrev noSecondRunForTheCore : Rule (SecurityStep "connects an N5CW device to the trusted WLAN and to the 5GC") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device"]
  applies x := x.inCase noSecondRunForTheCoreCases
  demands x := x.done = false
  respected := { roles := ["N5CW device"], deed := "is authenticated once for the WLAN and once more for the 5GC", done := false }
  broken := { roles := ["N5CW device"], deed := "is authenticated once for the WLAN and once more for the 5GC", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSecondRunForTheCore.watch : Watch noSecondRunForTheCore where read := onOccasion "connects an N5CW device to the trusted WLAN and to the 5GC" noSecondRunForTheCoreCases

def credentialsAreStoredAsForAUeCases : List SecurityCase :=
  [{ who := ["N5CW device"], deeds := ["stores the 3GPP credentials as in 6.1.1.1"] }]

/-- The credentials are kept as 6.1.1.1 says. -/
abbrev credentialsAreStoredAsForAUe : Rule (SecurityStep "stores the 3GPP credentials of an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device"]
  applies x := x.inCase credentialsAreStoredAsForAUeCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], deed := "stores the 3GPP credentials as in 6.1.1.1", done := true }
  broken := { roles := ["N5CW device"], deed := "stores the 3GPP credentials as in 6.1.1.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def credentialsAreStoredAsForAUe.watch : Watch credentialsAreStoredAsForAUe where read := onOccasion "stores the 3GPP credentials of an N5CW device" credentialsAreStoredAsForAUeCases

def twifSpeaksNasCases : List SecurityCase :=
  [{ who := ["TWIF"], deeds := ["implements the NAS protocol stack", "exchanges NAS messages with the AMF on behalf of the device"] }]

/-- The TWIF has the NAS stack and exchanges the NAS messages with the AMF in place of the device. -/
abbrev twifSpeaksNas : Rule (SecurityStep "serves an N5CW device towards the 5GC") where
  sources := [⟨"33.501", "7A.1"⟩, ⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifSpeaksNasCases
  demands x := x.done = true
  respected := { roles := ["TWIF"], deed := "implements the NAS protocol stack", done := true }
  broken := { roles := ["TWIF"], deed := "implements the NAS protocol stack", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifSpeaksNas.watch : Watch twifSpeaksNas where read := onOccasion "serves an N5CW device towards the 5GC" twifSpeaksNasCases

def privacyOfAUeAppliesCases : List SecurityCase :=
  [{ who := ["N5CW device"], deeds := ["follows 5.2.5, 6.12 and annex C as a UE does"] },
   { who := ["5G-RG"], deeds := ["follows 5.2.5, 6.12 and annex C as a UE does"] }]

/-- What 5.2.5, 6.12 and annex C ask of a UE for the privacy of the subscriber holds for an N5CW device and for a 5G-RG. -/
abbrev privacyOfAUeApplies : Rule (SecurityStep "protects the privacy of its subscriber") where
  sources := [⟨"33.501", "7B.5"⟩, ⟨"33.501", "7B.6"⟩]
  strength := .must
  actors := ["N5CW device", "5G-RG"]
  applies x := x.inCase privacyOfAUeAppliesCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], deed := "follows 5.2.5, 6.12 and annex C as a UE does", done := true }
  broken := { roles := ["N5CW device"], deed := "follows 5.2.5, 6.12 and annex C as a UE does", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privacyOfAUeApplies.watch : Watch privacyOfAUeApplies where read := onOccasion "protects the privacy of its subscriber" privacyOfAUeAppliesCases

/-! ## Identity and request (33.501 7A.2.4.1, steps 0 to 5) -/

def deviceSelectsItsWlanCases : List SecurityCase :=
  [{ who := ["N5CW device"], deeds := ["selects a PLMN and a trusted WLAN with \"5G connectivity-without-NAS\" by 23.501 6.3.12a"] }]

/-- The device selects a PLMN and a trusted WLAN that offers it 5G connectivity without NAS, by the procedure of 23.501. -/
abbrev deviceSelectsItsWlan : Rule (SecurityStep "selects a network as an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device"]
  applies x := x.inCase deviceSelectsItsWlanCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], deed := "selects a PLMN and a trusted WLAN with \"5G connectivity-without-NAS\" by 23.501 6.3.12a", done := true }
  broken := { roles := ["N5CW device"], deed := "selects a PLMN and a trusted WLAN with \"5G connectivity-without-NAS\" by 23.501 6.3.12a", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceSelectsItsWlan.watch : Watch deviceSelectsItsWlan where read := onOccasion "selects a network as an N5CW device" deviceSelectsItsWlanCases

def deviceStartsEapAkaPrimeCases : List SecurityCase :=
  [{ who := ["N5CW device", "TWAP"], deeds := ["starts the EAP-AKA' procedure"] }]

/-- The association is followed by the start of EAP-AKA'. -/
abbrev deviceStartsEapAkaPrime : Rule (SecurityStep "associates an N5CW device with the trusted WLAN") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device", "TWAP"]
  applies x := x.inCase deviceStartsEapAkaPrimeCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], deed := "starts the EAP-AKA' procedure", done := true }
  broken := { roles := ["N5CW device"], deed := "starts the EAP-AKA' procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceStartsEapAkaPrime.watch : Watch deviceStartsEapAkaPrime where read := onOccasion "associates an N5CW device with the trusted WLAN" deviceStartsEapAkaPrimeCases

def deviceGivesItsNaiCases : List SecurityCase :=
  [{ who := ["N5CW device"], deeds := ["provides its NAI"] }]

/-- The device gives its NAI. -/
abbrev deviceGivesItsNai : Rule (SecurityStep "is asked for its identity as an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device"]
  applies x := x.inCase deviceGivesItsNaiCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], deed := "provides its NAI", done := true }
  broken := { roles := ["N5CW device"], deed := "provides its NAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceGivesItsNai.watch : Watch deviceGivesItsNai where read := onOccasion "is asked for its identity as an N5CW device" deviceGivesItsNaiCases

def newDeviceGivesItsSuciCases : List SecurityCase :=
  [{ who := ["N5CW device"], so := ["it registers to the 5GC for the first time"], deeds := ["includes the SUCI in the NAI", "constructs the SUCI as in 6.12.2"] }]

/-- When it registers to the 5GC for the first time, the NAI has its SUCI, constructed as 6.12.2 says. -/
abbrev newDeviceGivesItsSuci : Rule (SecurityStep "is asked for its identity as an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device"]
  applies x := x.inCase newDeviceGivesItsSuciCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], facts := [("it registers to the 5GC for the first time", true)], deed := "includes the SUCI in the NAI", done := true }
  broken := { roles := ["N5CW device"], facts := [("it registers to the 5GC for the first time", true)], deed := "includes the SUCI in the NAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newDeviceGivesItsSuci.watch : Watch newDeviceGivesItsSuci where read := onOccasion "is asked for its identity as an N5CW device" newDeviceGivesItsSuciCases

def registeredDeviceGivesItsGutiCases : List SecurityCase :=
  [{ who := ["N5CW device"], so := ["it has registered to the 5GC over 3GPP access"], deeds := ["includes in the NAI the 5G-GUTI assigned over 3GPP access"] }]

/-- When it is registered over 3GPP access already, the NAI has the 5G-GUTI that it got there. -/
abbrev registeredDeviceGivesItsGuti : Rule (SecurityStep "is asked for its identity as an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device"]
  applies x := x.inCase registeredDeviceGivesItsGutiCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], facts := [("it has registered to the 5GC over 3GPP access", true)], deed := "includes in the NAI the 5G-GUTI assigned over 3GPP access", done := true }
  broken := { roles := ["N5CW device"], facts := [("it has registered to the 5GC over 3GPP access", true)], deed := "includes in the NAI the 5G-GUTI assigned over 3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredDeviceGivesItsGuti.watch : Watch registeredDeviceGivesItsGuti where read := onOccasion "is asked for its identity as an N5CW device" registeredDeviceGivesItsGutiCases

def twapSelectsATwifCases : List SecurityCase :=
  [{ who := ["TWAP"], deeds := ["selects a TWIF", "sends an AAA request to the selected TWIF"] }]

/-- The access point selects a TWIF, such as by the realm, and sends it a AAA request. -/
abbrev twapSelectsATwif : Rule (SecurityStep "receives the NAI of an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWAP"]
  applies x := x.inCase twapSelectsATwifCases
  demands x := x.done = true
  respected := { roles := ["TWAP"], deed := "selects a TWIF", done := true }
  broken := { roles := ["TWAP"], deed := "selects a TWIF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twapSelectsATwif.watch : Watch twapSelectsATwif where read := onOccasion "receives the NAI of an N5CW device" twapSelectsATwifCases

def twifRegistersTheDeviceCases : List SecurityCase :=
  [{ who := ["TWIF"], deeds := ["creates a Registration Request on behalf of the device", "fills the parameters with the default values common to all N5CW devices", "sets the registration type to Initial Registration"] }]

/-- The TWIF writes a Registration Request in the name of the device, of the type initial registration, with default values that are the same for all these devices. -/
abbrev twifRegistersTheDevice : Rule (SecurityStep "receives the AAA request for an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifRegistersTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["TWIF"], deed := "creates a Registration Request on behalf of the device", done := true }
  broken := { roles := ["TWIF"], deed := "creates a Registration Request on behalf of the device", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifRegistersTheDevice.watch : Watch twifRegistersTheDevice where read := onOccasion "receives the AAA request for an N5CW device" twifRegistersTheDeviceCases

def twifSendsItToAnAmfCases : List SecurityCase :=
  [{ who := ["TWIF"], deeds := ["selects an AMF", "sends the AMF an N2 message with the Registration Request", "includes the User Location in the N2 message", "includes an AN Type in the N2 message"] }]

/-- It selects an AMF and sends it this request in an N2 message, with the location of the user and a type of access network. -/
abbrev twifSendsItToAnAmf : Rule (SecurityStep "receives the AAA request for an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifSendsItToAnAmfCases
  demands x := x.done = true
  respected := { roles := ["TWIF"], deed := "selects an AMF", done := true }
  broken := { roles := ["TWIF"], deed := "selects an AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifSendsItToAnAmf.watch : Watch twifSendsItToAnAmf where read := onOccasion "receives the AAA request for an N5CW device" twifSendsItToAnAmfCases

def gutiLeadsToTheServingAmfCases : List SecurityCase :=
  [{ who := ["TWIF"], so := ["the NAI has a 5G-GUTI"], deeds := ["selects the AMF that serves the device over 3GPP access"] }]

/-- The 5G-GUTI in a NAI is there to lead the TWIF to the AMF that serves the device over 3GPP access. -/
abbrev gutiLeadsToTheServingAmf : Rule (SecurityStep "receives the AAA request for an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase gutiLeadsToTheServingAmfCases
  demands x := x.done = true
  respected := { roles := ["TWIF"], facts := [("the NAI has a 5G-GUTI", true)], deed := "selects the AMF that serves the device over 3GPP access", done := true }
  broken := { roles := ["TWIF"], facts := [("the NAI has a 5G-GUTI", true)], deed := "selects the AMF that serves the device over 3GPP access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gutiLeadsToTheServingAmf.watch : Watch gutiLeadsToTheServingAmf where read := onOccasion "receives the AAA request for an N5CW device" gutiLeadsToTheServingAmfCases

def deviceIsAlwaysAuthenticatedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["initiates the primary authentication"] }]

/-- The AMF starts a primary authentication, even if it has a security context for the 5G-GUTI. -/
abbrev deviceIsAlwaysAuthenticated : Rule (SecurityStep "receives the Registration Request of an N5CW device from a TWIF") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase deviceIsAlwaysAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "initiates the primary authentication", done := true }
  broken := { roles := ["AMF"], deed := "initiates the primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceIsAlwaysAuthenticated.watch : Watch deviceIsAlwaysAuthenticated where read := onOccasion "receives the Registration Request of an N5CW device from a TWIF" deviceIsAlwaysAuthenticatedCases

/-! ## Authentication (33.501 7A.2.4.1, steps 5 to 8) -/

def amfTellsTheAusfOfTheDeviceCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends Nausf_UEAuthentication_Authenticate Request", "includes the indication of an N5CW device"] }]

/-- The request to the AUSF tells that it is for an N5CW device. -/
abbrev amfTellsTheAusfOfTheDevice : Rule (SecurityStep "asks the AUSF to authenticate an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfTellsTheAusfOfTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends Nausf_UEAuthentication_Authenticate Request", done := true }
  broken := { roles := ["AMF"], deed := "sends Nausf_UEAuthentication_Authenticate Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfTellsTheAusfOfTheDevice.watch : Watch amfTellsTheAusfOfTheDevice where read := onOccasion "asks the AUSF to authenticate an N5CW device" amfTellsTheAusfOfTheDeviceCases

def amfNamesTheDeviceCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it received a valid 5G-GUTI"], deeds := ["includes the SUPI"] },
   { who := ["AMF"], no := ["it received a valid 5G-GUTI"], deeds := ["includes the SUCI"] }]

/-- It has the SUPI if the AMF received a valid 5G-GUTI, and the SUCI otherwise. -/
abbrev amfNamesTheDevice : Rule (SecurityStep "asks the AUSF to authenticate an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfNamesTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it received a valid 5G-GUTI", true)], deed := "includes the SUPI", done := true }
  broken := { roles := ["AMF"], facts := [("it received a valid 5G-GUTI", true)], deed := "includes the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfNamesTheDevice.watch : Watch amfNamesTheDevice where read := onOccasion "asks the AUSF to authenticate an N5CW device" amfNamesTheDeviceCases

def ausfTellsTheUdmOfTheDeviceCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["sends Nudm_UEAuthentication_Get Request to the UDM", "includes the SUCI or SUPI", "includes the N5CW indication"] }]

/-- The AUSF passes the identity and the indication on in its request to the UDM. -/
abbrev ausfTellsTheUdmOfTheDevice : Rule (SecurityStep "receives the request to authenticate an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfTellsTheUdmOfTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "sends Nudm_UEAuthentication_Get Request to the UDM", done := true }
  broken := { roles := ["AUSF"], deed := "sends Nudm_UEAuthentication_Get Request to the UDM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfTellsTheUdmOfTheDevice.watch : Watch ausfTellsTheUdmOfTheDevice where read := onOccasion "receives the request to authenticate an N5CW device" ausfTellsTheUdmOfTheDeviceCases

def udmInvokesTheSidfForTheDeviceCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["a SUCI is received"], deeds := ["invokes the SIDF to de-conceal the SUCI before it processes the request"] }]

/-- For a SUCI, the UDM has the SIDF reveal the SUPI first. -/
abbrev udmInvokesTheSidfForTheDevice : Rule (SecurityStep "receives the request for authentication data of an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmInvokesTheSidfForTheDeviceCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("a SUCI is received", true)], deed := "invokes the SIDF to de-conceal the SUCI before it processes the request", done := true }
  broken := { roles := ["UDM"], facts := [("a SUCI is received", true)], deed := "invokes the SIDF to de-conceal the SUCI before it processes the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmInvokesTheSidfForTheDevice.watch : Watch udmInvokesTheSidfForTheDevice where read := onOccasion "receives the request for authentication data of an N5CW device" udmInvokesTheSidfForTheDeviceCases

def udmMayChooseTheMethodSoCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["selects the method by the realm of the SUPI", "selects the method by the N5CW device indicator", "selects the method by the realm and the N5CW device indicator", "selects the method by its local policy"] }]

/-- The UDM may choose the method by the realm of the SUPI, by the indication, by both, or by its local policy. -/
abbrev udmMayChooseTheMethodSo : Rule (SecurityStep "receives the request for authentication data of an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayChooseTheMethodSoCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "selects the method by the realm of the SUPI", done := true }
  broken := { roles := ["UDM"], deed := "selects the method by the realm of the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayChooseTheMethodSo.watch : Watch udmMayChooseTheMethodSo where read := onOccasion "receives the request for authentication data of an N5CW device" udmMayChooseTheMethodSoCases

def deviceAndHomeRunEapAkaPrimeCases : List SecurityCase :=
  [{ who := ["N5CW device", "AUSF"], deeds := ["runs EAP-AKA' as in 6.1.3.1"] }]

/-- The device and the AUSF run EAP-AKA' as 6.1.3.1 says. -/
abbrev deviceAndHomeRunEapAkaPrime : Rule (SecurityStep "authenticates an N5CW device and the home network to each other") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device", "AUSF"]
  applies x := x.inCase deviceAndHomeRunEapAkaPrimeCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], deed := "runs EAP-AKA' as in 6.1.3.1", done := true }
  broken := { roles := ["N5CW device"], deed := "runs EAP-AKA' as in 6.1.3.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceAndHomeRunEapAkaPrime.watch : Watch deviceAndHomeRunEapAkaPrime where read := onOccasion "authenticates an N5CW device and the home network to each other" deviceAndHomeRunEapAkaPrimeCases

def eapTravelsTwoWaysCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["encapsulates it in a NAS Authentication message over N2"] },
   { who := ["TWIF"], so := ["it goes over N2"], deeds := ["encapsulates it in a NAS Authentication message over N2"] },
   { who := ["TWIF"], so := ["it goes between the device and the TWIF"], deeds := ["encapsulates it into layer-2 packets"] },
   { who := ["N5CW device"], deeds := ["encapsulates it into layer-2 packets"] }]

/-- The EAP messages are in NAS authentication messages over N2, and in packets of layer 2 between the device and the TWIF. -/
abbrev eapTravelsTwoWays : Rule (SecurityStep "passes an EAP message of an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["AMF", "TWIF", "N5CW device"]
  applies x := x.inCase eapTravelsTwoWaysCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "encapsulates it in a NAS Authentication message over N2", done := true }
  broken := { roles := ["AMF"], deed := "encapsulates it in a NAS Authentication message over N2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapTravelsTwoWays.watch : Watch eapTravelsTwoWays where read := onOccasion "passes an EAP message of an N5CW device" eapTravelsTwoWaysCases

/-! ## Keys and end of the registration (33.501 7A.2.4.1, steps 9 to 13) -/

def amfDerivesKtwifCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["derives KTWIF from KAMF as in A.9"] }]

/-- From the KAMF received, the AMF derives KTWIF as annex A.9 says. -/
abbrev amfDerivesKtwif : Rule (SecurityStep "has KAMF for an N5CW device after the authentication") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDerivesKtwifCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "derives KTWIF from KAMF as in A.9", done := true }
  broken := { roles := ["AMF"], deed := "derives KTWIF from KAMF as in A.9", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDerivesKtwif.watch : Watch amfDerivesKtwif where read := onOccasion "has KAMF for an N5CW device after the authentication" amfDerivesKtwifCases

def nullSecurityTowardsTheTwifCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["establishes NAS security with the TWIF with NULL encryption and NULL integrity protection", "sends a NAS Security Mode Command to the TWIF", "includes the EAP-Success in the command", "includes the NULL security algorithms in the command"] }]

/-- NAS between the AMF and the TWIF has null ciphering and null integrity. The NAS Security Mode Command says so, and holds the EAP-Success. -/
abbrev nullSecurityTowardsTheTwif : Rule (SecurityStep "has KAMF for an N5CW device after the authentication") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nullSecurityTowardsTheTwifCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "establishes NAS security with the TWIF with NULL encryption and NULL integrity protection", done := true }
  broken := { roles := ["AMF"], deed := "establishes NAS security with the TWIF with NULL encryption and NULL integrity protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSecurityTowardsTheTwif.watch : Watch nullSecurityTowardsTheTwif where read := onOccasion "has KAMF for an N5CW device after the authentication" nullSecurityTowardsTheTwifCases

def twifKeepsTheEapSuccessCases : List SecurityCase :=
  [{ who := ["TWIF"], deeds := ["stores the EAP-Success", "sends the NAS Security Mode Complete to the AMF"] }]

/-- The TWIF stores the EAP-Success until it has KTWIF, and answers the AMF with the NAS Security Mode Complete. -/
abbrev twifKeepsTheEapSuccess : Rule (SecurityStep "receives the NAS Security Mode Command for an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifKeepsTheEapSuccessCases
  demands x := x.done = true
  respected := { roles := ["TWIF"], deed := "stores the EAP-Success", done := true }
  broken := { roles := ["TWIF"], deed := "stores the EAP-Success", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifKeepsTheEapSuccess.watch : Watch twifKeepsTheEapSuccess where read := onOccasion "receives the NAS Security Mode Command for an N5CW device" twifKeepsTheEapSuccessCases

def eapSuccessWaitsForKtwifCases : List SecurityCase :=
  [{ who := ["TWIF"], deeds := ["forwards the EAP-Success to the N5CW device before it has KTWIF"] }]

/-- It does not pass the EAP-Success on to the device at once. -/
abbrev eapSuccessWaitsForKtwif : Rule (SecurityStep "receives the NAS Security Mode Command for an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase eapSuccessWaitsForKtwifCases
  demands x := x.done = false
  respected := { roles := ["TWIF"], deed := "forwards the EAP-Success to the N5CW device before it has KTWIF", done := false }
  broken := { roles := ["TWIF"], deed := "forwards the EAP-Success to the N5CW device before it has KTWIF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapSuccessWaitsForKtwif.watch : Watch eapSuccessWaitsForKtwif where read := onOccasion "receives the NAS Security Mode Command for an N5CW device" eapSuccessWaitsForKtwifCases

def amfGivesKtwifCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends an N2 Initial Context Setup Request with KTWIF to the TWIF"] }]

/-- The AMF gives KTWIF to the TWIF in an N2 INITIAL CONTEXT SETUP REQUEST. -/
abbrev amfGivesKtwif : Rule (SecurityStep "receives the NAS Security Mode Complete of a TWIF") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfGivesKtwifCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends an N2 Initial Context Setup Request with KTWIF to the TWIF", done := true }
  broken := { roles := ["AMF"], deed := "sends an N2 Initial Context Setup Request with KTWIF to the TWIF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfGivesKtwif.watch : Watch amfGivesKtwif where read := onOccasion "receives the NAS Security Mode Complete of a TWIF" amfGivesKtwifCases

def twifReleasesTheEapSuccessCases : List SecurityCase :=
  [{ who := ["TWIF"], deeds := ["derives KTNAP from KTWIF as in A.22", "sends KTNAP and the EAP-Success to the TWAP", "sends the N2 Initial Context Setup Response to the AMF"] }]

/-- The TWIF derives KTNAP from KTWIF as annex A.22 says, gives it with the EAP-Success to the access point, and answers the AMF. -/
abbrev twifReleasesTheEapSuccess : Rule (SecurityStep "receives KTWIF") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifReleasesTheEapSuccessCases
  demands x := x.done = true
  respected := { roles := ["TWIF"], deed := "derives KTNAP from KTWIF as in A.22", done := true }
  broken := { roles := ["TWIF"], deed := "derives KTNAP from KTWIF as in A.22", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifReleasesTheEapSuccess.watch : Watch twifReleasesTheEapSuccess where read := onOccasion "receives KTWIF" twifReleasesTheEapSuccessCases

def twapPassesTheEapSuccessCases : List SecurityCase :=
  [{ who := ["TWAP"], deeds := ["forwards the EAP-Success to the N5CW device", "uses KTNAP as the PMK to secure the air interface"] }]

/-- The access point passes the EAP-Success to the device and uses KTNAP as the pairwise master key of IEEE 802.11. -/
abbrev twapPassesTheEapSuccess : Rule (SecurityStep "receives KTNAP and the EAP-Success for an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWAP"]
  applies x := x.inCase twapPassesTheEapSuccessCases
  demands x := x.done = true
  respected := { roles := ["TWAP"], deed := "forwards the EAP-Success to the N5CW device", done := true }
  broken := { roles := ["TWAP"], deed := "forwards the EAP-Success to the N5CW device", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twapPassesTheEapSuccess.watch : Watch twapPassesTheEapSuccess where read := onOccasion "receives KTNAP and the EAP-Success for an N5CW device" twapPassesTheEapSuccessCases

def deviceUsesKtnapAsPmkCases : List SecurityCase :=
  [{ who := ["N5CW device"], deeds := ["uses KTNAP as the PMK to secure the air interface"] }]

/-- The device has the same key for the same use. -/
abbrev deviceUsesKtnapAsPmk : Rule (SecurityStep "receives the EAP-Success as an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["N5CW device"]
  applies x := x.inCase deviceUsesKtnapAsPmkCases
  demands x := x.done = true
  respected := { roles := ["N5CW device"], deed := "uses KTNAP as the PMK to secure the air interface", done := true }
  broken := { roles := ["N5CW device"], deed := "uses KTNAP as the PMK to secure the air interface", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceUsesKtnapAsPmk.watch : Watch deviceUsesKtnapAsPmk where read := onOccasion "receives the EAP-Success as an N5CW device" deviceUsesKtnapAsPmkCases

def userPlaneGoesThroughTheTwifCases : List SecurityCase :=
  [{ who := ["TWAP", "TWIF"], deeds := ["establishes a layer-2 or layer-3 connection between the TWAP and the TWIF for all user-plane traffic of the device"] },
   { who := ["TWIF"], deeds := ["binds this connection to the N3 connection of the device"] }]

/-- The access point and the TWIF have a connection of layer 2 or 3 for all the user data of the device. The TWIF binds it later to the N3 connection made for the device. -/
abbrev userPlaneGoesThroughTheTwif : Rule (SecurityStep "sets up the user plane of an N5CW device") where
  sources := [⟨"33.501", "7A.2.4.1"⟩]
  strength := .must
  actors := ["TWAP", "TWIF"]
  applies x := x.inCase userPlaneGoesThroughTheTwifCases
  demands x := x.done = true
  respected := { roles := ["TWAP"], deed := "establishes a layer-2 or layer-3 connection between the TWAP and the TWIF for all user-plane traffic of the device", done := true }
  broken := { roles := ["TWAP"], deed := "establishes a layer-2 or layer-3 connection between the TWAP and the TWIF for all user-plane traffic of the device", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userPlaneGoesThroughTheTwif.watch : Watch userPlaneGoesThroughTheTwif where read := onOccasion "sets up the user plane of an N5CW device" userPlaneGoesThroughTheTwifCases

end FiveG.Security
