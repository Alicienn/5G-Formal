import FiveG.Security.Events

/-! The authentication of a UE by the DN-AAA server of an external data network, for a PDU session (33.501 11). It is an option of each network.
Which SMF acts: in home routed roaming, the "H-SMF" and the "V-SMF" are two nodes. Otherwise a single SMF has the roles of both, and takes the roles "H-SMF", "V-SMF" and "SMF". The note of 11.1.2 says that its steps 1 to 6 only repeat 23.502: they have no rule, but for the identity that the UE may give early. -/
namespace FiveG.Security

/-! ## Roles and transport (33.501 11.1.1 to 11.1.3) -/

def eapServesTheDataNetworkCases : List SecurityCase :=
  [{ who := ["UE", "DN-AAA server"], deeds := ["uses the EAP framework of RFC 3748"] }]

/-- The UE and the DN-AAA server use the EAP framework of RFC 3748. -/
abbrev eapServesTheDataNetwork : Rule (SecurityStep "takes part in the authentication of a UE by an external data network") where
  sources := [⟨"33.501", "11.1.1"⟩]
  strength := .must
  actors := ["UE", "DN-AAA server"]
  applies x := x.inCase eapServesTheDataNetworkCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the EAP framework of RFC 3748", done := true }
  broken := { roles := ["UE"], deed := "uses the EAP framework of RFC 3748", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapServesTheDataNetwork.watch : Watch eapServesTheDataNetwork where read := onOccasion "takes part in the authentication of a UE by an external data network" eapServesTheDataNetworkCases

def smfIsTheAuthenticatorCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["the UE does not roam"], deeds := ["acts as EAP Authenticator"] },
   { who := ["V-SMF"], so := ["it is the local breakout scenario"], deeds := ["acts as EAP Authenticator"] },
   { who := ["H-SMF"], so := ["it is the home routed scenario"], deeds := ["acts as EAP Authenticator"] }]

/-- The EAP authenticator is the SMF when the UE does not roam, the V-SMF in local breakout, and the H-SMF in home routed roaming. -/
abbrev smfIsTheAuthenticator : Rule (SecurityStep "takes part in the authentication of a UE by an external data network") where
  sources := [⟨"33.501", "11.1.1"⟩]
  strength := .must
  actors := ["SMF", "V-SMF", "H-SMF"]
  applies x := x.inCase smfIsTheAuthenticatorCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("the UE does not roam", true)], deed := "acts as EAP Authenticator", done := true }
  broken := { roles := ["SMF"], facts := [("the UE does not roam", true)], deed := "acts as EAP Authenticator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfIsTheAuthenticator.watch : Watch smfIsTheAuthenticator where read := onOccasion "takes part in the authentication of a UE by an external data network" smfIsTheAuthenticatorCases

def vsmfIsNoAuthenticatorWhenHomeRoutedCases : List SecurityCase :=
  [{ who := ["V-SMF"], so := ["it is the home routed scenario"], deeds := ["acts as EAP Authenticator in place of the H-SMF"] }]

/-- In home routed roaming the V-SMF is not the authenticator. -/
abbrev vsmfIsNoAuthenticatorWhenHomeRouted : Rule (SecurityStep "takes part in the authentication of a UE by an external data network") where
  sources := [⟨"33.501", "11.1.1"⟩]
  strength := .must
  actors := ["V-SMF"]
  applies x := x.inCase vsmfIsNoAuthenticatorWhenHomeRoutedCases
  demands x := x.done = false
  respected := { roles := ["V-SMF"], facts := [("it is the home routed scenario", true)], deed := "acts as EAP Authenticator in place of the H-SMF", done := false }
  broken := { roles := ["V-SMF"], facts := [("it is the home routed scenario", true)], deed := "acts as EAP Authenticator in place of the H-SMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vsmfIsNoAuthenticatorWhenHomeRouted.watch : Watch vsmfIsNoAuthenticatorWhenHomeRouted where read := onOccasion "takes part in the authentication of a UE by an external data network" vsmfIsNoAuthenticatorWhenHomeRoutedCases

def vsmfCarriesTheMessagesCases : List SecurityCase :=
  [{ who := ["V-SMF"], so := ["it is the home routed scenario"], deeds := ["transports the EAP messages between the UE and the H-SMF", "proxies the signalling between the AMF and the H-SMF"] }]

/-- It carries the EAP messages between the UE and the H-SMF, and the signalling between the AMF and the H-SMF, in a first authentication and in a later one. -/
abbrev vsmfCarriesTheMessages : Rule (SecurityStep "takes part in the authentication of a UE by an external data network") where
  sources := [⟨"33.501", "11.1.1"⟩, ⟨"33.501", "11.1.2"⟩, ⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["V-SMF"]
  applies x := x.inCase vsmfCarriesTheMessagesCases
  demands x := x.done = true
  respected := { roles := ["V-SMF"], facts := [("it is the home routed scenario", true)], deed := "transports the EAP messages between the UE and the H-SMF", done := true }
  broken := { roles := ["V-SMF"], facts := [("it is the home routed scenario", true)], deed := "transports the EAP messages between the UE and the H-SMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vsmfCarriesTheMessages.watch : Watch vsmfCarriesTheMessages where read := onOccasion "takes part in the authentication of a UE by an external data network" vsmfCarriesTheMessagesCases

def dataNetworkDecidesCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["the UE does not roam"], deeds := ["relies on the DN-AAA server to authenticate and authorize the request of the UE"] },
   { who := ["V-SMF"], so := ["it is the local breakout scenario"], deeds := ["relies on the DN-AAA server to authenticate and authorize the request of the UE"] },
   { who := ["H-SMF"], so := ["it is the home routed scenario"], deeds := ["relies on the DN-AAA server to authenticate and authorize the request of the UE"] }]

/-- The authenticator leaves it to the DN-AAA server to authenticate the UE and to authorize its request. -/
abbrev dataNetworkDecides : Rule (SecurityStep "takes part in the authentication of a UE by an external data network") where
  sources := [⟨"33.501", "11.1.1"⟩]
  strength := .must
  actors := ["SMF", "V-SMF", "H-SMF"]
  applies x := x.inCase dataNetworkDecidesCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("the UE does not roam", true)], deed := "relies on the DN-AAA server to authenticate and authorize the request of the UE", done := true }
  broken := { roles := ["SMF"], facts := [("the UE does not roam", true)], deed := "relies on the DN-AAA server to authenticate and authorize the request of the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataNetworkDecides.watch : Watch dataNetworkDecides where read := onOccasion "takes part in the authentication of a UE by an external data network" dataNetworkDecidesCases

def secondaryEapGoesInSmNasCases : List SecurityCase :=
  [{ who := ["UE", "SMF"], deeds := ["sends it in an SM NAS message"] }]

/-- Between the UE and the SMF, EAP messages are in SM NAS messages. -/
abbrev secondaryEapGoesInSmNas : Rule (SecurityStep "sends an EAP message of the secondary authentication between a UE and an SMF") where
  sources := [⟨"33.501", "11.1.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase secondaryEapGoesInSmNasCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends it in an SM NAS message", done := true }
  broken := { roles := ["UE"], deed := "sends it in an SM NAS message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondaryEapGoesInSmNas.watch : Watch secondaryEapGoesInSmNas where read := onOccasion "sends an EAP message of the secondary authentication between a UE and an SMF" secondaryEapGoesInSmNasCases

def amfDeliversTheEapOfTheUeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["delivers it with Nsmf_PDUSession_CreateSMContext or Nsmf_PDUSession_UpdateSMContext"] }]

/-- The AMF delivers what comes from the UE by one of the two operations of 23.502 that create or update the SM context. -/
abbrev amfDeliversTheEapOfTheUe : Rule (SecurityStep "receives over N1 an SM NAS message with EAP for an SMF") where
  sources := [⟨"33.501", "11.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDeliversTheEapOfTheUeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "delivers it with Nsmf_PDUSession_CreateSMContext or Nsmf_PDUSession_UpdateSMContext", done := true }
  broken := { roles := ["AMF"], deed := "delivers it with Nsmf_PDUSession_CreateSMContext or Nsmf_PDUSession_UpdateSMContext", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDeliversTheEapOfTheUe.watch : Watch amfDeliversTheEapOfTheUe where read := onOccasion "receives over N1 an SM NAS message with EAP for an SMF" amfDeliversTheEapOfTheUeCases

def smfReachesTheUeByTheAmfCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["it goes towards the UE"], deeds := ["invokes Namf_Communication_N1N2MessageTransfer"] }]

/-- Towards the UE, the SMF uses the N1N2 message transfer of the AMF. -/
abbrev smfReachesTheUeByTheAmf : Rule (SecurityStep "sends an EAP message of the secondary authentication between a UE and an SMF") where
  sources := [⟨"33.501", "11.1.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfReachesTheUeByTheAmfCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("it goes towards the UE", true)], deed := "invokes Namf_Communication_N1N2MessageTransfer", done := true }
  broken := { roles := ["SMF"], facts := [("it goes towards the UE", true)], deed := "invokes Namf_Communication_N1N2MessageTransfer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfReachesTheUeByTheAmf.watch : Watch smfReachesTheUeByTheAmf where read := onOccasion "sends an EAP message of the secondary authentication between a UE and an SMF" smfReachesTheUeByTheAmfCases

def dataNetworkIsReachedByTheUpfCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["communicates over N4 and N6 via the UPF"] }]

/-- The SMF reaches the DN-AAA server through the UPF, over N4 and N6. -/
abbrev dataNetworkIsReachedByTheUpf : Rule (SecurityStep "communicates with the DN-AAA server as EAP authenticator") where
  sources := [⟨"33.501", "11.1.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase dataNetworkIsReachedByTheUpfCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "communicates over N4 and N6 via the UPF", done := true }
  broken := { roles := ["SMF"], deed := "communicates over N4 and N6 via the UPF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataNetworkIsReachedByTheUpf.watch : Watch dataNetworkIsReachedByTheUpf where read := onOccasion "communicates with the DN-AAA server as EAP authenticator" dataNetworkIsReachedByTheUpfCases

/-! ## Before the authentication (33.501 11.1.2, steps 7 and 8) -/

def smfChecksTheSubscriptionCases : List SecurityCase :=
  [{ who := ["H-SMF"], deeds := ["obtains the subscription data from the UDM", "checks whether the secondary authentication is required", "checks whether the request is allowed"] }]

/-- The H-SMF gets the subscription of the UE from the UDM. It checks whether a secondary authentication is required, and whether the subscription and the local policies allow the request. -/
abbrev smfChecksTheSubscription : Rule (SecurityStep "receives a PDU session establishment request for an external data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase smfChecksTheSubscriptionCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], deed := "obtains the subscription data from the UDM", done := true }
  broken := { roles := ["H-SMF"], deed := "obtains the subscription data from the UDM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfChecksTheSubscription.watch : Watch smfChecksTheSubscription where read := onOccasion "receives a PDU session establishment request for an external data network" smfChecksTheSubscriptionCases

def unallowedSessionIsRejectedCases : List SecurityCase :=
  [{ who := ["H-SMF"], no := ["the subscription and the local policies allow the request"], deeds := ["rejects the request via SM NAS signalling"] }]

/-- A request that is not allowed is rejected by SM NAS signalling. -/
abbrev unallowedSessionIsRejected : Rule (SecurityStep "receives a PDU session establishment request for an external data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase unallowedSessionIsRejectedCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], facts := [("the subscription and the local policies allow the request", false)], deed := "rejects the request via SM NAS signalling", done := true }
  broken := { roles := ["H-SMF"], facts := [("the subscription and the local policies allow the request", false)], deed := "rejects the request via SM NAS signalling", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unallowedSessionIsRejected.watch : Watch unallowedSessionIsRejected where read := onOccasion "receives a PDU session establishment request for an external data network" unallowedSessionIsRejectedCases

def unallowedSessionIsNotAuthenticatedCases : List SecurityCase :=
  [{ who := ["H-SMF"], no := ["the subscription and the local policies allow the request"], deeds := ["triggers EAP authentication with the DN-AAA server"] }]

/-- The procedure stops there: no authentication is triggered for it. -/
abbrev unallowedSessionIsNotAuthenticated : Rule (SecurityStep "receives a PDU session establishment request for an external data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase unallowedSessionIsNotAuthenticatedCases
  demands x := x.done = false
  respected := { roles := ["H-SMF"], facts := [("the subscription and the local policies allow the request", false)], deed := "triggers EAP authentication with the DN-AAA server", done := false }
  broken := { roles := ["H-SMF"], facts := [("the subscription and the local policies allow the request", false)], deed := "triggers EAP authentication with the DN-AAA server", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unallowedSessionIsNotAuthenticated.watch : Watch unallowedSessionIsNotAuthenticated where read := onOccasion "receives a PDU session establishment request for an external data network" unallowedSessionIsNotAuthenticatedCases

def earlierSuccessMayBeLookedUpCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["secondary authentication is required"], deeds := ["checks whether the same DN or AAA server authenticated or authorized the UE before"] }]

/-- When the authentication is required, the SMF may look whether the same data network, or the same server, authenticated or authorized the UE for an earlier session. -/
abbrev earlierSuccessMayBeLookedUp : Rule (SecurityStep "receives a PDU session establishment request for an external data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase earlierSuccessMayBeLookedUpCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("secondary authentication is required", true)], deed := "checks whether the same DN or AAA server authenticated or authorized the UE before", done := true }
  broken := { roles := ["SMF"], facts := [("secondary authentication is required", true)], deed := "checks whether the same DN or AAA server authenticated or authorized the UE before", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlierSuccessMayBeLookedUp.watch : Watch earlierSuccessMayBeLookedUp where read := onOccasion "receives a PDU session establishment request for an external data network" earlierSuccessMayBeLookedUpCases

def earlierSuccessMayBeEnoughCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["secondary authentication is required", "the same DN or AAA server authenticated or authorized the UE before"], deeds := ["skips the secondary authentication"] }]

/-- If so, the SMF may skip the authentication. -/
abbrev earlierSuccessMayBeEnough : Rule (SecurityStep "receives a PDU session establishment request for an external data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase earlierSuccessMayBeEnoughCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("secondary authentication is required", true), ("the same DN or AAA server authenticated or authorized the UE before", true)], deed := "skips the secondary authentication", done := true }
  broken := { roles := ["SMF"], facts := [("secondary authentication is required", true), ("the same DN or AAA server authenticated or authorized the UE before", true)], deed := "skips the secondary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlierSuccessMayBeEnough.watch : Watch earlierSuccessMayBeEnough where read := onOccasion "receives a PDU session establishment request for an external data network" earlierSuccessMayBeEnoughCases

def requiredAuthenticationIsNotSkippedCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["secondary authentication is required"], no := ["the same DN or AAA server authenticated or authorized the UE before"], deeds := ["skips the secondary authentication"] }]

/-- Without such an earlier success, an authentication that is required is not skipped. -/
abbrev requiredAuthenticationIsNotSkipped : Rule (SecurityStep "receives a PDU session establishment request for an external data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase requiredAuthenticationIsNotSkippedCases
  demands x := x.done = false
  respected := { roles := ["SMF"], facts := [("secondary authentication is required", true), ("the same DN or AAA server authenticated or authorized the UE before", false)], deed := "skips the secondary authentication", done := false }
  broken := { roles := ["SMF"], facts := [("secondary authentication is required", true), ("the same DN or AAA server authenticated or authorized the UE before", false)], deed := "skips the secondary authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredAuthenticationIsNotSkipped.watch : Watch requiredAuthenticationIsNotSkipped where read := onOccasion "receives a PDU session establishment request for an external data network" requiredAuthenticationIsNotSkippedCases

def smfTriggersTheAuthenticationCases : List SecurityCase :=
  [{ who := ["H-SMF"], so := ["the subscription and the local policies allow the request", "secondary authentication is required"], no := ["the same DN or AAA server authenticated or authorized the UE before"], deeds := ["triggers EAP authentication with the DN-AAA server"] }]

/-- The H-SMF then triggers the EAP authentication, to obtain the authorization of the DN-AAA server. -/
abbrev smfTriggersTheAuthentication : Rule (SecurityStep "receives a PDU session establishment request for an external data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase smfTriggersTheAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], facts := [("the subscription and the local policies allow the request", true), ("secondary authentication is required", true), ("the same DN or AAA server authenticated or authorized the UE before", false)], deed := "triggers EAP authentication with the DN-AAA server", done := true }
  broken := { roles := ["H-SMF"], facts := [("the subscription and the local policies allow the request", true), ("secondary authentication is required", true), ("the same DN or AAA server authenticated or authorized the UE before", false)], deed := "triggers EAP authentication with the DN-AAA server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTriggersTheAuthentication.watch : Watch smfTriggersTheAuthentication where read := onOccasion "receives a PDU session establishment request for an external data network" smfTriggersTheAuthenticationCases

def upfIsSelectedForItCases : List SecurityCase :=
  [{ who := ["H-SMF"], no := ["an N4 session exists"], deeds := ["selects a UPF and establishes an N4 session with it"] }]

/-- If there is no N4 session yet, it selects a UPF and establishes one. -/
abbrev upfIsSelectedForIt : Rule (SecurityStep "triggers the secondary authentication of a UE") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase upfIsSelectedForItCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], facts := [("an N4 session exists", false)], deed := "selects a UPF and establishes an N4 session with it", done := true }
  broken := { roles := ["H-SMF"], facts := [("an N4 session exists", false)], deed := "selects a UPF and establishes an N4 session with it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfIsSelectedForIt.watch : Watch upfIsSelectedForIt where read := onOccasion "triggers the secondary authentication of a UE" upfIsSelectedForItCases

def dataNetworkIsToldTheUeCases : List SecurityCase :=
  [{ who := ["H-SMF"], so := ["the GPSI is available"], deeds := ["notifies the DN-AAA server of the GPSI"] },
   { who := ["H-SMF"], so := ["the PDU session is of IP type"], deeds := ["notifies the DN-AAA server of the IP addresses allocated to the UE"] },
   { who := ["H-SMF"], so := ["the PDU session is of Ethernet type"], deeds := ["notifies the DN-AAA server of the MAC address of the UE"] }]

/-- The DN-AAA server is told the GPSI, if there is one, with the IP addresses of the UE for an IP session and its MAC address for an Ethernet session. -/
abbrev dataNetworkIsToldTheUe : Rule (SecurityStep "triggers the secondary authentication of a UE") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase dataNetworkIsToldTheUeCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], facts := [("the GPSI is available", true)], deed := "notifies the DN-AAA server of the GPSI", done := true }
  broken := { roles := ["H-SMF"], facts := [("the GPSI is available", true)], deed := "notifies the DN-AAA server of the GPSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataNetworkIsToldTheUe.watch : Watch dataNetworkIsToldTheUe where read := onOccasion "triggers the secondary authentication of a UE" dataNetworkIsToldTheUeCases

/-! ## The exchange (33.501 11.1.2, steps 9 to 15) -/

def smfMayAskForTheIdentityCases : List SecurityCase :=
  [{ who := ["H-SMF"], deeds := ["sends an EAP Request/Identity to the UE"] }]

/-- The H-SMF may ask the UE for its identity by an EAP Request/Identity. -/
abbrev smfMayAskForTheIdentity : Rule (SecurityStep "triggers the secondary authentication of a UE") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .may
  actors := ["H-SMF"]
  applies x := x.inCase smfMayAskForTheIdentityCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], deed := "sends an EAP Request/Identity to the UE", done := true }
  broken := { roles := ["H-SMF"], deed := "sends an EAP Request/Identity to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayAskForTheIdentity.watch : Watch smfMayAskForTheIdentity where read := onOccasion "triggers the secondary authentication of a UE" smfMayAskForTheIdentityCases

def ueMayGiveItsDnIdentityCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends an EAP Response/Identity in a NAS message"] }]

/-- The UE may answer by an EAP Response/Identity in a NAS message. -/
abbrev ueMayGiveItsDnIdentity : Rule (SecurityStep "is asked for its identity towards a data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayGiveItsDnIdentityCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends an EAP Response/Identity in a NAS message", done := true }
  broken := { roles := ["UE"], deed := "sends an EAP Response/Identity in a NAS message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayGiveItsDnIdentity.watch : Watch ueMayGiveItsDnIdentity where read := onOccasion "is asked for its identity towards a data network" ueMayGiveItsDnIdentityCases

def dnIdentityIsANaiCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["uses the NAI format"] }]

/-- An identity for the data network has the format of a NAI. -/
abbrev dnIdentityIsANai : Rule (SecurityStep "gives an identity specific to a data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dnIdentityIsANaiCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the NAI format", done := true }
  broken := { roles := ["UE"], deed := "uses the NAI format", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnIdentityIsANai.watch : Watch dnIdentityIsANai where read := onOccasion "gives an identity specific to a data network" dnIdentityIsANaiCases

def ueMayGiveItEarlyCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["includes the DN-specific identity in the request"] }]

/-- To spare a round trip, the UE may give this identity in its PDU session establishment request. -/
abbrev ueMayGiveItEarly : Rule (SecurityStep "requests the establishment of a PDU session for an external data network") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayGiveItEarlyCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "includes the DN-specific identity in the request", done := true }
  broken := { roles := ["UE"], deed := "includes the DN-specific identity in the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayGiveItEarly.watch : Watch ueMayGiveItEarly where read := onOccasion "requests the establishment of a PDU session for an external data network" ueMayGiveItEarlyCases

def smfFormsTheResponseCases : List SecurityCase :=
  [{ who := ["H-SMF"], deeds := ["forms an EAP Response/Identity that contains the identity"] }]

/-- The H-SMF then writes the EAP Response/Identity with this identity itself. -/
abbrev smfFormsTheResponse : Rule (SecurityStep "receives a PDU session establishment request with a DN-specific identity") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase smfFormsTheResponseCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], deed := "forms an EAP Response/Identity that contains the identity", done := true }
  broken := { roles := ["H-SMF"], deed := "forms an EAP Response/Identity that contains the identity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfFormsTheResponse.watch : Watch smfFormsTheResponse where read := onOccasion "receives a PDU session establishment request with a DN-specific identity" smfFormsTheResponseCases

def identityGoesToTheUpfCases : List SecurityCase :=
  [{ who := ["H-SMF"], deeds := ["forwards the identity to the UPF", "identifies the DN-AAA server by the DN-specific identity and the local configuration"] }]

/-- The H-SMF forwards the identity to the UPF, and finds the DN-AAA server by it and by the local configuration. -/
abbrev identityGoesToTheUpf : Rule (SecurityStep "has the DN-specific identity of a UE") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase identityGoesToTheUpfCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], deed := "forwards the identity to the UPF", done := true }
  broken := { roles := ["H-SMF"], deed := "forwards the identity to the UPF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityGoesToTheUpf.watch : Watch identityGoesToTheUpf where read := onOccasion "has the DN-specific identity of a UE" identityGoesToTheUpfCases

def upfPassesTheIdentityCases : List SecurityCase :=
  [{ who := ["UPF"], deeds := ["forwards it to the DN-AAA server in an EAP Response/Identity"] }]

/-- The UPF passes the identity to the DN-AAA server in an EAP Response/Identity message, in a first authentication and in a later one. -/
abbrev upfPassesTheIdentity : Rule (SecurityStep "receives from the SMF the identity of a UE for a DN-AAA server") where
  sources := [⟨"33.501", "11.1.2"⟩, ⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.inCase upfPassesTheIdentityCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "forwards it to the DN-AAA server in an EAP Response/Identity", done := true }
  broken := { roles := ["UPF"], deed := "forwards it to the DN-AAA server in an EAP Response/Identity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfPassesTheIdentity.watch : Watch upfPassesTheIdentity where read := onOccasion "receives from the SMF the identity of a UE for a DN-AAA server" upfPassesTheIdentityCases

def ueAndServerExchangeEapCases : List SecurityCase :=
  [{ who := ["UE", "DN-AAA server"], deeds := ["exchanges the EAP messages required by the EAP method"] }]

/-- The server and the UE exchange the messages that the method requires. -/
abbrev ueAndServerExchangeEap : Rule (SecurityStep "runs the EAP method of a secondary authentication") where
  sources := [⟨"33.501", "11.1.2"⟩, ⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["UE", "DN-AAA server"]
  applies x := x.inCase ueAndServerExchangeEapCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "exchanges the EAP messages required by the EAP method", done := true }
  broken := { roles := ["UE"], deed := "exchanges the EAP messages required by the EAP method", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAndServerExchangeEap.watch : Watch ueAndServerExchangeEap where read := onOccasion "runs the EAP method of a secondary authentication" ueAndServerExchangeEapCases

def serverMayAuthorizeMoreCases : List SecurityCase :=
  [{ who := ["DN-AAA server"], deeds := ["sends additional authorization information"] }]

/-- The server may send further information on the authorization, as 23.501 5.6.6 has it. -/
abbrev serverMayAuthorizeMore : Rule (SecurityStep "runs the EAP method of a secondary authentication") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .may
  actors := ["DN-AAA server"]
  applies x := x.inCase serverMayAuthorizeMoreCases
  demands x := x.done = true
  respected := { roles := ["DN-AAA server"], deed := "sends additional authorization information", done := true }
  broken := { roles := ["DN-AAA server"], deed := "sends additional authorization information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverMayAuthorizeMore.watch : Watch serverMayAuthorizeMore where read := onOccasion "runs the EAP method of a secondary authentication" serverMayAuthorizeMoreCases

def serverTellsTheSuccessCases : List SecurityCase :=
  [{ who := ["DN-AAA server"], so := ["the authentication succeeded"], deeds := ["sends an EAP Success to the H-SMF"] }]

/-- After a success, the DN-AAA server sends the EAP Success to the H-SMF. -/
abbrev serverTellsTheSuccess : Rule (SecurityStep "has the result of a first secondary authentication") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["DN-AAA server"]
  applies x := x.inCase serverTellsTheSuccessCases
  demands x := x.done = true
  respected := { roles := ["DN-AAA server"], facts := [("the authentication succeeded", true)], deed := "sends an EAP Success to the H-SMF", done := true }
  broken := { roles := ["DN-AAA server"], facts := [("the authentication succeeded", true)], deed := "sends an EAP Success to the H-SMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverTellsTheSuccess.watch : Watch serverTellsTheSuccess where read := onOccasion "has the result of a first secondary authentication" serverTellsTheSuccessCases

def serverTellsNoFalseSuccessCases : List SecurityCase :=
  [{ who := ["DN-AAA server"], no := ["the authentication succeeded"], deeds := ["sends an EAP Success to the H-SMF"] }]

/-- It sends none otherwise. -/
abbrev serverTellsNoFalseSuccess : Rule (SecurityStep "has the result of a first secondary authentication") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["DN-AAA server"]
  applies x := x.inCase serverTellsNoFalseSuccessCases
  demands x := x.done = false
  respected := { roles := ["DN-AAA server"], facts := [("the authentication succeeded", false)], deed := "sends an EAP Success to the H-SMF", done := false }
  broken := { roles := ["DN-AAA server"], facts := [("the authentication succeeded", false)], deed := "sends an EAP Success to the H-SMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverTellsNoFalseSuccess.watch : Watch serverTellsNoFalseSuccess where read := onOccasion "has the result of a first secondary authentication" serverTellsNoFalseSuccessCases

def smfMayRememberTheSuccessCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["saves the DN-specific identity and the DNN or AAA server in its list of successful authentications", "updates the list of successful authentications in the UDM"] }]

/-- The SMF may note the identity and the DNN, or the server, in a list of successes that it keeps, or have the UDM keep it. -/
abbrev smfMayRememberTheSuccess : Rule (SecurityStep "receives the EAP Success of a first secondary authentication") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase smfMayRememberTheSuccessCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "saves the DN-specific identity and the DNN or AAA server in its list of successful authentications", done := true }
  broken := { roles := ["SMF"], deed := "saves the DN-specific identity and the DNN or AAA server in its list of successful authentications", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayRememberTheSuccess.watch : Watch smfMayRememberTheSuccess where read := onOccasion "receives the EAP Success of a first secondary authentication" smfMayRememberTheSuccessCases

def sessionGoesOnAfterTheSuccessCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["the authorization is successful"], deeds := ["proceeds with the PDU session establishment of 23.502", "initiates an N4 Session Modification with the selected UPF"] }]

/-- With the authorization, the establishment goes on, and the SMF has the N4 session with the UPF modified as 23.502 says. -/
abbrev sessionGoesOnAfterTheSuccess : Rule (SecurityStep "has the answer of the DN-AAA server on the authorization of a PDU session") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sessionGoesOnAfterTheSuccessCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("the authorization is successful", true)], deed := "proceeds with the PDU session establishment of 23.502", done := true }
  broken := { roles := ["SMF"], facts := [("the authorization is successful", true)], deed := "proceeds with the PDU session establishment of 23.502", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionGoesOnAfterTheSuccess.watch : Watch sessionGoesOnAfterTheSuccess where read := onOccasion "has the answer of the DN-AAA server on the authorization of a PDU session" sessionGoesOnAfterTheSuccessCases

def sessionStopsWithoutTheSuccessCases : List SecurityCase :=
  [{ who := ["SMF"], no := ["the authorization is successful"], deeds := ["proceeds with the PDU session establishment of 23.502"] }]

/-- Without it, the establishment does not go on. -/
abbrev sessionStopsWithoutTheSuccess : Rule (SecurityStep "has the answer of the DN-AAA server on the authorization of a PDU session") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sessionStopsWithoutTheSuccessCases
  demands x := x.done = false
  respected := { roles := ["SMF"], facts := [("the authorization is successful", false)], deed := "proceeds with the PDU session establishment of 23.502", done := false }
  broken := { roles := ["SMF"], facts := [("the authorization is successful", false)], deed := "proceeds with the PDU session establishment of 23.502", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStopsWithoutTheSuccess.watch : Watch sessionStopsWithoutTheSuccess where read := onOccasion "has the answer of the DN-AAA server on the authorization of a PDU session" sessionStopsWithoutTheSuccessCases

/-! ## The success on its way to the UE (33.501 11.1.2, steps 17 to 19) -/

def hsmfGivesTheSuccessCases : List SecurityCase :=
  [{ who := ["H-SMF"], deeds := ["sends an Nsmf_PDUSession_Create Response to the V-SMF", "includes the EAP Success"] }]

/-- The H-SMF answers the V-SMF with a create response that has the EAP Success. -/
abbrev hsmfGivesTheSuccess : Rule (SecurityStep "answers the V-SMF after a successful secondary authentication in home routed roaming") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["H-SMF"]
  applies x := x.inCase hsmfGivesTheSuccessCases
  demands x := x.done = true
  respected := { roles := ["H-SMF"], deed := "sends an Nsmf_PDUSession_Create Response to the V-SMF", done := true }
  broken := { roles := ["H-SMF"], deed := "sends an Nsmf_PDUSession_Create Response to the V-SMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hsmfGivesTheSuccess.watch : Watch hsmfGivesTheSuccess where read := onOccasion "answers the V-SMF after a successful secondary authentication in home routed roaming" hsmfGivesTheSuccessCases

def vsmfGivesTheSuccessCases : List SecurityCase :=
  [{ who := ["V-SMF"], deeds := ["sends Namf_Communication_N1N2MessageTransfer to the AMF", "includes the EAP Success within the PDU Session Establishment Accept"] }]

/-- The V-SMF sends the AMF a N1N2 message transfer with the PDU SESSION ESTABLISHMENT ACCEPT, in which the EAP Success is. -/
abbrev vsmfGivesTheSuccess : Rule (SecurityStep "sends the AMF the accept of a PDU session after a successful secondary authentication") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["V-SMF"]
  applies x := x.inCase vsmfGivesTheSuccessCases
  demands x := x.done = true
  respected := { roles := ["V-SMF"], deed := "sends Namf_Communication_N1N2MessageTransfer to the AMF", done := true }
  broken := { roles := ["V-SMF"], deed := "sends Namf_Communication_N1N2MessageTransfer to the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vsmfGivesTheSuccess.watch : Watch vsmfGivesTheSuccess where read := onOccasion "sends the AMF the accept of a PDU session after a successful secondary authentication" vsmfGivesTheSuccessCases

def amfGivesTheSuccessCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["forwards the PDU Session Establishment Accept with the EAP Success to the UE"] }]

/-- The AMF forwards the accept and the EAP Success to the UE. -/
abbrev amfGivesTheSuccess : Rule (SecurityStep "receives a PDU Session Establishment Accept with an EAP Success") where
  sources := [⟨"33.501", "11.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfGivesTheSuccessCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "forwards the PDU Session Establishment Accept with the EAP Success to the UE", done := true }
  broken := { roles := ["AMF"], deed := "forwards the PDU Session Establishment Accept with the EAP Success to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfGivesTheSuccess.watch : Watch amfGivesTheSuccess where read := onOccasion "receives a PDU Session Establishment Accept with an EAP Success" amfGivesTheSuccessCases

/-! ## Authentication again, and revocation (33.501 11.1.3, 11.1.4) -/

def bothMayStartAgainCases : List SecurityCase :=
  [{ who := ["SMF", "DN-AAA server"], deeds := ["initiates a secondary re-authentication"] }]

/-- Both the SMF and the DN-AAA server may start a new authentication. -/
abbrev bothMayStartAgain : Rule (SecurityStep "has a PDU session with a secondary authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .may
  actors := ["SMF", "DN-AAA server"]
  applies x := x.inCase bothMayStartAgainCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "initiates a secondary re-authentication", done := true }
  broken := { roles := ["SMF"], deed := "initiates a secondary re-authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothMayStartAgain.watch : Watch bothMayStartAgain where read := onOccasion "has a PDU session with a secondary authentication" bothMayStartAgainCases

def serverAsksByTheUpfCases : List SecurityCase :=
  [{ who := ["DN-AAA server"], deeds := ["sends a Secondary Re-Authentication request to the UPF", "includes the IP or MAC address allocated to the UE for the PDU session"] },
   { who := ["DN-AAA server"], so := ["the GPSI is available"], deeds := ["includes the GPSI"] },
   { who := ["DN-AAA server"], so := ["the PDU session is of Ethernet type"], deeds := ["includes the MAC address"] }]

/-- The server sends its request to the UPF. It has the GPSI, if there is one, and the address of the UE for the PDU session: IP, or MAC for an Ethernet session. -/
abbrev serverAsksByTheUpf : Rule (SecurityStep "decides to start a secondary re-authentication as DN-AAA server") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["DN-AAA server"]
  applies x := x.inCase serverAsksByTheUpfCases
  demands x := x.done = true
  respected := { roles := ["DN-AAA server"], deed := "sends a Secondary Re-Authentication request to the UPF", done := true }
  broken := { roles := ["DN-AAA server"], deed := "sends a Secondary Re-Authentication request to the UPF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverAsksByTheUpf.watch : Watch serverAsksByTheUpf where read := onOccasion "decides to start a secondary re-authentication as DN-AAA server" serverAsksByTheUpfCases

def upfPassesTheRequestCases : List SecurityCase :=
  [{ who := ["UPF"], deeds := ["forwards it to the SMF"] }]

/-- The UPF forwards it to the SMF. -/
abbrev upfPassesTheRequest : Rule (SecurityStep "receives a Secondary Re-Authentication request from a DN-AAA server") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.inCase upfPassesTheRequestCases
  demands x := x.done = true
  respected := { roles := ["UPF"], deed := "forwards it to the SMF", done := true }
  broken := { roles := ["UPF"], deed := "forwards it to the SMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfPassesTheRequest.watch : Watch upfPassesTheRequest where read := onOccasion "receives a Secondary Re-Authentication request from a DN-AAA server" upfPassesTheRequestCases

def smfAsksForTheIdentityAgainCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["sends an EAP Request/Identity to the UE"] }]

/-- The SMF sends the UE an EAP Request/Identity. -/
abbrev smfAsksForTheIdentityAgain : Rule (SecurityStep "starts a secondary re-authentication with a UE") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfAsksForTheIdentityAgainCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "sends an EAP Request/Identity to the UE", done := true }
  broken := { roles := ["SMF"], deed := "sends an EAP Request/Identity to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAsksForTheIdentityAgain.watch : Watch smfAsksForTheIdentityAgain where read := onOccasion "starts a secondary re-authentication with a UE" smfAsksForTheIdentityAgainCases

def ueGivesItsFastIdentityCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["responds with an EAP Response/Identity", "gives its Fast-Reauth Identity"] }]

/-- The UE answers with its identity for fast re-authentication. -/
abbrev ueGivesItsFastIdentity : Rule (SecurityStep "receives an EAP Request/Identity in a secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueGivesItsFastIdentityCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "responds with an EAP Response/Identity", done := true }
  broken := { roles := ["UE"], deed := "responds with an EAP Response/Identity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueGivesItsFastIdentity.watch : Watch ueGivesItsFastIdentity where read := onOccasion "receives an EAP Request/Identity in a secondary re-authentication" ueGivesItsFastIdentityCases

def sameUpfCarriesTheIdentityCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["forwards it over N4 to the UPF selected during the initial authentication"] }]

/-- The SMF forwards this response over N4 to the UPF of the first authentication. -/
abbrev sameUpfCarriesTheIdentity : Rule (SecurityStep "receives an EAP Response/Identity in a secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sameUpfCarriesTheIdentityCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "forwards it over N4 to the UPF selected during the initial authentication", done := true }
  broken := { roles := ["SMF"], deed := "forwards it over N4 to the UPF selected during the initial authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameUpfCarriesTheIdentity.watch : Watch sameUpfCarriesTheIdentity where read := onOccasion "receives an EAP Response/Identity in a secondary re-authentication" sameUpfCarriesTheIdentityCases

def serverTellsTheResultCases : List SecurityCase :=
  [{ who := ["DN-AAA server"], so := ["the authentication succeeded"], deeds := ["sends EAP Success to the SMF"] },
   { who := ["DN-AAA server"], no := ["the authentication succeeded"], deeds := ["sends EAP Failure to the SMF"] }]

/-- At the end the server tells the SMF either EAP Success or EAP Failure. -/
abbrev serverTellsTheResult : Rule (SecurityStep "has the result of a secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["DN-AAA server"]
  applies x := x.inCase serverTellsTheResultCases
  demands x := x.done = true
  respected := { roles := ["DN-AAA server"], facts := [("the authentication succeeded", true)], deed := "sends EAP Success to the SMF", done := true }
  broken := { roles := ["DN-AAA server"], facts := [("the authentication succeeded", true)], deed := "sends EAP Success to the SMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverTellsTheResult.watch : Watch serverTellsTheResult where read := onOccasion "has the result of a secondary re-authentication" serverTellsTheResultCases

def serverTellsNoWrongResultCases : List SecurityCase :=
  [{ who := ["DN-AAA server"], so := ["the authentication succeeded"], deeds := ["sends EAP Failure to the SMF"] },
   { who := ["DN-AAA server"], no := ["the authentication succeeded"], deeds := ["sends EAP Success to the SMF"] }]

/-- It is one or the other: no failure after a success, and no success after a failure. -/
abbrev serverTellsNoWrongResult : Rule (SecurityStep "has the result of a secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["DN-AAA server"]
  applies x := x.inCase serverTellsNoWrongResultCases
  demands x := x.done = false
  respected := { roles := ["DN-AAA server"], facts := [("the authentication succeeded", true)], deed := "sends EAP Failure to the SMF", done := false }
  broken := { roles := ["DN-AAA server"], facts := [("the authentication succeeded", true)], deed := "sends EAP Failure to the SMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverTellsNoWrongResult.watch : Watch serverTellsNoWrongResult where read := onOccasion "has the result of a secondary re-authentication" serverTellsNoWrongResultCases

def ueIsToldTheNewSuccessCases : List SecurityCase :=
  [{ who := ["SMF"], so := ["the authentication succeeded"], deeds := ["sends the EAP Success to the UE"] }]

/-- The SMF has an EAP Success sent to the UE. -/
abbrev ueIsToldTheNewSuccess : Rule (SecurityStep "receives the result of a secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ueIsToldTheNewSuccessCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("the authentication succeeded", true)], deed := "sends the EAP Success to the UE", done := true }
  broken := { roles := ["SMF"], facts := [("the authentication succeeded", true)], deed := "sends the EAP Success to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIsToldTheNewSuccess.watch : Watch ueIsToldTheNewSuccess where read := onOccasion "receives the result of a secondary re-authentication" ueIsToldTheNewSuccessCases

def upfIsToldTheFailureCases : List SecurityCase :=
  [{ who := ["SMF"], no := ["the authentication succeeded"], deeds := ["notifies the failure to the UPF in an N4 Session Modification"] }]

/-- A failure is told to the UPF, by a modification of the N4 session. -/
abbrev upfIsToldTheFailure : Rule (SecurityStep "receives the result of a secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase upfIsToldTheFailureCases
  demands x := x.done = true
  respected := { roles := ["SMF"], facts := [("the authentication succeeded", false)], deed := "notifies the failure to the UPF in an N4 Session Modification", done := true }
  broken := { roles := ["SMF"], facts := [("the authentication succeeded", false)], deed := "notifies the failure to the UPF in an N4 Session Modification", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfIsToldTheFailure.watch : Watch upfIsToldTheFailure where read := onOccasion "receives the result of a secondary re-authentication" upfIsToldTheFailureCases

def ueIsToldTheFailureCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["sends the EAP Failure to the UE via the AMF"] }]

/-- When this modification is complete, the SMF sends the EAP Failure to the UE through the AMF. -/
abbrev ueIsToldTheFailure : Rule (SecurityStep "has completed the N4 Session Modification after a failed secondary re-authentication") where
  sources := [⟨"33.501", "11.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ueIsToldTheFailureCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "sends the EAP Failure to the UE via the AMF", done := true }
  broken := { roles := ["SMF"], deed := "sends the EAP Failure to the UE via the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIsToldTheFailure.watch : Watch ueIsToldTheFailure where read := onOccasion "has completed the N4 Session Modification after a failed secondary re-authentication" ueIsToldTheFailureCases

def serverMayRevokeCases : List SecurityCase :=
  [{ who := ["DN-AAA server"], deeds := ["revokes the authentication and authorization of the PDU session"] }]

/-- At any time the server may take back its authentication and authorization. -/
abbrev serverMayRevoke : Rule (SecurityStep "has a PDU session with a secondary authentication") where
  sources := [⟨"33.501", "11.1.4"⟩]
  strength := .may
  actors := ["DN-AAA server"]
  applies x := x.inCase serverMayRevokeCases
  demands x := x.done = true
  respected := { roles := ["DN-AAA server"], deed := "revokes the authentication and authorization of the PDU session", done := true }
  broken := { roles := ["DN-AAA server"], deed := "revokes the authentication and authorization of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverMayRevoke.watch : Watch serverMayRevoke where read := onOccasion "has a PDU session with a secondary authentication" serverMayRevokeCases

def sessionMayBeReleasedCases : List SecurityCase :=
  [{ who := ["SMF"], deeds := ["releases the PDU session as in 23.502 4.3.4"] }]

/-- The SMF may then release the PDU session as 23.502 says. -/
abbrev sessionMayBeReleased : Rule (SecurityStep "receives from a DN-AAA server the revocation of a PDU session") where
  sources := [⟨"33.501", "11.1.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase sessionMayBeReleasedCases
  demands x := x.done = true
  respected := { roles := ["SMF"], deed := "releases the PDU session as in 23.502 4.3.4", done := true }
  broken := { roles := ["SMF"], deed := "releases the PDU session as in 23.502 4.3.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMayBeReleased.watch : Watch sessionMayBeReleased where read := onOccasion "receives from a DN-AAA server the revocation of a PDU session" sessionMayBeReleasedCases

end FiveG.Security
