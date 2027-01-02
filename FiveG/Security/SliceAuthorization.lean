import FiveG.Security.Events

/-! Which slices a UE gets, and when: after the primary authentication (33.501 16.2), after an authentication of the slice itself (NSSAA, 16.3 to 16.5), and what an AF learns of the use of a slice (16.6).
"AAA-S" is the server that authenticates for the slice, "AAA-P" a proxy before it. A "slice subject to NSSAA" is one for which such an authentication is required. The notes that advise an EAP method with privacy, or a mapping of the S-NSSAI by the NSSAAF, ask for nothing; the first is advice to those who choose the method. -/
namespace FiveG.Security

/-! ## After the primary authentication (33.501 16.2) -/

def sliceNeedsAnAuthorizationCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the home or serving PLMN authorizes it"], deeds := ["gives the UE access to the slice"] }]

/-- A UE has access to a slice by an authorization of its home or serving network, and not without it. -/
abbrev sliceNeedsAnAuthorization : Rule (SecurityStep "decides whether a UE gets access to a slice") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sliceNeedsAnAuthorizationCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the home or serving PLMN authorizes it", false)], deed := "gives the UE access to the slice", done := false }
  broken := { roles := ["AMF"], facts := [("the home or serving PLMN authorizes it", false)], deed := "gives the UE access to the slice", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceNeedsAnAuthorization.watch : Watch sliceNeedsAnAuthorization where read := onOccasion "decides whether a UE gets access to a slice" sliceNeedsAnAuthorizationCases

def sliceWaitsForTheAuthenticationCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the UE has completed the primary authentication with success"], deeds := ["grants the UE an allowed S-NSSAI"] }]

/-- An S-NSSAI is not granted to a UE before its primary authentication has succeeded. -/
abbrev sliceWaitsForTheAuthentication : Rule (SecurityStep "decides whether a UE gets access to a slice") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sliceWaitsForTheAuthenticationCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the UE has completed the primary authentication with success", false)], deed := "grants the UE an allowed S-NSSAI", done := false }
  broken := { roles := ["AMF"], facts := [("the UE has completed the primary authentication with success", false)], deed := "grants the UE an allowed S-NSSAI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceWaitsForTheAuthentication.watch : Watch sliceWaitsForTheAuthentication where read := onOccasion "decides whether a UE gets access to a slice" sliceWaitsForTheAuthenticationCases

def allowedSlicesMayComeAtTheEndCases : List SecurityCase :=
  [{ who := ["AMF", "UE"], deeds := ["receives the list of allowed S-NSSAIs"] }]

/-- At this moment the AMF and the UE can be given the list of the S-NSSAIs that the UE may use. -/
abbrev allowedSlicesMayComeAtTheEnd : Rule (SecurityStep "ends the primary authentication of a UE that asked for slices") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .may
  actors := ["AMF", "UE"]
  applies x := x.inCase allowedSlicesMayComeAtTheEndCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "receives the list of allowed S-NSSAIs", done := true }
  broken := { roles := ["AMF"], deed := "receives the list of allowed S-NSSAIs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedSlicesMayComeAtTheEnd.watch : Watch allowedSlicesMayComeAtTheEnd where read := onOccasion "ends the primary authentication of a UE that asked for slices" allowedSlicesMayComeAtTheEndCases

def ueAsksForSlicesCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["includes the list of S-NSSAIs in the Registration Request"] }]

/-- The UE lists the S-NSSAIs that it wants in its Registration Request. -/
abbrev ueAsksForSlices : Rule (SecurityStep "registers with slices of its choice") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAsksForSlicesCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "includes the list of S-NSSAIs in the Registration Request", done := true }
  broken := { roles := ["UE"], deed := "includes the list of S-NSSAIs in the Registration Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAsksForSlices.watch : Watch ueAsksForSlices where read := onOccasion "registers with slices of its choice" ueAsksForSlicesCases

def ongoingSliceIsNotAskedForCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the NSSAA procedure is ongoing for an S-NSSAI on any access type"], deeds := ["includes this S-NSSAI in the Registration Request"] }]

/-- It leaves out every one whose own authentication is under way, on whatever access that is. -/
abbrev ongoingSliceIsNotAskedFor : Rule (SecurityStep "registers with slices of its choice") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ongoingSliceIsNotAskedForCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the NSSAA procedure is ongoing for an S-NSSAI on any access type", true)], deed := "includes this S-NSSAI in the Registration Request", done := false }
  broken := { roles := ["UE"], facts := [("the NSSAA procedure is ongoing for an S-NSSAI on any access type", true)], deed := "includes this S-NSSAI in the Registration Request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ongoingSliceIsNotAskedFor.watch : Watch ongoingSliceIsNotAskedFor where read := onOccasion "registers with slices of its choice" ongoingSliceIsNotAskedForCases

def initialRequestIsAuthenticatedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is an initial Registration Request"], deeds := ["invokes the primary authentication of 6.1.2"] }]

/-- The AMF, as SEAF, runs the primary authentication for an initial request. -/
abbrev initialRequestIsAuthenticated : Rule (SecurityStep "receives a Registration Request with a list of S-NSSAIs") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase initialRequestIsAuthenticatedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is an initial Registration Request", true)], deed := "invokes the primary authentication of 6.1.2", done := true }
  broken := { roles := ["AMF"], facts := [("it is an initial Registration Request", true)], deed := "invokes the primary authentication of 6.1.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initialRequestIsAuthenticated.watch : Watch initialRequestIsAuthenticated where read := onOccasion "receives a Registration Request with a list of S-NSSAIs" initialRequestIsAuthenticatedCases

def laterRequestMaySkipItCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE has already been authenticated", "the AMF has a valid security context"], no := ["it is an initial Registration Request"], deeds := ["skips the primary authentication"] }]

/-- For a later one it may leave it out, if the UE is authenticated already and the AMF has a valid security context. -/
abbrev laterRequestMaySkipIt : Rule (SecurityStep "receives a Registration Request with a list of S-NSSAIs") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase laterRequestMaySkipItCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE has already been authenticated", true), ("the AMF has a valid security context", true), ("it is an initial Registration Request", false)], deed := "skips the primary authentication", done := true }
  broken := { roles := ["AMF"], facts := [("the UE has already been authenticated", true), ("the AMF has a valid security context", true), ("it is an initial Registration Request", false)], deed := "skips the primary authentication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterRequestMaySkipIt.watch : Watch laterRequestMaySkipIt where read := onOccasion "receives a Registration Request with a list of S-NSSAIs" laterRequestMaySkipItCases

def skippingHasItsConditionsCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is an initial Registration Request"], deeds := ["skips the primary authentication"] },
   { who := ["AMF"], no := ["the UE has already been authenticated"], deeds := ["skips the primary authentication"] },
   { who := ["AMF"], no := ["the AMF has a valid security context"], deeds := ["skips the primary authentication"] }]

/-- If one of these conditions fails, the authentication is not left out. -/
abbrev skippingHasItsConditions : Rule (SecurityStep "receives a Registration Request with a list of S-NSSAIs") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase skippingHasItsConditionsCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it is an initial Registration Request", true)], deed := "skips the primary authentication", done := false }
  broken := { roles := ["AMF"], facts := [("it is an initial Registration Request", true)], deed := "skips the primary authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def skippingHasItsConditions.watch : Watch skippingHasItsConditions where read := onOccasion "receives a Registration Request with a list of S-NSSAIs" skippingHasItsConditionsCases

def amfLooksWhichSlicesNeedMoreCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["determines for each S-NSSAI whether NSSAA is required", "uses information stored locally or from the UDM"] }]

/-- For each S-NSSAI, the AMF finds out from what it stores or from the UDM whether an authentication of the slice is required. -/
abbrev amfLooksWhichSlicesNeedMore : Rule (SecurityStep "has the requested S-NSSAIs of an authenticated UE") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfLooksWhichSlicesNeedMoreCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "determines for each S-NSSAI whether NSSAA is required", done := true }
  broken := { roles := ["AMF"], deed := "determines for each S-NSSAI whether NSSAA is required", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfLooksWhichSlicesNeedMore.watch : Watch amfLooksWhichSlicesNeedMore where read := onOccasion "has the requested S-NSSAIs of an authenticated UE" amfLooksWhichSlicesNeedMoreCases

def sliceAuthenticationMayBeOmittedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the subscription requires NSSAA for the S-NSSAI"], deeds := ["omits NSSAA"] },
   { who := ["AMF"], so := ["the UE performed NSSAA with success before, on any access type", "the earlier result is still valid"], deeds := ["omits NSSAA"] },
   { who := ["AMF"], so := ["NSSAA is ongoing for the UE"], deeds := ["omits NSSAA"] }]

/-- It may be omitted when the subscription does not require it, when an earlier success on any access is still valid, or when it is under way. -/
abbrev sliceAuthenticationMayBeOmitted : Rule (SecurityStep "decides on the NSSAA of one requested S-NSSAI") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase sliceAuthenticationMayBeOmittedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the subscription requires NSSAA for the S-NSSAI", false)], deed := "omits NSSAA", done := true }
  broken := { roles := ["AMF"], facts := [("the subscription requires NSSAA for the S-NSSAI", false)], deed := "omits NSSAA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAuthenticationMayBeOmitted.watch : Watch sliceAuthenticationMayBeOmitted where read := onOccasion "decides on the NSSAA of one requested S-NSSAI" sliceAuthenticationMayBeOmittedCases

def amfAcceptsTheRegistrationCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the Registration Accept to the UE"] }]

/-- The AMF then sends the Registration Accept. -/
abbrev amfAcceptsTheRegistration : Rule (SecurityStep "has determined which requested S-NSSAIs need NSSAA") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAcceptsTheRegistrationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the Registration Accept to the UE", done := true }
  broken := { roles := ["AMF"], deed := "sends the Registration Accept to the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAcceptsTheRegistration.watch : Watch amfAcceptsTheRegistration where read := onOccasion "has determined which requested S-NSSAIs need NSSAA" amfAcceptsTheRegistrationCases

def ueMayCompleteTheRegistrationCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends a Registration Complete"] }]

/-- The UE has the option to answer with a Registration Complete. -/
abbrev ueMayCompleteTheRegistration : Rule (SecurityStep "receives the Registration Accept after it asked for slices") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayCompleteTheRegistrationCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends a Registration Complete", done := true }
  broken := { roles := ["UE"], deed := "sends a Registration Complete", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayCompleteTheRegistration.watch : Watch ueMayCompleteTheRegistration where read := onOccasion "receives the Registration Accept after it asked for slices" ueMayCompleteTheRegistrationCases

def requiredSliceAuthenticationRunsCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["NSSAA is required for an S-NSSAI"], deeds := ["executes the NSSAA procedure of 16.3 for the S-NSSAI"] }]

/-- The EAP procedure of 16.3 is run for each S-NSSAI found to need it. -/
abbrev requiredSliceAuthenticationRuns : Rule (SecurityStep "has sent the Registration Accept to a UE that asked for slices") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase requiredSliceAuthenticationRunsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("NSSAA is required for an S-NSSAI", true)], deed := "executes the NSSAA procedure of 16.3 for the S-NSSAI", done := true }
  broken := { roles := ["AMF"], facts := [("NSSAA is required for an S-NSSAI", true)], deed := "executes the NSSAA procedure of 16.3 for the S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredSliceAuthenticationRuns.watch : Watch requiredSliceAuthenticationRuns where read := onOccasion "has sent the Registration Accept to a UE that asked for slices" requiredSliceAuthenticationRunsCases

def ueIsToldTheSliceResultsCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends a UE Configuration Update that updates the status of the requested S-NSSAIs"] }]

/-- With the results, the AMF updates the status of the requested S-NSSAIs by a UE Configuration Update. -/
abbrev ueIsToldTheSliceResults : Rule (SecurityStep "has the results of the NSSAA procedures that followed a registration") where
  sources := [⟨"33.501", "16.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ueIsToldTheSliceResultsCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends a UE Configuration Update that updates the status of the requested S-NSSAIs", done := true }
  broken := { roles := ["AMF"], deed := "sends a UE Configuration Update that updates the status of the requested S-NSSAIs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIsToldTheSliceResults.watch : Watch ueIsToldTheSliceResults where read := onOccasion "has the results of the NSSAA procedures that followed a registration" ueIsToldTheSliceResultsCases

/-! ## The authentication for a slice: roles and start (33.501 16.3) -/

def sliceAuthenticationUsesEapCases : List SecurityCase :=
  [{ who := ["UE", "AAA-S"], deeds := ["uses the EAP framework of RFC 3748"] }]

/-- Between the UE and the AAA server, NSSAA uses the EAP framework of RFC 3748. -/
abbrev sliceAuthenticationUsesEap : Rule (SecurityStep "takes part in the NSSAA of a UE") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["UE", "AAA-S"]
  applies x := x.inCase sliceAuthenticationUsesEapCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the EAP framework of RFC 3748", done := true }
  broken := { roles := ["UE"], deed := "uses the EAP framework of RFC 3748", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAuthenticationUsesEap.watch : Watch sliceAuthenticationUsesEap where read := onOccasion "takes part in the NSSAA of a UE" sliceAuthenticationUsesEapCases

def amfIsTheSliceAuthenticatorCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["performs the role of the EAP Authenticator", "communicates with the AAA-S via the NSSAAF"] }]

/-- The AMF, as SEAF, is the EAP authenticator, and reaches the server through the NSSAAF. -/
abbrev amfIsTheSliceAuthenticator : Rule (SecurityStep "takes part in the NSSAA of a UE") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfIsTheSliceAuthenticatorCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "performs the role of the EAP Authenticator", done := true }
  broken := { roles := ["AMF"], deed := "performs the role of the EAP Authenticator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfIsTheSliceAuthenticator.watch : Watch amfIsTheSliceAuthenticator where read := onOccasion "takes part in the NSSAA of a UE" amfIsTheSliceAuthenticatorCases

def nssaafSpeaksAaaCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["undertakes the AAA protocol interworking with the AAA-S"] },
   { who := ["NSSAAF"], so := ["the AAA-S belongs to a third party"], deeds := ["contacts the AAA-S via an AAA-P"] }]

/-- The NSSAAF does what the AAA protocol of the server needs, and goes through a AAA-P when the server is that of a third party. -/
abbrev nssaafSpeaksAaa : Rule (SecurityStep "takes part in the NSSAA of a UE") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafSpeaksAaaCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "undertakes the AAA protocol interworking with the AAA-S", done := true }
  broken := { roles := ["NSSAAF"], deed := "undertakes the AAA protocol interworking with the AAA-S", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafSpeaksAaa.watch : Watch nssaafSpeaksAaa where read := onOccasion "takes part in the NSSAA of a UE" nssaafSpeaksAaaCases

def sliceCredentialsAreOtherCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["uses its 3GPP subscription credentials for NSSAA"] }]

/-- The user ID and the credentials are not those of the 3GPP subscription. -/
abbrev sliceCredentialsAreOther : Rule (SecurityStep "takes part in the NSSAA of a UE") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sliceCredentialsAreOtherCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "uses its 3GPP subscription credentials for NSSAA", done := false }
  broken := { roles := ["UE"], deed := "uses its 3GPP subscription credentials for NSSAA", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceCredentialsAreOther.watch : Watch sliceCredentialsAreOther where read := onOccasion "takes part in the NSSAA of a UE" sliceCredentialsAreOtherCases

def sliceAuthenticationComesSecondCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the primary authentication of the UE has taken place"], deeds := ["starts the NSSAA procedure"] }]

/-- NSSAA has its place after the primary authentication, not before. -/
abbrev sliceAuthenticationComesSecond : Rule (SecurityStep "is about to run the NSSAA of a UE") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sliceAuthenticationComesSecondCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the primary authentication of the UE has taken place", false)], deed := "starts the NSSAA procedure", done := false }
  broken := { roles := ["AMF"], facts := [("the primary authentication of the UE has taken place", false)], deed := "starts the NSSAA procedure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceAuthenticationComesSecond.watch : Watch sliceAuthenticationComesSecond where read := onOccasion "is about to run the NSSAA of a UE" sliceAuthenticationComesSecondCases

def amfMayStartNssaaCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["triggers the start of the NSSAA procedure"] },
   { who := ["AMF"], so := ["the subscription information changed"], deeds := ["triggers the start of the NSSAA procedure"] },
   { who := ["AMF"], so := ["the AAA-S triggered it"], deeds := ["triggers the start of the NSSAA procedure"] }]

/-- The AMF may start it because the S-NSSAI requires it, because the subscription changed, or because the AAA-S asked. -/
abbrev amfMayStartNssaa : Rule (SecurityStep "has an S-NSSAI that requires NSSAA for a UE") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayStartNssaaCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "triggers the start of the NSSAA procedure", done := true }
  broken := { roles := ["AMF"], deed := "triggers the start of the NSSAA procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayStartNssaa.watch : Watch amfMayStartNssaa where read := onOccasion "has an S-NSSAI that requires NSSAA for a UE" amfMayStartNssaaCases

def earlierSliceResultMayBeFoundCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["determines from the UE context that the UE has already been authenticated for the S-NSSAI on a first access"] }]

/-- The AMF may see in the UE context that the UE went through it for some or all of these S-NSSAIs after a registration on a first access. -/
abbrev earlierSliceResultMayBeFound : Rule (SecurityStep "has to run NSSAA as a result of a registration") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase earlierSliceResultMayBeFoundCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "determines from the UE context that the UE has already been authenticated for the S-NSSAI on a first access", done := true }
  broken := { roles := ["AMF"], deed := "determines from the UE context that the UE has already been authenticated for the S-NSSAI on a first access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def earlierSliceResultMayBeFound.watch : Watch earlierSliceResultMayBeFound where read := onOccasion "has to run NSSAA as a result of a registration" earlierSliceResultMayBeFoundCases

def secondAccessMaySkipNssaaCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE has already been authenticated for the S-NSSAI on a first access", "it is a registration on a second access"], deeds := ["skips NSSAA for the S-NSSAI"] }]

/-- By the earlier result and its network policies, it may skip it for these S-NSSAIs when the UE registers on a second access. -/
abbrev secondAccessMaySkipNssaa : Rule (SecurityStep "has to run NSSAA as a result of a registration") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase secondAccessMaySkipNssaaCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE has already been authenticated for the S-NSSAI on a first access", true), ("it is a registration on a second access", true)], deed := "skips NSSAA for the S-NSSAI", done := true }
  broken := { roles := ["AMF"], facts := [("the UE has already been authenticated for the S-NSSAI on a first access", true), ("it is a registration on a second access", true)], deed := "skips NSSAA for the S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondAccessMaySkipNssaa.watch : Watch secondAccessMaySkipNssaa where read := onOccasion "has to run NSSAA as a result of a registration" secondAccessMaySkipNssaaCases

def accessIsChosenByPolicyCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["S-NSSAIs that require NSSAA are in the Allowed NSSAI for each Access Type"], deeds := ["selects the Access Type for NSSAA based on network policies"] }]

/-- If such S-NSSAIs are in the Allowed NSSAI of each access type, the network policies tell the AMF which access to use. -/
abbrev accessIsChosenByPolicy : Rule (SecurityStep "has to run NSSAA again for an S-NSSAI, asked by the AAA server, by operator policy or after a subscription change") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase accessIsChosenByPolicyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("S-NSSAIs that require NSSAA are in the Allowed NSSAI for each Access Type", true)], deed := "selects the Access Type for NSSAA based on network policies", done := true }
  broken := { roles := ["AMF"], facts := [("S-NSSAIs that require NSSAA are in the Allowed NSSAI for each Access Type", true)], deed := "selects the Access Type for NSSAA based on network policies", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessIsChosenByPolicy.watch : Watch accessIsChosenByPolicy where read := onOccasion "has to run NSSAA again for an S-NSSAI, asked by the AAA server, by operator policy or after a subscription change" accessIsChosenByPolicyCases

/-! ## The authentication for a slice: messages (33.501 16.3) -/

def amfMayAskForTheEapIdCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["requests the EAP ID for the S-NSSAI in a NAS MM Transport message with the S-NSSAI"] }]

/-- The AMF may ask the UE for its EAP ID for this S-NSSAI, in a NAS MM Transport message that has the S-NSSAI. -/
abbrev amfMayAskForTheEapId : Rule (SecurityStep "runs the NSSAA procedure for an S-NSSAI") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayAskForTheEapIdCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "requests the EAP ID for the S-NSSAI in a NAS MM Transport message with the S-NSSAI", done := true }
  broken := { roles := ["AMF"], deed := "requests the EAP ID for the S-NSSAI in a NAS MM Transport message with the S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayAskForTheEapId.watch : Watch amfMayAskForTheEapId where read := onOccasion "runs the NSSAA procedure for an S-NSSAI" amfMayAskForTheEapIdCases

def ueGivesItsEapIdCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends the EAP ID and the S-NSSAI to the AMF in a NAS MM Transport message"] }]

/-- The UE gives the AMF this EAP ID together with the S-NSSAI, in a NAS MM Transport message. -/
abbrev ueGivesItsEapId : Rule (SecurityStep "is asked for its EAP ID for an S-NSSAI") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueGivesItsEapIdCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends the EAP ID and the S-NSSAI to the AMF in a NAS MM Transport message", done := true }
  broken := { roles := ["UE"], deed := "sends the EAP ID and the S-NSSAI to the AMF in a NAS MM Transport message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueGivesItsEapId.watch : Watch ueGivesItsEapId where read := onOccasion "is asked for its EAP ID for an S-NSSAI" ueGivesItsEapIdCases

def amfPassesTheEapIdCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends an Nnssaaf_NSSAA_Authenticate Request to the NSSAAF", "includes the EAP ID Response, the GPSI and the S-NSSAI"] }]

/-- The AMF passes it to the NSSAAF with the GPSI and the S-NSSAI. -/
abbrev amfPassesTheEapId : Rule (SecurityStep "receives the EAP ID of a UE for an S-NSSAI") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfPassesTheEapIdCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends an Nnssaaf_NSSAA_Authenticate Request to the NSSAAF", done := true }
  broken := { roles := ["AMF"], deed := "sends an Nnssaaf_NSSAA_Authenticate Request to the NSSAAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfPassesTheEapId.watch : Watch amfPassesTheEapId where read := onOccasion "receives the EAP ID of a UE for an S-NSSAI" amfPassesTheEapIdCases

def nssaafRoutesTheEapIdCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["routes to the AAA-S based on the S-NSSAI"] },
   { who := ["NSSAAF"], so := ["an AAA-P is present"], deeds := ["forwards the EAP ID Response to the AAA-P"] },
   { who := ["NSSAAF"], no := ["an AAA-P is present"], deeds := ["forwards the EAP ID Response directly to the AAA-S"] }]

/-- The NSSAAF finds the server by the S-NSSAI, and sends the message to the AAA-P if there is one and to the AAA-S itself if not. -/
abbrev nssaafRoutesTheEapId : Rule (SecurityStep "receives an Nnssaaf_NSSAA_Authenticate Request with an EAP ID Response") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafRoutesTheEapIdCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "routes to the AAA-S based on the S-NSSAI", done := true }
  broken := { roles := ["NSSAAF"], deed := "routes to the AAA-S based on the S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafRoutesTheEapId.watch : Watch nssaafRoutesTheEapId where read := onOccasion "receives an Nnssaaf_NSSAA_Authenticate Request with an EAP ID Response" nssaafRoutesTheEapIdCases

def serverIsToldTheSliceCases : List SecurityCase :=
  [{ who := ["NSSAAF", "AAA-P"], deeds := ["includes the S-NSSAI and the GPSI"] }]

/-- With the message, the server gets the S-NSSAI and the GPSI. -/
abbrev serverIsToldTheSlice : Rule (SecurityStep "forwards the EAP Identity message of a UE to the AAA-S") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["NSSAAF", "AAA-P"]
  applies x := x.inCase serverIsToldTheSliceCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "includes the S-NSSAI and the GPSI", done := true }
  broken := { roles := ["NSSAAF"], deed := "includes the S-NSSAI and the GPSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverIsToldTheSlice.watch : Watch serverIsToldTheSlice where read := onOccasion "forwards the EAP Identity message of a UE to the AAA-S" serverIsToldTheSliceCases

def serverKeepsTheGpsiCases : List SecurityCase :=
  [{ who := ["AAA-S"], deeds := ["stores the GPSI in association with the EAP ID", "uses the EAP ID and the S-NSSAI to identify the UE and the slice"] }]

/-- The server stores the GPSI with the EAP ID, for a later revocation or authentication, and tells by the EAP ID and the S-NSSAI which UE and slice are meant. -/
abbrev serverKeepsTheGpsi : Rule (SecurityStep "receives the EAP Identity message of a UE as AAA-S") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AAA-S"]
  applies x := x.inCase serverKeepsTheGpsiCases
  demands x := x.done = true
  respected := { roles := ["AAA-S"], deed := "stores the GPSI in association with the EAP ID", done := true }
  broken := { roles := ["AAA-S"], deed := "stores the GPSI in association with the EAP ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverKeepsTheGpsi.watch : Watch serverKeepsTheGpsi where read := onOccasion "receives the EAP Identity message of a UE as AAA-S" serverKeepsTheGpsiCases

def sliceEapIsExchangedCases : List SecurityCase :=
  [{ who := ["UE", "AMF", "NSSAAF", "AAA-S"], deeds := ["exchanges EAP messages with the other side"] }]

/-- EAP messages then go to and from the UE, in one round or more. -/
abbrev sliceEapIsExchanged : Rule (SecurityStep "runs the EAP method of NSSAA") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["UE", "AMF", "NSSAAF", "AAA-S"]
  applies x := x.inCase sliceEapIsExchangedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "exchanges EAP messages with the other side", done := true }
  broken := { roles := ["UE"], deed := "exchanges EAP messages with the other side", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceEapIsExchanged.watch : Watch sliceEapIsExchanged where read := onOccasion "runs the EAP method of NSSAA" sliceEapIsExchangedCases

def serverTellsTheSliceResultCases : List SecurityCase :=
  [{ who := ["AAA-S"], deeds := ["delivers an EAP-Success or EAP-Failure to the NSSAAF or AAA-P", "includes the GPSI and the S-NSSAI or ENSI"] }]

/-- The server gives the result to the NSSAAF or the AAA-P, with the GPSI and with the S-NSSAI or the ENSI. -/
abbrev serverTellsTheSliceResult : Rule (SecurityStep "completes the EAP authentication of NSSAA as AAA-S") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AAA-S"]
  applies x := x.inCase serverTellsTheSliceResultCases
  demands x := x.done = true
  respected := { roles := ["AAA-S"], deed := "delivers an EAP-Success or EAP-Failure to the NSSAAF or AAA-P", done := true }
  broken := { roles := ["AAA-S"], deed := "delivers an EAP-Success or EAP-Failure to the NSSAAF or AAA-P", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverTellsTheSliceResult.watch : Watch serverTellsTheSliceResult where read := onOccasion "completes the EAP authentication of NSSAA as AAA-S" serverTellsTheSliceResultCases

def nssaafTellsTheSliceResultCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["sends an Nnssaaf_NSSAA_Authenticate Response to the AMF", "includes the EAP-Success or EAP-Failure, the S-NSSAI and the GPSI"] }]

/-- The NSSAAF gives it to the AMF, with the S-NSSAI and the GPSI. -/
abbrev nssaafTellsTheSliceResult : Rule (SecurityStep "receives the EAP-Success or EAP-Failure of NSSAA from the AAA side") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafTellsTheSliceResultCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "sends an Nnssaaf_NSSAA_Authenticate Response to the AMF", done := true }
  broken := { roles := ["NSSAAF"], deed := "sends an Nnssaaf_NSSAA_Authenticate Response to the AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafTellsTheSliceResult.watch : Watch nssaafTellsTheSliceResult where read := onOccasion "receives the EAP-Success or EAP-Failure of NSSAA from the AAA side" nssaafTellsTheSliceResultCases

def amfTellsTheUeTheSliceResultCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["transmits the EAP-Success or EAP-Failure to the UE in a NAS MM Transport message"] }]

/-- The AMF passes it to the UE in a NAS MM Transport message. -/
abbrev amfTellsTheUeTheSliceResult : Rule (SecurityStep "receives the EAP-Success or EAP-Failure of NSSAA from the NSSAAF") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfTellsTheUeTheSliceResultCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "transmits the EAP-Success or EAP-Failure to the UE in a NAS MM Transport message", done := true }
  broken := { roles := ["AMF"], deed := "transmits the EAP-Success or EAP-Failure to the UE in a NAS MM Transport message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfTellsTheUeTheSliceResult.watch : Watch amfTellsTheUeTheSliceResult where read := onOccasion "receives the EAP-Success or EAP-Failure of NSSAA from the NSSAAF" amfTellsTheUeTheSliceResultCases

def sliceResultChangesTheConfigurationCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a new Allowed NSSAI or new Rejected NSSAIs need to be delivered to the UE"], deeds := ["initiates the UE Configuration Update procedure for each Access Type"] },
   { who := ["AMF"], so := ["AMF re-allocation is required"], deeds := ["initiates the UE Configuration Update procedure for each Access Type"] }]

/-- If the UE needs a new Allowed NSSAI or new Rejected NSSAIs, or if another AMF has to take over, a UE Configuration Update follows for each access type. -/
abbrev sliceResultChangesTheConfiguration : Rule (SecurityStep "receives the EAP-Success or EAP-Failure of NSSAA from the NSSAAF") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sliceResultChangesTheConfigurationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("a new Allowed NSSAI or new Rejected NSSAIs need to be delivered to the UE", true)], deed := "initiates the UE Configuration Update procedure for each Access Type", done := true }
  broken := { roles := ["AMF"], facts := [("a new Allowed NSSAI or new Rejected NSSAIs need to be delivered to the UE", true)], deed := "initiates the UE Configuration Update procedure for each Access Type", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceResultChangesTheConfiguration.watch : Watch sliceResultChangesTheConfiguration where read := onOccasion "receives the EAP-Success or EAP-Failure of NSSAA from the NSSAAF" sliceResultChangesTheConfigurationCases

def uncompletedNssaaIsMarkedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sets the status of the S-NSSAI in the UE context as in 29.526 so that NSSAA is executed at the next registration with it"] }]

/-- The AMF writes this in the status of the S-NSSAI, as 29.526 has it, so that the next registration with it runs the NSSAA. -/
abbrev uncompletedNssaaIsMarked : Rule (SecurityStep "cannot complete an NSSAA procedure") where
  sources := [⟨"33.501", "16.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase uncompletedNssaaIsMarkedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sets the status of the S-NSSAI in the UE context as in 29.526 so that NSSAA is executed at the next registration with it", done := true }
  broken := { roles := ["AMF"], deed := "sets the status of the S-NSSAI in the UE context as in 29.526 so that NSSAA is executed at the next registration with it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uncompletedNssaaIsMarked.watch : Watch uncompletedNssaaIsMarked where read := onOccasion "cannot complete an NSSAA procedure" uncompletedNssaaIsMarkedCases

/-! ## The server asks again or revokes (33.501 16.4, 16.5) -/

def serverAsksForTheSliceAgainCases : List SecurityCase :=
  [{ who := ["AAA-S"], deeds := ["sends a Re-Auth Request", "names the slice by S-NSSAI or ENSI and the UE by GPSI"] },
   { who := ["AAA-S"], so := ["an AAA-P is used"], deeds := ["sends the request to the AAA-P"] }]

/-- The server sends a Re-Auth Request that names the slice, by S-NSSAI or ENSI, and the UE, by GPSI. -/
abbrev serverAsksForTheSliceAgain : Rule (SecurityStep "wants a UE authenticated again for a slice, as AAA-S") where
  sources := [⟨"33.501", "16.4"⟩]
  strength := .must
  actors := ["AAA-S"]
  applies x := x.inCase serverAsksForTheSliceAgainCases
  demands x := x.done = true
  respected := { roles := ["AAA-S"], deed := "sends a Re-Auth Request", done := true }
  broken := { roles := ["AAA-S"], deed := "sends a Re-Auth Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverAsksForTheSliceAgain.watch : Watch serverAsksForTheSliceAgain where read := onOccasion "wants a UE authenticated again for a slice, as AAA-S" serverAsksForTheSliceAgainCases

def serverMayAskDirectlyCases : List SecurityCase :=
  [{ who := ["AAA-S"], no := ["an AAA-P is used"], deeds := ["sends the request directly to the NSSAAF"] }]

/-- Without a AAA-P, it may go straight to the NSSAAF. -/
abbrev serverMayAskDirectly : Rule (SecurityStep "wants a UE authenticated again for a slice, as AAA-S") where
  sources := [⟨"33.501", "16.4"⟩]
  strength := .may
  actors := ["AAA-S"]
  applies x := x.inCase serverMayAskDirectlyCases
  demands x := x.done = true
  respected := { roles := ["AAA-S"], facts := [("an AAA-P is used", false)], deed := "sends the request directly to the NSSAAF", done := true }
  broken := { roles := ["AAA-S"], facts := [("an AAA-P is used", false)], deed := "sends the request directly to the NSSAAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverMayAskDirectly.watch : Watch serverMayAskDirectly where read := onOccasion "wants a UE authenticated again for a slice, as AAA-S" serverMayAskDirectlyCases

def serverRevokesTheSliceCases : List SecurityCase :=
  [{ who := ["AAA-S"], deeds := ["sends an AAA Protocol Revoke Authorization Request", "includes the GPSI"] },
   { who := ["AAA-S"], so := ["an AAA-P is used"], deeds := ["sends the request to the AAA-P"] },
   { who := ["AAA-S"], no := ["an AAA-P is used"], deeds := ["sends the request to the NSSAAF"] }]

/-- For a revocation the server sends a Revoke Authorization Request with the GPSI, to the NSSAAF that serves it, or to the AAA-P if there is one. -/
abbrev serverRevokesTheSlice : Rule (SecurityStep "wants to revoke the authorization of a UE for a slice, as AAA-S") where
  sources := [⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["AAA-S"]
  applies x := x.inCase serverRevokesTheSliceCases
  demands x := x.done = true
  respected := { roles := ["AAA-S"], deed := "sends an AAA Protocol Revoke Authorization Request", done := true }
  broken := { roles := ["AAA-S"], deed := "sends an AAA Protocol Revoke Authorization Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverRevokesTheSlice.watch : Watch serverRevokesTheSlice where read := onOccasion "wants to revoke the authorization of a UE for a slice, as AAA-S" serverRevokesTheSliceCases

def proxyRelaysTheServerCases : List SecurityCase :=
  [{ who := ["AAA-P"], deeds := ["relays the request to the NSSAAF"] }]

/-- The AAA-P relays either request to the NSSAAF. -/
abbrev proxyRelaysTheServer : Rule (SecurityStep "receives a request of the AAA-S for a new authentication or a revocation, as AAA-P") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["AAA-P"]
  applies x := x.inCase proxyRelaysTheServerCases
  demands x := x.done = true
  respected := { roles := ["AAA-P"], deed := "relays the request to the NSSAAF", done := true }
  broken := { roles := ["AAA-P"], deed := "relays the request to the NSSAAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyRelaysTheServer.watch : Watch proxyRelaysTheServer where read := onOccasion "receives a request of the AAA-S for a new authentication or a revocation, as AAA-P" proxyRelaysTheServerCases

def nssaafChecksTheServerCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["checks the authorization of the AAA-S against the local configuration of AAA-S address per S-NSSAI"] }]

/-- The NSSAAF looks in its configuration, which has the address of the AAA-S of each S-NSSAI, whether this server may ask. -/
abbrev nssaafChecksTheServer : Rule (SecurityStep "receives a request of the AAA-S for a new authentication or a revocation") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafChecksTheServerCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "checks the authorization of the AAA-S against the local configuration of AAA-S address per S-NSSAI", done := true }
  broken := { roles := ["NSSAAF"], deed := "checks the authorization of the AAA-S against the local configuration of AAA-S address per S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafChecksTheServer.watch : Watch nssaafChecksTheServer where read := onOccasion "receives a request of the AAA-S for a new authentication or a revocation" nssaafChecksTheServerCases

def nssaafLooksForTheAmfCases : List SecurityCase :=
  [{ who := ["NSSAAF"], so := ["the AAA-S is authorized"], deeds := ["requests the serving AMF from the UDM with Nudm_UECM_Get"] }]

/-- If it may, the NSSAAF asks the UDM which AMF serves the UE. -/
abbrev nssaafLooksForTheAmf : Rule (SecurityStep "has checked whether the AAA-S may ask for a new authentication or a revocation") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase nssaafLooksForTheAmfCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], facts := [("the AAA-S is authorized", true)], deed := "requests the serving AMF from the UDM with Nudm_UECM_Get", done := true }
  broken := { roles := ["NSSAAF"], facts := [("the AAA-S is authorized", true)], deed := "requests the serving AMF from the UDM with Nudm_UECM_Get", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssaafLooksForTheAmf.watch : Watch nssaafLooksForTheAmf where read := onOccasion "has checked whether the AAA-S may ask for a new authentication or a revocation" nssaafLooksForTheAmfCases

def foreignServerIsNotFollowedCases : List SecurityCase :=
  [{ who := ["NSSAAF"], no := ["the AAA-S is authorized"], deeds := ["requests the serving AMF from the UDM with Nudm_UECM_Get"] }]

/-- If it may not, it does not. -/
abbrev foreignServerIsNotFollowed : Rule (SecurityStep "has checked whether the AAA-S may ask for a new authentication or a revocation") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase foreignServerIsNotFollowedCases
  demands x := x.done = false
  respected := { roles := ["NSSAAF"], facts := [("the AAA-S is authorized", false)], deed := "requests the serving AMF from the UDM with Nudm_UECM_Get", done := false }
  broken := { roles := ["NSSAAF"], facts := [("the AAA-S is authorized", false)], deed := "requests the serving AMF from the UDM with Nudm_UECM_Get", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foreignServerIsNotFollowed.watch : Watch foreignServerIsNotFollowed where read := onOccasion "has checked whether the AAA-S may ask for a new authentication or a revocation" foreignServerIsNotFollowedCases

def udmNamesTheAmfCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["provides the AMF ID of the AMF serving the UE"] }]

/-- The UDM gives the ID of this AMF. -/
abbrev udmNamesTheAmf : Rule (SecurityStep "receives from the NSSAAF the request for the AMF that serves a UE") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmNamesTheAmfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "provides the AMF ID of the AMF serving the UE", done := true }
  broken := { roles := ["UDM"], deed := "provides the AMF ID of the AMF serving the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmNamesTheAmf.watch : Watch udmNamesTheAmf where read := onOccasion "receives from the NSSAAF the request for the AMF that serves a UE" udmNamesTheAmfCases

def serverIsAnsweredCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["acknowledges the request of the AAA-S"] }]

/-- Either way, the NSSAAF acknowledges the request to the AAA side. -/
abbrev serverIsAnswered : Rule (SecurityStep "knows from the UDM whether an AMF is registered for the UE that the AAA-S named") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase serverIsAnsweredCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "acknowledges the request of the AAA-S", done := true }
  broken := { roles := ["NSSAAF"], deed := "acknowledges the request of the AAA-S", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverIsAnswered.watch : Watch serverIsAnswered where read := onOccasion "knows from the UDM whether an AMF is registered for the UE that the AAA-S named" serverIsAnsweredCases

def registeredAmfIsNotifiedCases : List SecurityCase :=
  [{ who := ["NSSAAF"], so := ["an AMF is registered in the UDM", "the AAA-S asked for a new authentication"], deeds := ["notifies the AMF with Nnssaaf_NSSAA_Re-AuthenticationNotification"] },
   { who := ["NSSAAF"], so := ["an AMF is registered in the UDM", "the AAA-S asked for a revocation"], deeds := ["notifies the AMF with Nnssaaf_NSSAA_RevocationNotification"] }]

/-- It then notifies the AMF: to authenticate again for the S-NSSAI, or to revoke it. -/
abbrev registeredAmfIsNotified : Rule (SecurityStep "knows from the UDM whether an AMF is registered for the UE that the AAA-S named") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase registeredAmfIsNotifiedCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], facts := [("an AMF is registered in the UDM", true), ("the AAA-S asked for a new authentication", true)], deed := "notifies the AMF with Nnssaaf_NSSAA_Re-AuthenticationNotification", done := true }
  broken := { roles := ["NSSAAF"], facts := [("an AMF is registered in the UDM", true), ("the AAA-S asked for a new authentication", true)], deed := "notifies the AMF with Nnssaaf_NSSAA_Re-AuthenticationNotification", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredAmfIsNotified.watch : Watch registeredAmfIsNotified where read := onOccasion "knows from the UDM whether an AMF is registered for the UE that the AAA-S named" registeredAmfIsNotifiedCases

def procedureStopsWithoutAnAmfCases : List SecurityCase :=
  [{ who := ["NSSAAF"], no := ["an AMF is registered in the UDM"], deeds := ["notifies the AMF with Nnssaaf_NSSAA_Re-AuthenticationNotification", "notifies the AMF with Nnssaaf_NSSAA_RevocationNotification"] }]

/-- Without an AMF, all ends with the acknowledgement. -/
abbrev procedureStopsWithoutAnAmf : Rule (SecurityStep "knows from the UDM whether an AMF is registered for the UE that the AAA-S named") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["NSSAAF"]
  applies x := x.inCase procedureStopsWithoutAnAmfCases
  demands x := x.done = false
  respected := { roles := ["NSSAAF"], facts := [("an AMF is registered in the UDM", false)], deed := "notifies the AMF with Nnssaaf_NSSAA_Re-AuthenticationNotification", done := false }
  broken := { roles := ["NSSAAF"], facts := [("an AMF is registered in the UDM", false)], deed := "notifies the AMF with Nnssaaf_NSSAA_Re-AuthenticationNotification", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureStopsWithoutAnAmf.watch : Watch procedureStopsWithoutAnAmf where read := onOccasion "knows from the UDM whether an AMF is registered for the UE that the AAA-S named" procedureStopsWithoutAnAmfCases

def callbackMayComeFromTheNrfCases : List SecurityCase :=
  [{ who := ["NSSAAF"], deeds := ["discovers the Callback URI via the NRF"] }]

/-- The NRF is one way for the NSSAAF to find the callback URI that the AMF exposes. -/
abbrev callbackMayComeFromTheNrf : Rule (SecurityStep "needs the Callback URI of the AMF for a notification on NSSAA") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .may
  actors := ["NSSAAF"]
  applies x := x.inCase callbackMayComeFromTheNrfCases
  demands x := x.done = true
  respected := { roles := ["NSSAAF"], deed := "discovers the Callback URI via the NRF", done := true }
  broken := { roles := ["NSSAAF"], deed := "discovers the Callback URI via the NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackMayComeFromTheNrf.watch : Watch callbackMayComeFromTheNrf where read := onOccasion "needs the Callback URI of the AMF for a notification on NSSAA" callbackMayComeFromTheNrfCases

def amfAcknowledgesTheServerCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["acknowledges the notification"] }]

/-- The AMF acknowledges each of the two notifications. -/
abbrev amfAcknowledgesTheServer : Rule (SecurityStep "receives a notification of the NSSAAF on an S-NSSAI of a UE") where
  sources := [⟨"33.501", "16.4"⟩, ⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAcknowledgesTheServerCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "acknowledges the notification", done := true }
  broken := { roles := ["AMF"], deed := "acknowledges the notification", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAcknowledgesTheServer.watch : Watch amfAcknowledgesTheServer where read := onOccasion "receives a notification of the NSSAAF on an S-NSSAI of a UE" amfAcknowledgesTheServerCases

def usedSliceIsAuthenticatedAgainCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE is registered with the S-NSSAI in the Mapping Of Allowed NSSAI"], deeds := ["triggers the NSSAA procedure of 16.3 for the UE and the S-NSSAI"] }]

/-- If the S-NSSAI is in the mapping of the Allowed NSSAI, the AMF runs the procedure of 16.3 for it. -/
abbrev usedSliceIsAuthenticatedAgain : Rule (SecurityStep "receives a re-authentication notification of the NSSAAF on an S-NSSAI of a UE") where
  sources := [⟨"33.501", "16.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase usedSliceIsAuthenticatedAgainCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is registered with the S-NSSAI in the Mapping Of Allowed NSSAI", true)], deed := "triggers the NSSAA procedure of 16.3 for the UE and the S-NSSAI", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is registered with the S-NSSAI in the Mapping Of Allowed NSSAI", true)], deed := "triggers the NSSAA procedure of 16.3 for the UE and the S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usedSliceIsAuthenticatedAgain.watch : Watch usedSliceIsAuthenticatedAgain where read := onOccasion "receives a re-authentication notification of the NSSAAF on an S-NSSAI of a UE" usedSliceIsAuthenticatedAgainCases

def unusedSliceIsForgottenCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE is registered"], no := ["the UE is registered with the S-NSSAI in the Mapping Of Allowed NSSAI"], deeds := ["removes any status of the S-NSSAI kept in the UE context"] }]

/-- If the UE is registered without it, the AMF drops any status that it kept, and the next request for the S-NSSAI brings an NSSAA. -/
abbrev unusedSliceIsForgotten : Rule (SecurityStep "receives a re-authentication notification of the NSSAAF on an S-NSSAI of a UE") where
  sources := [⟨"33.501", "16.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unusedSliceIsForgottenCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE is registered", true), ("the UE is registered with the S-NSSAI in the Mapping Of Allowed NSSAI", false)], deed := "removes any status of the S-NSSAI kept in the UE context", done := true }
  broken := { roles := ["AMF"], facts := [("the UE is registered", true), ("the UE is registered with the S-NSSAI in the Mapping Of Allowed NSSAI", false)], deed := "removes any status of the S-NSSAI kept in the UE context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedSliceIsForgotten.watch : Watch unusedSliceIsForgotten where read := onOccasion "receives a re-authentication notification of the NSSAAF on an S-NSSAI of a UE" unusedSliceIsForgottenCases

def revokedSliceIsTakenAwayCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["removes any status of the S-NSSAI kept in the UE context", "sends a UE Configuration Update that revokes the S-NSSAI from the Allowed NSSAI of each Access Type with a successful NSSAA", "provides a new Allowed NSSAI without the S-NSSAI", "provides new rejected NSSAIs that include the S-NSSAI"] }]

/-- The AMF drops any status of the S-NSSAI. By a UE Configuration Update, it takes the S-NSSAI out of the Allowed NSSAI of each access on which NSSAA had succeeded for it, and puts it in the rejected ones. -/
abbrev revokedSliceIsTakenAway : Rule (SecurityStep "receives a revocation notification of the NSSAAF on an S-NSSAI of a UE") where
  sources := [⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase revokedSliceIsTakenAwayCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "removes any status of the S-NSSAI kept in the UE context", done := true }
  broken := { roles := ["AMF"], deed := "removes any status of the S-NSSAI kept in the UE context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revokedSliceIsTakenAway.watch : Watch revokedSliceIsTakenAway where read := onOccasion "receives a revocation notification of the NSSAAF on an S-NSSAI of a UE" revokedSliceIsTakenAwayCases

def defaultSliceMayReplaceItCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["a Default NSSAI exists that requires no NSSAA or for which none failed over this access"], deeds := ["provides a new Allowed NSSAI with the Default NSSAI"] }]

/-- When nothing is left for an access, the AMF may give a default NSSAI for which no NSSAA is needed, or none failed on this access. -/
abbrev defaultSliceMayReplaceIt : Rule (SecurityStep "has no S-NSSAI left in the Allowed NSSAI of an access after a revocation") where
  sources := [⟨"33.501", "16.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase defaultSliceMayReplaceItCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("a Default NSSAI exists that requires no NSSAA or for which none failed over this access", true)], deed := "provides a new Allowed NSSAI with the Default NSSAI", done := true }
  broken := { roles := ["AMF"], facts := [("a Default NSSAI exists that requires no NSSAA or for which none failed over this access", true)], deed := "provides a new Allowed NSSAI with the Default NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultSliceMayReplaceIt.watch : Watch defaultSliceMayReplaceIt where read := onOccasion "has no S-NSSAI left in the Allowed NSSAI of an access after a revocation" defaultSliceMayReplaceItCases

def noSliceBringsADeregistrationCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["a Default NSSAI exists that requires no NSSAA or for which none failed over this access"], deeds := ["executes the Network-initiated Deregistration procedure for the access", "includes the list of Rejected S-NSSAIs with their rejection cause values in the De-Registration Request"] }]

/-- Without such a default, the AMF deregisters the UE for this access, by a De-Registration Request that lists the rejected S-NSSAIs, each with its cause. -/
abbrev noSliceBringsADeregistration : Rule (SecurityStep "has no S-NSSAI left in the Allowed NSSAI of an access after a revocation") where
  sources := [⟨"33.501", "16.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noSliceBringsADeregistrationCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("a Default NSSAI exists that requires no NSSAA or for which none failed over this access", false)], deed := "executes the Network-initiated Deregistration procedure for the access", done := true }
  broken := { roles := ["AMF"], facts := [("a Default NSSAI exists that requires no NSSAA or for which none failed over this access", false)], deed := "executes the Network-initiated Deregistration procedure for the access", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSliceBringsADeregistration.watch : Watch noSliceBringsADeregistration where read := onOccasion "has no S-NSSAI left in the Allowed NSSAI of an access after a revocation" noSliceBringsADeregistrationCases

end FiveG.Security
