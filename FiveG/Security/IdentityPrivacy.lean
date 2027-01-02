import FiveG.Security.FurtherPackets

/-! How the identity of the subscriber stays hidden: the SUCI and what calculates it, the temporary identities, the identification of a UE, and the function that finds the SUPI again (33.501 6.12).
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the concealed identity, and how it is made (33.501 6.12.1 and 6.12.2) -/

def supiGoesAsASuciCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["gives the SUCI in place of the SUPI", "handles the SUPI and its concealment as in 5 and 6.12.2"] }]

/-- Over the air, the SUPI is hidden in a SUCI, handled as clause 5 and 6.12.2 ask. -/
abbrev supiGoesAsASuci : Rule (SecurityStep "gives its permanent identifier over the air") where
  sources := [⟨"33.501", "6.12.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase supiGoesAsASuciCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "gives the SUCI in place of the SUPI", done := true }
  broken := { roles := ["UE"], deed := "gives the SUCI in place of the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiGoesAsASuci.watch : Watch supiGoesAsASuci where read := onOccasion "gives its permanent identifier over the air" supiGoesAsASuciCases

def suciUsesTheHomePublicKeyCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the null-scheme is used"], deeds := ["uses the Home Network Public Key provisioned under the control of the home network"] },
   { who := ["UE"], deeds := ["uses a protection scheme of annex C or one specified by the HPLMN"] }]

/-- The UE conceals the SUPI by a protection scheme with the public key that the home network provisioned. The scheme is one of annex C or one that the HPLMN specified. -/
abbrev suciUsesTheHomePublicKey : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase suciUsesTheHomePublicKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the null-scheme is used", false)], deed := "uses the Home Network Public Key provisioned under the control of the home network", done := true }
  broken := { roles := ["UE"], facts := [("the null-scheme is used", false)], deed := "uses the Home Network Public Key provisioned under the control of the home network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suciUsesTheHomePublicKey.watch : Watch suciUsesTheHomePublicKey where read := onOccasion "generates a SUCI" suciUsesTheHomePublicKeyCases

def schemeTakesTheSubscriberPartCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the SUPI contains an IMSI"], deeds := ["takes the MSIN of the IMSI as the scheme-input"] },
   { who := ["UE"], so := ["the SUPI takes the form of a NAI"], deeds := ["takes the username of the NAI as the scheme-input"] }]

/-- What goes into the scheme is the part of the SUPI that names the subscriber: the MSIN of an IMSI, the username of a NAI. -/
abbrev schemeTakesTheSubscriberPart : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase schemeTakesTheSubscriberPartCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the SUPI contains an IMSI", true)], deed := "takes the MSIN of the IMSI as the scheme-input", done := true }
  broken := { roles := ["UE"], facts := [("the SUPI contains an IMSI", true)], deed := "takes the MSIN of the IMSI as the scheme-input", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def schemeTakesTheSubscriberPart.watch : Watch schemeTakesTheSubscriberPart where read := onOccasion "generates a SUCI" schemeTakesTheSubscriberPartCases

def schemeOutputIsTheResultCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["executes the protection scheme with the scheme-input", "takes the output as the Scheme Output"] }]

/-- The UE runs the scheme on this input; its output is the Scheme Output of the SUCI. -/
abbrev schemeOutputIsTheResult : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase schemeOutputIsTheResultCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "executes the protection scheme with the scheme-input", done := true }
  broken := { roles := ["UE"], deed := "executes the protection scheme with the scheme-input", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def schemeOutputIsTheResult.watch : Watch schemeOutputIsTheResult where read := onOccasion "generates a SUCI" schemeOutputIsTheResultCases

def routingStaysVisibleCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["conceals the Home Network Identifier", "conceals the Routing Indicator"] }]

/-- The identifier of the home network and the Routing Indicator stay in the clear. -/
abbrev routingStaysVisible : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase routingStaysVisibleCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "conceals the Home Network Identifier", done := false }
  broken := { roles := ["UE"], deed := "conceals the Home Network Identifier", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingStaysVisible.watch : Watch routingStaysVisible where read := onOccasion "generates a SUCI" routingStaysVisibleCases

def imsiSuciHasItsFieldsCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the SUPI contains an IMSI"], deeds := ["gives the SUPI Type", "sets the Home Network Identifier to the MCC and MNC of the IMSI", "gives the Routing Indicator", "gives the Protection Scheme Identifier as in annex C", "gives the Home Network Public Key Identifier", "gives the Scheme Output"] }]

/-- The SUCI of an IMSI has six fields, in the forms of 23.003 and of annex C; the home network is named by the MCC and MNC of the IMSI. -/
abbrev imsiSuciHasItsFields : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase imsiSuciHasItsFieldsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the SUPI contains an IMSI", true)], deed := "gives the SUPI Type", done := true }
  broken := { roles := ["UE"], facts := [("the SUPI contains an IMSI", true)], deed := "gives the SUPI Type", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsiSuciHasItsFields.watch : Watch imsiSuciHasItsFields where read := onOccasion "generates a SUCI" imsiSuciHasItsFieldsCases

def naiSuciHasItsPartsCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the SUPI contains a network specific identifier"], deeds := ["gives the SUCI the format of a NAI", "sets the realm of the SUCI to the realm of the SUPI", "forms the username as in 23.003 from the SUPI Type, the Routing Indicator, the identifiers of the scheme and of the public key, and the Scheme Output"] }]

/-- The SUCI of a network specific identifier is a NAI: its realm is that of the SUPI, and its username holds the five other values in the format of 23.003. -/
abbrev naiSuciHasItsParts : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase naiSuciHasItsPartsCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the SUPI contains a network specific identifier", true)], deed := "gives the SUCI the format of a NAI", done := true }
  broken := { roles := ["UE"], facts := [("the SUPI contains a network specific identifier", true)], deed := "gives the SUCI the format of a NAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def naiSuciHasItsParts.watch : Watch naiSuciHasItsParts where read := onOccasion "generates a SUCI" naiSuciHasItsPartsCases

def nullSchemeHasItsCasesCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the Home Network Public Key is provisioned", "the priority list of protection schemes is provisioned"], no := ["it is for an unauthenticated emergency session without a 5G-GUTI to the chosen PLMN", "the home network has configured the null-scheme", "it answers an Identity Request during a registration for emergency services"], deeds := ["uses the null-scheme"] }]

/-- The null-scheme serves in these cases only: an emergency session without authentication and without 5G-GUTI for the PLMN, a home network that configured it, a public key or a list of schemes that is not provisioned, and the Identity Response during an emergency registration. -/
abbrev nullSchemeHasItsCases : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩, ⟨"33.501", "6.12.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullSchemeHasItsCasesCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the Home Network Public Key is provisioned", true), ("the priority list of protection schemes is provisioned", true), ("it is for an unauthenticated emergency session without a 5G-GUTI to the chosen PLMN", false), ("the home network has configured the null-scheme", false), ("it answers an Identity Request during a registration for emergency services", false)], deed := "uses the null-scheme", done := false }
  broken := { roles := ["UE"], facts := [("the Home Network Public Key is provisioned", true), ("the priority list of protection schemes is provisioned", true), ("it is for an unauthenticated emergency session without a 5G-GUTI to the chosen PLMN", false), ("the home network has configured the null-scheme", false), ("it answers an Identity Request during a registration for emergency services", false)], deed := "uses the null-scheme", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSchemeHasItsCases.watch : Watch nullSchemeHasItsCases where read := onOccasion "generates a SUCI" nullSchemeHasItsCasesCases

def missingDataMeanTheNullSchemeCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the ME calculates the SUCI"], no := ["the Home Network Public Key is provisioned"], deeds := ["uses the null-scheme"] },
   { who := ["ME"], so := ["the ME calculates the SUCI"], no := ["the priority list of protection schemes is provisioned"], deeds := ["uses the null-scheme"] },
   { who := ["UE"], so := ["it answers an Identity Request during a registration for emergency services"], deeds := ["uses the null-scheme"] }]

/-- The ME uses the null-scheme when the USIM lacks the public key or the list of schemes, and the UE uses it when it answers an Identity Request during an emergency registration. -/
abbrev missingDataMeanTheNullScheme : Rule (SecurityStep "generates a SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩, ⟨"33.501", "6.12.4"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase missingDataMeanTheNullSchemeCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the ME calculates the SUCI", true), ("the Home Network Public Key is provisioned", false)], deed := "uses the null-scheme", done := true }
  broken := { roles := ["ME"], facts := [("the ME calculates the SUCI", true), ("the Home Network Public Key is provisioned", false)], deed := "uses the null-scheme", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingDataMeanTheNullScheme.watch : Watch missingDataMeanTheNullScheme where read := onOccasion "generates a SUCI" missingDataMeanTheNullSchemeCases

/-! ## where the SUCI goes, and who calculates it (33.501 6.12.2) -/

def messageIncludesASuciCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is a Registration Request of type initial registration"], no := ["the UE has a 5G-GUTI for this PLMN"], deeds := ["includes a SUCI"] },
   { who := ["UE"], so := ["it is an Identity Response to a request for the permanent identifier"], no := ["it is a Registration Request of type initial registration"], deeds := ["includes a SUCI"] },
   { who := ["UE"], so := ["it is a De-Registration Request during an initial registration whose accept with a 5G-GUTI did not come"], deeds := ["includes the SUCI used in the initial registration"] }]

/-- A SUCI goes in an initial registration without 5G-GUTI for the PLMN, in the answer to a request for the permanent identity, and in the de-registration that interrupts an initial registration before its accept; there it is the SUCI of this registration. -/
abbrev messageIncludesASuci : Rule (SecurityStep "sends a 5G NAS message") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase messageIncludesASuciCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is a Registration Request of type initial registration", true), ("the UE has a 5G-GUTI for this PLMN", false)], deed := "includes a SUCI", done := true }
  broken := { roles := ["UE"], facts := [("it is a Registration Request of type initial registration", true), ("the UE has a 5G-GUTI for this PLMN", false)], deed := "includes a SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messageIncludesASuci.watch : Watch messageIncludesASuci where read := onSeenOccasion "sends a 5G NAS message" messageIncludesASuciCases

def otherMessagesHaveNoSuciCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is a Registration Request of type initial registration", "the UE has a 5G-GUTI for this PLMN"], deeds := ["includes a SUCI"] },
   { who := ["UE"], no := ["it is a Registration Request of type initial registration", "it is an Identity Response to a request for the permanent identifier", "it is a De-Registration Request during an initial registration whose accept with a 5G-GUTI did not come", "it is a Registration Request for emergency services"], deeds := ["includes a SUCI"] }]

/-- No other NAS message holds a SUCI, nor does an initial registration of a UE that has a 5G-GUTI for the PLMN. A registration for emergency services is left aside: the text lets the UE generate a SUCI for it. -/
abbrev otherMessagesHaveNoSuci : Rule (SecurityStep "sends a 5G NAS message") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase otherMessagesHaveNoSuciCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it is a Registration Request of type initial registration", true), ("the UE has a 5G-GUTI for this PLMN", true)], deed := "includes a SUCI", done := false }
  broken := { roles := ["UE"], facts := [("it is a Registration Request of type initial registration", true), ("the UE has a 5G-GUTI for this PLMN", true)], deed := "includes a SUCI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherMessagesHaveNoSuci.watch : Watch otherMessagesHaveNoSuci where read := onSeenOccasion "sends a 5G NAS message" otherMessagesHaveNoSuciCases

def usimKeepsItsParametersCases : List SecurityCase :=
  [{ who := ["USIM"], so := ["the operator decided that the USIM calculates the SUCI"], deeds := ["gives the ME the Home Network Public Key Identifier", "gives the ME the Home Network Public Key", "gives the ME the Protection Scheme Identifier", "gives the ME another parameter for the calculation of the SUCI"] }]

/-- A USIM that calculates the SUCI itself gives the ME no parameter for it. -/
abbrev usimKeepsItsParameters : Rule (SecurityStep "is read by the ME for the calculation of the SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase usimKeepsItsParametersCases
  demands x := x.done = false
  respected := { roles := ["USIM"], facts := [("the operator decided that the USIM calculates the SUCI", true)], deed := "gives the ME the Home Network Public Key Identifier", done := false }
  broken := { roles := ["USIM"], facts := [("the operator decided that the USIM calculates the SUCI", true)], deed := "gives the ME the Home Network Public Key Identifier", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimKeepsItsParameters.watch : Watch usimKeepsItsParameters where read := onOccasion "is read by the ME for the calculation of the SUCI" usimKeepsItsParametersCases

def meForgetsTheParametersCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["deletes the SUPI Type received or cached before", "deletes the Routing Indicator received or cached before", "deletes the Home Network Public Key Identifier received or cached before", "deletes the Home Network Public Key received or cached before", "deletes the Protection Scheme Identifier received or cached before"] }]

/-- The ME deletes each parameter for the SUCI that it received or cached before. -/
abbrev meForgetsTheParameters : Rule (SecurityStep "determines that the USIM is to calculate the SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meForgetsTheParametersCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "deletes the SUPI Type received or cached before", done := true }
  broken := { roles := ["ME"], deed := "deletes the SUPI Type received or cached before", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meForgetsTheParameters.watch : Watch meForgetsTheParameters where read := onOccasion "determines that the USIM is to calculate the SUCI" meForgetsTheParametersCases

def schemesAreListedInTheUsimCases : List SecurityCase :=
  [{ who := ["USIM"], so := ["the operator decided that the ME calculates the SUCI"], deeds := ["holds an ordered priority list of the protection scheme identifiers that the operator allows", "has only protection scheme identifiers of annex C in the list", "has at least one protection scheme identifier in the list"] }]

/-- For a calculation in the ME, the home network provisions in the USIM the protection schemes that it allows, in their order of priority: at least one, and only from annex C. -/
abbrev schemesAreListedInTheUsim : Rule (SecurityStep "is provisioned for the calculation of the SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase schemesAreListedInTheUsimCases
  demands x := x.done = true
  respected := { roles := ["USIM"], facts := [("the operator decided that the ME calculates the SUCI", true)], deed := "holds an ordered priority list of the protection scheme identifiers that the operator allows", done := true }
  broken := { roles := ["USIM"], facts := [("the operator decided that the ME calculates the SUCI", true)], deed := "holds an ordered priority list of the protection scheme identifiers that the operator allows", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def schemesAreListedInTheUsim.watch : Watch schemesAreListedInTheUsim where read := onOccasion "is provisioned for the calculation of the SUCI" schemesAreListedInTheUsimCases

def usimSchemesAreProprietaryCases : List SecurityCase :=
  [{ who := ["USIM"], so := ["the operator decided that the USIM calculates the SUCI"], deeds := ["has a proprietary identifier for the protection scheme"] }]

/-- For a calculation in the USIM, the identifier of the protection scheme should be a proprietary one. -/
abbrev usimSchemesAreProprietary : Rule (SecurityStep "is provisioned for the calculation of the SUCI") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .should
  actors := ["USIM"]
  applies x := x.inCase usimSchemesAreProprietaryCases
  demands x := x.done = true
  respected := { roles := ["USIM"], facts := [("the operator decided that the USIM calculates the SUCI", true)], deed := "has a proprietary identifier for the protection scheme", done := true }
  broken := { roles := ["USIM"], facts := [("the operator decided that the USIM calculates the SUCI", true)], deed := "has a proprietary identifier for the protection scheme", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimSchemesAreProprietary.watch : Watch usimSchemesAreProprietary where read := onOccasion "is provisioned for the calculation of the SUCI" usimSchemesAreProprietaryCases

def meReadsTheUsimCases : List SecurityCase :=
  [{ who := ["ME"], deeds := ["reads the SUPI from the USIM", "reads the SUPI Type from the USIM", "reads the Routing Indicator from the USIM", "reads the Home Network Public Key Identifier from the USIM", "reads the Home Network Public Key from the USIM", "reads the list of protection scheme identifiers from the USIM"] }]

/-- The ME reads what it needs for the calculation from the USIM. -/
abbrev meReadsTheUsim : Rule (SecurityStep "is to calculate the SUCI as the operator decided") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meReadsTheUsimCases
  demands x := x.done = true
  respected := { roles := ["ME"], deed := "reads the SUPI from the USIM", done := true }
  broken := { roles := ["ME"], deed := "reads the SUPI from the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meReadsTheUsim.watch : Watch meReadsTheUsim where read := onOccasion "is to calculate the SUCI as the operator decided" meReadsTheUsimCases

def meTakesTheBestSchemeCases : List SecurityCase :=
  [{ who := ["ME"], so := ["the Home Network Public Key is provisioned", "the priority list of protection schemes is provisioned"], deeds := ["selects the supported protection scheme of highest priority in the list of the USIM"] }]

/-- Of the schemes that it supports, the ME takes the one that stands highest in the list. -/
abbrev meTakesTheBestScheme : Rule (SecurityStep "is to calculate the SUCI as the operator decided") where
  sources := [⟨"33.501", "6.12.2"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase meTakesTheBestSchemeCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("the Home Network Public Key is provisioned", true), ("the priority list of protection schemes is provisioned", true)], deed := "selects the supported protection scheme of highest priority in the list of the USIM", done := true }
  broken := { roles := ["ME"], facts := [("the Home Network Public Key is provisioned", true), ("the priority list of protection schemes is provisioned", true)], deed := "selects the supported protection scheme of highest priority in the list of the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meTakesTheBestScheme.watch : Watch meTakesTheBestScheme where read := onOccasion "is to calculate the SUCI as the operator decided" meTakesTheBestSchemeCases

/-! ## temporary identities (33.501 6.12.3) -/

def gutiWaitsForNasSecurityCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["NAS security was activated with success"], deeds := ["sends the new 5G-GUTI to the UE"] }]

/-- A new 5G-GUTI is not sent before NAS security is active. -/
abbrev gutiWaitsForNasSecurity : Rule (SecurityStep "has a new 5G-GUTI to send to a UE") where
  sources := [⟨"33.501", "6.12.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase gutiWaitsForNasSecurityCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("NAS security was activated with success", false)], deed := "sends the new 5G-GUTI to the UE", done := false }
  broken := { roles := ["AMF"], facts := [("NAS security was activated with success", false)], deed := "sends the new 5G-GUTI to the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gutiWaitsForNasSecurity.watch : Watch gutiWaitsForNasSecurity where read := onOccasion "has a new 5G-GUTI to send to a UE" gutiWaitsForNasSecurityCases

def registrationBringsANewGutiCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is of type initial registration"], deeds := ["sends the UE a new 5G-GUTI in the registration procedure"] },
   { who := ["AMF"], so := ["it is of type mobility registration update"], deeds := ["sends the UE a new 5G-GUTI in the registration procedure"] }]

/-- An initial registration and a mobility registration update each bring the UE a new 5G-GUTI. -/
abbrev registrationBringsANewGuti : Rule (SecurityStep "runs the registration procedure for a Registration Request") where
  sources := [⟨"33.501", "6.12.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase registrationBringsANewGutiCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is of type initial registration", true)], deed := "sends the UE a new 5G-GUTI in the registration procedure", done := true }
  broken := { roles := ["AMF"], facts := [("it is of type initial registration", true)], deed := "sends the UE a new 5G-GUTI in the registration procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationBringsANewGuti.watch : Watch registrationBringsANewGuti where read := onOccasion "runs the registration procedure for a Registration Request" registrationBringsANewGutiCases

def periodicUpdateBringsANewGutiCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is of type periodic registration update"], deeds := ["sends the UE a new 5G-GUTI in the registration procedure"] }]

/-- A periodic registration update should bring one as well. -/
abbrev periodicUpdateBringsANewGuti : Rule (SecurityStep "runs the registration procedure for a Registration Request") where
  sources := [⟨"33.501", "6.12.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase periodicUpdateBringsANewGutiCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is of type periodic registration update", true)], deed := "sends the UE a new 5G-GUTI in the registration procedure", done := true }
  broken := { roles := ["AMF"], facts := [("it is of type periodic registration update", true)], deed := "sends the UE a new 5G-GUTI in the registration procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicUpdateBringsANewGuti.watch : Watch periodicUpdateBringsANewGuti where read := onOccasion "runs the registration procedure for a Registration Request" periodicUpdateBringsANewGutiCases

def pagingBringsANewGutiCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is a Service Request"], deeds := ["sends the UE a new 5G-GUTI", "sends it before the NAS signalling connection is released or suspended"] },
   { who := ["AMF"], so := ["the lower layers tell that the RRC connection of a UE in 5GMM-IDLE mode with suspend indication was resumed"], deeds := ["sends the UE a new 5G-GUTI", "sends it before the NAS signalling connection is released or suspended"] }]

/-- After a paging, whether the UE answers by a Service Request or resumes its suspended connection, it gets a new 5G-GUTI before the NAS signalling connection is released or suspended. -/
abbrev pagingBringsANewGuti : Rule (SecurityStep "has the answer of a UE to a Paging message") where
  sources := [⟨"33.501", "6.12.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pagingBringsANewGutiCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is a Service Request", true)], deed := "sends the UE a new 5G-GUTI", done := true }
  broken := { roles := ["AMF"], facts := [("it is a Service Request", true)], deed := "sends the UE a new 5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingBringsANewGuti.watch : Watch pagingBringsANewGuti where read := onOccasion "has the answer of a UE to a Paging message" pagingBringsANewGutiCases

def tmsiIsUnpredictableCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["follows the best practices of unpredictable identifier generation"] }]

/-- A 5G-TMSI should be generated by the best practices for identifiers that nobody can predict. -/
abbrev tmsiIsUnpredictable : Rule (SecurityStep "generates a 5G-TMSI") where
  sources := [⟨"33.501", "6.12.3"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase tmsiIsUnpredictableCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "follows the best practices of unpredictable identifier generation", done := true }
  broken := { roles := ["AMF"], deed := "follows the best practices of unpredictable identifier generation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tmsiIsUnpredictable.watch : Watch tmsiIsUnpredictable where read := onOccasion "generates a 5G-TMSI" tmsiIsUnpredictableCases

def irntiWaitsForAsSecurityCases : List SecurityCase :=
  [{ who := ["NG-RAN"], no := ["AS security was activated with success"], deeds := ["sends the new I-RNTI to the UE"] }]

/-- A new I-RNTI is not sent before AS security is active. -/
abbrev irntiWaitsForAsSecurity : Rule (SecurityStep "has a new I-RNTI to send to a UE") where
  sources := [⟨"33.501", "6.12.3"⟩]
  strength := .must
  actors := ["NG-RAN", "gNB", "ng-eNB"]
  applies x := x.inCase irntiWaitsForAsSecurityCases
  demands x := x.done = false
  respected := { roles := ["NG-RAN"], facts := [("AS security was activated with success", false)], deed := "sends the new I-RNTI to the UE", done := false }
  broken := { roles := ["NG-RAN"], facts := [("AS security was activated with success", false)], deed := "sends the new I-RNTI to the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def irntiWaitsForAsSecurity.watch : Watch irntiWaitsForAsSecurity where read := onOccasion "has a new I-RNTI to send to a UE" irntiWaitsForAsSecurityCases

def inactiveUeGetsANewIrntiCases : List SecurityCase :=
  [{ who := ["gNB"], deeds := ["assigns the UE a new I-RNTI"] }]

/-- A gNB that sends the UE back to RRC_INACTIVE in one of these procedures assigns it a new I-RNTI. -/
abbrev inactiveUeGetsANewIrnti : Rule (SecurityStep "has a UE go to RRC_INACTIVE during an RRC Resume or RNAU procedure") where
  sources := [⟨"33.501", "6.12.3"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.inCase inactiveUeGetsANewIrntiCases
  demands x := x.done = true
  respected := { roles := ["gNB"], deed := "assigns the UE a new I-RNTI", done := true }
  broken := { roles := ["gNB"], deed := "assigns the UE a new I-RNTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveUeGetsANewIrnti.watch : Watch inactiveUeGetsANewIrnti where read := onOccasion "has a UE go to RRC_INACTIVE during an RRC Resume or RNAU procedure" inactiveUeGetsANewIrntiCases

/-! ## identification of a subscriber, and the SIDF (33.501 6.12.4 and 6.12.5) -/

def identificationMayBeUsedCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["the UE can be identified by its 5G-GUTI"], deeds := ["requests the UE to send its SUCI"] }]

/-- The serving network may ask for the SUCI when the 5G-GUTI does not identify the UE. -/
abbrev identificationMayBeUsed : Rule (SecurityStep "needs to identify a UE") where
  sources := [⟨"33.501", "6.12.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase identificationMayBeUsedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the UE can be identified by its 5G-GUTI", false)], deed := "requests the UE to send its SUCI", done := true }
  broken := { roles := ["AMF"], facts := [("the UE can be identified by its 5G-GUTI", false)], deed := "requests the UE to send its SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identificationMayBeUsed.watch : Watch identificationMayBeUsed where read := onOccasion "needs to identify a UE" identificationMayBeUsedCases

def identificationIsUsedWithoutSupiCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it can retrieve the SUPI from the 5G-GUTI of the UE"], deeds := ["requests the UE to send its SUCI"] }]

/-- It should do so above all when it cannot find the SUPI by the 5G-GUTI that the UE gave. -/
abbrev identificationIsUsedWithoutSupi : Rule (SecurityStep "needs to identify a UE") where
  sources := [⟨"33.501", "6.12.4"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase identificationIsUsedWithoutSupiCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it can retrieve the SUPI from the 5G-GUTI of the UE", false)], deed := "requests the UE to send its SUCI", done := true }
  broken := { roles := ["AMF"], facts := [("it can retrieve the SUPI from the 5G-GUTI of the UE", false)], deed := "requests the UE to send its SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identificationIsUsedWithoutSupi.watch : Watch identificationIsUsedWithoutSupi where read := onOccasion "needs to identify a UE" identificationIsUsedWithoutSupiCases

def knownUeIsNotAskedCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the UE can be identified by its 5G-GUTI", "it can retrieve the SUPI from the 5G-GUTI of the UE"], deeds := ["requests the UE to send its SUCI"] }]

/-- A UE that its 5G-GUTI identifies is not asked for its SUCI. -/
abbrev knownUeIsNotAsked : Rule (SecurityStep "needs to identify a UE") where
  sources := [⟨"33.501", "6.12.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase knownUeIsNotAskedCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("the UE can be identified by its 5G-GUTI", true), ("it can retrieve the SUPI from the 5G-GUTI of the UE", true)], deed := "requests the UE to send its SUCI", done := false }
  broken := { roles := ["AMF"], facts := [("the UE can be identified by its 5G-GUTI", true), ("it can retrieve the SUPI from the 5G-GUTI of the UE", true)], deed := "requests the UE to send its SUCI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownUeIsNotAsked.watch : Watch knownUeIsNotAsked where read := onOccasion "needs to identify a UE" knownUeIsNotAskedCases

def ueAnswersWithAFreshSuciCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["responds with an Identity Response that carries the SUCI"] },
   { who := ["UE"], no := ["it registers for emergency services", "the null-scheme is used"], deeds := ["calculates a fresh SUCI from the SUPI with the Home Network Public Key"] }]

/-- The UE calculates a fresh SUCI from its SUPI and the public key of the home network, and gives it in the Identity Response. -/
abbrev ueAnswersWithAFreshSuci : Rule (SecurityStep "receives an Identity Request for its SUCI") where
  sources := [⟨"33.501", "6.12.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAnswersWithAFreshSuciCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "responds with an Identity Response that carries the SUCI", done := true }
  broken := { roles := ["UE"], deed := "responds with an Identity Response that carries the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAnswersWithAFreshSuci.watch : Watch ueAnswersWithAFreshSuci where read := onOccasion "receives an Identity Request for its SUCI" ueAnswersWithAFreshSuciCases

def freshSucisAreLimitedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["has a mechanism that limits how often it answers an Identity Request with a fresh SUCI for a given 5G-GUTI"] }]

/-- The UE has a mechanism that bounds how often it gives out a fresh SUCI for one and the same 5G-GUTI. -/
abbrev freshSucisAreLimited : Rule (SecurityStep "declares how it protects the identity of the subscriber") where
  sources := [⟨"33.501", "6.12.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase freshSucisAreLimitedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "has a mechanism that limits how often it answers an Identity Request with a fresh SUCI for a given 5G-GUTI", done := true }
  broken := { roles := ["UE"], deed := "has a mechanism that limits how often it answers an Identity Request with a fresh SUCI for a given 5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshSucisAreLimited.watch : Watch freshSucisAreLimited where read := onOccasion "declares how it protects the identity of the subscriber" freshSucisAreLimitedCases

def amfMayAskForTheSupiCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["initiates the authentication with the AUSF as in 6.1.3 to receive the SUPI"] }]

/-- With the SUCI, the AMF may start an authentication with the AUSF, as in 6.1.3, which gives it the SUPI. -/
abbrev amfMayAskForTheSupi : Rule (SecurityStep "has received the SUCI of a UE in an Identity Response") where
  sources := [⟨"33.501", "6.12.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayAskForTheSupiCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "initiates the authentication with the AUSF as in 6.1.3 to receive the SUPI", done := true }
  broken := { roles := ["AMF"], deed := "initiates the authentication with the AUSF as in 6.1.3 to receive the SUPI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayAskForTheSupi.watch : Watch amfMayAskForTheSupi where read := onOccasion "has received the SUCI of a UE in an Identity Response" amfMayAskForTheSupiCases

def sidfFindsTheSupiCases : List SecurityCase :=
  [{ who := ["SIDF"], so := ["the requester is a network element of the home network"], deeds := ["de-conceals the SUPI from the SUCI", "does so at the UDM"] },
   { who := ["SIDF"], so := ["the requester is a network element of the home network", "the SUPI was encrypted with the Home Network Public Key"], deeds := ["decrypts the SUCI with the securely stored Home Network Private Key"] }]

/-- The SIDF gets the SUPI out of the SUCI, at the UDM, and with the private key of the home network when the public key encrypted it. -/
abbrev sidfFindsTheSupi : Rule (SecurityStep "is requested to resolve a SUCI") where
  sources := [⟨"33.501", "6.12.5"⟩]
  strength := .must
  actors := ["SIDF", "UDM"]
  applies x := x.inCase sidfFindsTheSupiCases
  demands x := x.done = true
  respected := { roles := ["SIDF"], facts := [("the requester is a network element of the home network", true)], deed := "de-conceals the SUPI from the SUCI", done := true }
  broken := { roles := ["SIDF"], facts := [("the requester is a network element of the home network", true)], deed := "de-conceals the SUPI from the SUCI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidfFindsTheSupi.watch : Watch sidfFindsTheSupi where read := onOccasion "is requested to resolve a SUCI" sidfFindsTheSupiCases

def sidfServesTheHomeNetworkOnlyCases : List SecurityCase :=
  [{ who := ["SIDF"], no := ["the requester is a network element of the home network"], deeds := ["de-conceals the SUPI from the SUCI", "grants the requester access"] }]

/-- Its access rights let only network elements of the home network ask. -/
abbrev sidfServesTheHomeNetworkOnly : Rule (SecurityStep "is requested to resolve a SUCI") where
  sources := [⟨"33.501", "6.12.5"⟩]
  strength := .must
  actors := ["SIDF", "UDM"]
  applies x := x.inCase sidfServesTheHomeNetworkOnlyCases
  demands x := x.done = false
  respected := { roles := ["SIDF"], facts := [("the requester is a network element of the home network", false)], deed := "de-conceals the SUPI from the SUCI", done := false }
  broken := { roles := ["SIDF"], facts := [("the requester is a network element of the home network", false)], deed := "de-conceals the SUPI from the SUCI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidfServesTheHomeNetworkOnly.watch : Watch sidfServesTheHomeNetworkOnly where read := onOccasion "is requested to resolve a SUCI" sidfServesTheHomeNetworkOnlyCases

def sidfHasAccessRightsCases : List SecurityCase :=
  [{ who := ["SIDF"], deeds := ["has access rights defined for its requesters"] }]

/-- Access rights to the SIDF are defined. -/
abbrev sidfHasAccessRights : Rule (SecurityStep "is set up to resolve SUCIs") where
  sources := [⟨"33.501", "6.12.5"⟩]
  strength := .must
  actors := ["SIDF", "UDM"]
  applies x := x.inCase sidfHasAccessRightsCases
  demands x := x.done = true
  respected := { roles := ["SIDF"], deed := "has access rights defined for its requesters", done := true }
  broken := { roles := ["SIDF"], deed := "has access rights defined for its requesters", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidfHasAccessRights.watch : Watch sidfHasAccessRights where read := onOccasion "is set up to resolve SUCIs" sidfHasAccessRightsCases

end FiveG.Security
