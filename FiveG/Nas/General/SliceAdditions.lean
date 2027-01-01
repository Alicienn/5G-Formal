import FiveG.Nas.General.Vocabulary

/-! More demands on security contexts, slices and the redirection to EPC (24.501 4.4.2.5, 4.6.2, 4.8.4A.2) -/
namespace FiveG.Nas

def ueProvidesForSecurity := genCause "the UE provides for the storage of its NAS security contexts"
def storesSeveralRecords := genDeed "supports more than one record of NAS security context storage, for several registrations"
def ueFillsCapabilities := genCause "the UE fills the 5GMM capability IE of a REGISTRATION REQUEST"
def supportsNssaaItself := fact "supporting network slice-specific authentication and authorization itself"
def saysItSupportsNssaa := genDeed "says there that it supports network slice-specific authentication and authorization"
def saysItLacksNssaa := genDeed "says there that it does not support network slice-specific authentication and authorization"
def nodeFeatures := genCause "the optional features of a UE or of a network are chosen"
def supportsNssaaByChoice := genDeed "supports network slice-specific authentication and authorization"
def nwGivesNsags := genCause "the AMF gives the UE an NSAG in the NSAG information"
def givesNsagId := genDeed "gives the NSAG ID of this NSAG"
def givesNsagSlices := genDeed "gives the S-NSSAIs associated with this NSAG, all of them in the configured NSSAI"
def givesNsagPriority := genDeed "gives the priority value associated with this NSAG"
def nwGivesConfiguredNssai := genCause "the AMF sends a REGISTRATION ACCEPT or a CONFIGURATION UPDATE COMMAND to a UE"
def addsTimeValidity := genDeed "gives S-NSSAI time validity information for S-NSSAIs of the configured NSSAI"
def ueFormsRequestedNssai := genCause "the UE asks in a registration procedure for an on-demand S-NSSAI"
def requestsOnDemandSlice := genDeed "includes this on-demand S-NSSAI in the requested NSSAI"
def ueSaysSliceFeatures := genCause "the UE says in a registration procedure which features of network slicing it supports"
def saysLocationValidity := genDeed "says that it supports S-NSSAI location validity information"
def nwSendsPartialLists := genCause "the AMF sends the UE its slices for an access"
def slicesForNon3gpp := fact "one whose message gives the slices for non-3GPP access"
def sendsPartlyAllowed := genDeed "gives a partially allowed NSSAI"
def sendsPartlyRejected := genDeed "gives a partially rejected NSSAI"
def nwRedirectsRequester := genCause "the network determines to redirect to EPC a UE that sent a registration or a service request"
def rejectsWithCause31 := genDeed "rejects this request with 5GMM cause #31"

def mayStoreSeveralContextsCases : List StepCase :=
  [([], [], [storesSeveralRecords])]

/-- The UE may support several records of NAS security context storage, for multiple registrations. -/
abbrev mayStoreSeveralContexts : Rule (Step ueProvidesForSecurity) where
  sources := [⟨"24.501", "4.4.2.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayStoreSeveralContextsCases
  demands x := x.done = true
  respected := { facts := [], deed := storesSeveralRecords, done := true }
  broken := { facts := [], deed := storesSeveralRecords, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStoreSeveralContexts.watch : Watch mayStoreSeveralContexts where read := fun es => onlyAbout (mayStoreSeveralContextsCases.flatMap (·.2.2)) (ueSteps ueProvidesForSecurity .whole es)

def saysNssaaSupportCases : List StepCase :=
  [([supportsNssaaItself], [], [saysItSupportsNssaa]),
   ([], [supportsNssaaItself], [saysItLacksNssaa])]

/-- The UE says in the 5GMM capability IE of the REGISTRATION REQUEST whether it supports network slice-specific authentication and authorization. -/
abbrev saysNssaaSupport : Rule (Step ueFillsCapabilities) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase saysNssaaSupportCases
  demands x := x.done = true
  respected := { facts := [(supportsNssaaItself, true)], deed := saysItSupportsNssaa, done := true }
  broken := { facts := [(supportsNssaaItself, true)], deed := saysItSupportsNssaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def saysNssaaSupport.watch : Watch saysNssaaSupport where read := fun es => onlyAbout (saysNssaaSupportCases.flatMap (·.2.2)) (ueSteps ueFillsCapabilities .whole es)

def ueMaySupportNssaaCases : List StepCase :=
  [([], [], [supportsNssaaByChoice])]

/-- Network slice-specific authentication and authorization is optional for the UE. -/
abbrev ueMaySupportNssaa : Rule (Step nodeFeatures) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMaySupportNssaaCases
  demands x := x.done = true
  respected := { facts := [], deed := supportsNssaaByChoice, done := true }
  broken := { facts := [], deed := supportsNssaaByChoice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMaySupportNssaa.watch : Watch ueMaySupportNssaa where read := fun es => onlyAbout (ueMaySupportNssaaCases.flatMap (·.2.2)) (ueSteps nodeFeatures .whole es)

/-- Network slice-specific authentication and authorization is optional for the network. -/
abbrev networkMaySupportNssaa : Rule (Step nodeFeatures) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.inCase ueMaySupportNssaaCases
  demands x := x.done = true
  respected := { facts := [], deed := supportsNssaaByChoice, done := true }
  broken := { facts := [], deed := supportsNssaaByChoice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMaySupportNssaa.watch : Watch networkMaySupportNssaa where read := fun es => onlyAbout (ueMaySupportNssaaCases.flatMap (·.2.2)) (networkSteps nodeFeatures .whole es)

def nsagHasItsPartsCases : List StepCase :=
  [([], [], [givesNsagId, givesNsagSlices, givesNsagPriority])]

/-- Each NSAG of the NSAG information that the network gives has an NSAG ID, the S-NSSAIs associated with it, which are in the configured NSSAI, and a priority value. -/
abbrev nsagHasItsParts : Rule (Step nwGivesNsags) where
  sources := [⟨"24.501", "4.6.2.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nsagHasItsPartsCases
  demands x := x.done = true
  respected := { facts := [], deed := givesNsagId, done := true }
  broken := { facts := [], deed := givesNsagId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsagHasItsParts.watch : Watch nsagHasItsParts where read := fun es => onlyAbout (nsagHasItsPartsCases.flatMap (·.2.2)) (networkSteps nwGivesNsags .whole es)

def mayGiveTimeValidityCases : List StepCase :=
  [([saidTimeValidity], [], [addsTimeValidity])]

/-- To a UE that said that it supports it, the AMF may give S-NSSAI time validity information for S-NSSAIs of the configured NSSAI, in the REGISTRATION ACCEPT or in the CONFIGURATION UPDATE COMMAND. -/
abbrev mayGiveTimeValidity : Rule (Step nwGivesConfiguredNssai) where
  sources := [⟨"24.501", "4.6.2.8"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveTimeValidityCases
  demands x := x.done = true
  respected := { facts := [(saidTimeValidity, true)], deed := addsTimeValidity, done := true }
  broken := { facts := [(saidTimeValidity, true)], deed := addsTimeValidity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveTimeValidity.watch : Watch mayGiveTimeValidity where read := fun es => onlyAbout (mayGiveTimeValidityCases.flatMap (·.2.2)) (networkSteps nwGivesConfiguredNssai .whole es)

def asksForOnDemandSliceCases : List StepCase :=
  [([], [], [requestsOnDemandSlice])]

/-- The UE includes in the requested NSSAI, in the registration procedure, the on-demand S-NSSAI that it asks for. -/
abbrev asksForOnDemandSlice : Rule (Step ueFormsRequestedNssai) where
  sources := [⟨"24.501", "4.6.2.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksForOnDemandSliceCases
  demands x := x.done = true
  respected := { facts := [], deed := requestsOnDemandSlice, done := true }
  broken := { facts := [], deed := requestsOnDemandSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksForOnDemandSlice.watch : Watch asksForOnDemandSlice where read := fun es => onlyAbout (asksForOnDemandSliceCases.flatMap (·.2.2)) (ueSteps ueFormsRequestedNssai .whole es)

def saysLocationValiditySupportCases : List StepCase :=
  [([supportsLocationValidity], [], [saysLocationValidity])]

/-- A UE that supports S-NSSAI location validity information says so in the registration procedure. -/
abbrev saysLocationValiditySupport : Rule (Step ueSaysSliceFeatures) where
  sources := [⟨"24.501", "4.6.2.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase saysLocationValiditySupportCases
  demands x := x.done = true
  respected := { facts := [(supportsLocationValidity, true)], deed := saysLocationValidity, done := true }
  broken := { facts := [(supportsLocationValidity, true)], deed := saysLocationValidity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def saysLocationValiditySupport.watch : Watch saysLocationValiditySupport where read := fun es => onlyAbout (saysLocationValiditySupportCases.flatMap (·.2.2)) (ueSteps ueSaysSliceFeatures .whole es)

def partialSlicesOnlyFor3gppCases : List StepCase :=
  [([slicesForNon3gpp], [], [sendsPartlyAllowed, sendsPartlyRejected])]

/-- The AMF gives no partially allowed and no partially rejected NSSAI for non-3GPP access: the partial network slice is a matter of 3GPP access only. -/
abbrev partialSlicesOnlyFor3gpp : Rule (Step nwSendsPartialLists) where
  sources := [⟨"24.501", "4.6.2.11"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase partialSlicesOnlyFor3gppCases
  demands x := x.done = false
  respected := { facts := [(slicesForNon3gpp, true)], deed := sendsPartlyAllowed, done := false }
  broken := { facts := [(slicesForNon3gpp, true)], deed := sendsPartlyAllowed, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialSlicesOnlyFor3gpp.watch : Watch partialSlicesOnlyFor3gpp where read := fun es => onlyAbout (partialSlicesOnlyFor3gppCases.flatMap (·.2.2)) (networkSteps nwSendsPartialLists .whole es)

def redirectsWithCause31Cases : List StepCase :=
  [([], [], [rejectsWithCause31])]

/-- To redirect to EPC a UE that sent a registration or a service request, the network rejects the request with 5GMM cause #31. -/
abbrev redirectsWithCause31 : Rule (Step nwRedirectsRequester) where
  sources := [⟨"24.501", "4.8.4A.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase redirectsWithCause31Cases
  demands x := x.done = true
  respected := { facts := [], deed := rejectsWithCause31, done := true }
  broken := { facts := [], deed := rejectsWithCause31, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectsWithCause31.watch : Watch redirectsWithCause31 where read := fun es => onlyAbout (redirectsWithCause31Cases.flatMap (·.2.2)) (networkSteps nwRedirectsRequester .whole es)

end FiveG.Nas
