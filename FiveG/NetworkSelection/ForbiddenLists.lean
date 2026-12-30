import FiveG.NetworkSelection.Events

/-! The lists of forbidden areas and PLMNs: what enters them, what leaves them, and who may pass over them (23.122 3.1, 4.9.3.0). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Forbidden areas -/

/-- When the phone is informed that an area is forbidden, a location area is added to the "forbidden location areas for roaming", a tracking area to the "forbidden tracking areas for roaming". -/
abbrev areaIsListed : Rule (IdleDeed [addsTo laRoaming, addsTo taRoaming, addsTo ta5Roaming]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is laForbidden ∧ x.deed = addsTo laRoaming) ∨ (x.is taForbidden ∧ x.deed = addsTo taRoaming)
  demands x := x.done = true
  respected := { deed := addsTo laRoaming, known := [laForbidden] }
  broken := { deed := addsTo laRoaming, done := false, known := [laForbidden] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaIsListed.watch : Watch areaIsListed where read := occasions [addsTo laRoaming, addsTo taRoaming, addsTo ta5Roaming]

/-- On cause #15, the current area is added to the list of the mode in which the message was received: "forbidden location areas for roaming" in A/Gb or Iu mode, "forbidden tracking areas for roaming" in S1 mode, "5GS forbidden tracking areas for roaming" in N1 mode. A phone in SNPN access operation mode uses the list of the selected SNPN and, if it supports access to an SNPN using credentials from a credentials holder or equivalent SNPNs, of the selected entry of the "list of subscriber data" or PLMN subscription. -/
abbrev areaAfterCause15 : Rule (IdleDeed [addsTo laRoaming, addsTo taRoaming, addsTo ta5Roaming]) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (isRejected cause15) ∧ ((x.is inAGb ∨ x.is inIu) ∧ x.deed = addsTo laRoaming ∨ x.is inS1 ∧ x.deed = addsTo taRoaming ∨ x.is inN1 ∧ x.deed = addsTo ta5Roaming)
  demands x := x.done = true
  respected := { deed := addsTo laRoaming, known := [isRejected cause15, inAGb] }
  broken := { deed := addsTo laRoaming, done := false, known := [isRejected cause15, inAGb] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaAfterCause15.watch : Watch areaAfterCause15 where read := occasions [addsTo laRoaming, addsTo taRoaming, addsTo ta5Roaming]

/-- On cause #15, the phone then searches for a suitable cell in the same PLMN or, in SNPN access operation mode, in the same SNPN. -/
abbrev searchAfterCause15 : Rule (IdleDeed [sameplmnSearch]) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (isRejected cause15)
  demands x := x.done = true
  respected := { deed := sameplmnSearch, known := [isRejected cause15] }
  broken := { deed := sameplmnSearch, done := false, known := [isRejected cause15] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchAfterCause15.watch : Watch searchAfterCause15 where read := occasions [sameplmnSearch]

/-- The cell searched for after cause #15 belongs to no listed area: in A/Gb, Iu or S1 mode, none of the "forbidden location areas for roaming" or "forbidden tracking areas for roaming"; in N1 mode, none of the "5GS forbidden tracking areas for roaming". -/
abbrev areaAvoidedAfterCause15 : Rule (IdleDeed [choosesSamePlmnCell]) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is cause15In234 ∧ x.is cellInRoamingList) ∨ (x.is cause15InN1 ∧ x.is cellIn5gsRoamingList)
  demands x := x.done = false
  respected := { deed := choosesSamePlmnCell, done := false, known := [cause15In234, cellInRoamingList] }
  broken := { deed := choosesSamePlmnCell, known := [cause15In234, cellInRoamingList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaAvoidedAfterCause15.watch : Watch areaAvoidedAfterCause15 where read := occasions [choosesSamePlmnCell]

/-- The restriction of a location area is valid for the complete area, whatever its subdivision into GPRS routing areas. -/
abbrev wholeLocationArea : Rule (IdleDeed [restrictsRoutingArea]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is routingAreaOfForbiddenLa
  demands x := x.done = true
  respected := { deed := restrictsRoutingArea, known := [routingAreaOfForbiddenLa] }
  broken := { deed := restrictsRoutingArea, done := false, known := [routingAreaOfForbiddenLa] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wholeLocationArea.watch : Watch wholeLocationArea where read := occasions [restrictsRoutingArea]

def forbiddenListsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, laForbidden), (.deed, addsTo laRoaming)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, inAGb), (.cause, isRejected cause15), (.deed, addsTo laRoaming)] ++
  story 8 "ue 3" [(.fact, isUe), (.cause, isRejected cause15), (.deed, sameplmnSearch)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, cause15In234), (.fact, cellInRoamingList), (.omission, choosesSamePlmnCell)] ++
  story 15 "ue 5" [(.fact, isUe), (.fact, routingAreaOfForbiddenLa), (.deed, restrictsRoutingArea)]

def forbiddenListsSubject : Subject where
  title := "23.122: forbidden areas"
  members := [⟨areaIsListed.watch⟩, ⟨areaAfterCause15.watch⟩, ⟨searchAfterCause15.watch⟩, ⟨areaAvoidedAfterCause15.watch⟩,
    ⟨wholeLocationArea.watch⟩]
  scenario := forbiddenListsScenario
  together := Or.inr (by decide +kernel)

/-! ## PLMNs not allowed at the present location -/

/-- The cases in which cause #78 puts the PLMN in one of the two lists of places: over satellite access; or in a combination of the lower selection-priority list with selected satellite features, for a phone that supports both. -/
def placeCase (known : List Act) (list : String) : Bool :=
  if list = plmnsAtPlace then known.contains onSatelliteCell else known.contains supportsLspList && known.contains supportsSatelliteFeatures && known.contains onLspWithFeatures

/-- On an integrity protected reject with cause #78, the phone stores the PLMN in "PLMNs not allowed to operate at the present UE location" if it came from a satellite NG-RAN or satellite E-UTRAN cell; and the PLMN/access technology combination in "LSP PLMNs not allowed to operate at the present UE location" if it came from a combination of the lower selection-priority list whose SelectedSATFeature leaf is set, and the phone supports this list and these features. -/
abbrev placeIsListed : Rule (IdleDeed [addsTo plmnsAtPlace, addsTo lspPlmnsAtPlace]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (isRejected cause78) ∧ x.is integrityProtected
  demands x := x.done = placeCase x.known x.deed.name
  respected := { deed := addsTo plmnsAtPlace, known := [isRejected cause78, integrityProtected, onSatelliteCell] }
  broken := { deed := addsTo plmnsAtPlace, done := false, known := [isRejected cause78, integrityProtected, onSatelliteCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def placeIsListed.watch : Watch placeIsListed where read := occasions [addsTo plmnsAtPlace, addsTo lspPlmnsAtPlace]

/-- With such an entry, the phone starts a timer, and stores the current geographical location if it knows it, with an implementation specific distance value. -/
abbrev placeEntryContent : Rule (IdleDeed [starts placeTimer, storesPlace, storesDistance]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (isRejected cause78) ∧ x.is integrityProtected ∧ (placeCase x.known plmnsAtPlace || placeCase x.known lspPlmnsAtPlace) = true ∧ (x.deed = starts placeTimer ∨ x.is hasLocation)
  demands x := x.done = true
  respected := { deed := starts placeTimer, known := [isRejected cause78, integrityProtected, onSatelliteCell] }
  broken := { deed := starts placeTimer, done := false, known := [isRejected cause78, integrityProtected, onSatelliteCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def placeEntryContent.watch : Watch placeEntryContent where read := occasions [starts placeTimer, storesPlace, storesDistance]

/-- An entry of these two lists is deleted when its timer expires, or when the phone successfully registers to the PLMN, or to the PLMN/access technology combination, stored in it. -/
abbrev placeEntryEnds : Rule (IdleDeed [removesFrom plmnsAtPlace, removesFrom lspPlmnsAtPlace]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (expires placeTimer) ∨ x.is registeredToEntry
  demands x := x.done = true
  respected := { deed := removesFrom plmnsAtPlace, known := [expires placeTimer] }
  broken := { deed := removesFrom plmnsAtPlace, done := false, known := [expires placeTimer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def placeEntryEnds.watch : Watch placeEntryEnds where read := occasions [removesFrom plmnsAtPlace, removesFrom lspPlmnsAtPlace]

/-- An entry of these two lists may be deleted if the current location is known, one is stored for the entry, and the distance between them is larger than the implementation specific value. An entry of the LSP list may also be deleted if it is deleted from the lower selection-priority list, or if its SelectedSATFeature leaf there is no longer set. -/
abbrev placeEntryMayEnd : Rule (IdleDeed [removesFrom plmnsAtPlace, removesFrom lspPlmnsAtPlace]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (x.is hasLocation ∧ x.is placeStored ∧ x.is farFromPlace) ∨ (x.deed = removesFrom lspPlmnsAtPlace ∧ (x.is entryLeftLspList ∨ x.is entryLostFeatures))
  demands x := x.done = true
  respected := { deed := removesFrom plmnsAtPlace, known := [hasLocation, placeStored, farFromPlace] }
  broken := { deed := removesFrom plmnsAtPlace, done := false, known := [hasLocation, placeStored, farFromPlace] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def placeEntryMayEnd.watch : Watch placeEntryMayEnd where read := occasions [removesFrom plmnsAtPlace, removesFrom lspPlmnsAtPlace]

/-- The two lists of places hold the networks that rejected the phone with cause #78: a PLMN, or a PLMN/access technology combination, enters one only on an integrity protected reject with this cause, in the case of this list (`placeCase`). -/
abbrev placeOnlyAfterReject : Rule (IdleDeed [addsTo plmnsAtPlace, addsTo lspPlmnsAtPlace]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := x.is (isRejected cause78) = true ∧ x.is integrityProtected = true ∧ placeCase x.known x.deed.name = true
  respected := { deed := addsTo plmnsAtPlace, known := [isRejected cause78, integrityProtected, onSatelliteCell] }
  broken := { deed := addsTo plmnsAtPlace, known := [isRejected cause78, onSatelliteCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def placeOnlyAfterReject.watch : Watch placeOnlyAfterReject where read := occasions [addsTo plmnsAtPlace, addsTo lspPlmnsAtPlace]

def forbiddenListsSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, integrityProtected), (.fact, onSatelliteCell), (.cause, isRejected cause78), (.deed, addsTo plmnsAtPlace)] ++
  story 6 "ue 2" [(.fact, isUe), (.fact, integrityProtected), (.fact, onSatelliteCell), (.cause, isRejected cause78), (.deed, starts placeTimer)] ++
  story 11 "ue 3" [(.fact, isUe), (.cause, expires placeTimer), (.deed, removesFrom plmnsAtPlace)] ++
  story 14 "ue 4" [(.fact, isUe), (.fact, hasLocation), (.fact, placeStored), (.fact, farFromPlace), (.deed, removesFrom plmnsAtPlace)]

def forbiddenListsSecondSubject : Subject where
  title := "23.122: PLMNs not allowed at the present location"
  members := [⟨placeIsListed.watch⟩, ⟨placeEntryContent.watch⟩, ⟨placeEntryEnds.watch⟩, ⟨placeEntryMayEnd.watch⟩, ⟨placeOnlyAfterReject.watch⟩]
  scenario := forbiddenListsSecondScenario
  together := Or.inr (by decide +kernel)

/-! ## Forbidden PLMNs -/

/-- The answers that make a VPLMN a forbidden PLMN. -/
def forbiddingCauses : List String := [plmnNotAllowed, optionNotAuthorized, servingNetworkNotAuthorized, iabNotAuthorized]
def forbidding (known : List Act) : Bool := forbiddingCauses.any fun c => known.contains (isRejected c)
/-- The conditions under which the VPLMN enters the list in the SIM. -/
def storesInSim (known : List Act) : Bool := known.contains usesT3245 || known.contains integrityProtected || !known.contains maintainsCounters || known.contains counterAtMaximum

/-- In manual or automatic mode, a VPLMN that answers a location registration with PLMN not allowed, requested service option not authorized in this PLMN, serving network not authorized, or IAB-node operation not authorized is added to the "forbidden PLMNs" in the SIM if the phone is configured to use T3245, or the message is integrity protected, or the phone maintains no PLMN-specific attempt counters, or the counter of this VPLMN has the maximum value; otherwise it is not. -/
abbrev forbiddenPlmnListed : Rule (IdleDeed [addsTo forbiddenPlmns, addsTo forbiddenForGprs]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.deed = addsTo forbiddenPlmns ∧ ¬ x.is aboutHome ∧ forbidding x.known = true
  demands x := x.done = storesInSim x.known
  respected := { deed := addsTo forbiddenPlmns, known := [isRejected plmnNotAllowed, usesT3245] }
  broken := { deed := addsTo forbiddenPlmns, done := false, known := [isRejected plmnNotAllowed, usesT3245] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenPlmnListed.watch : Watch forbiddenPlmnListed where read := occasions [addsTo forbiddenPlmns, addsTo forbiddenForGprs]

/-- Neither the "forbidden PLMNs" nor the "forbidden PLMNs for GPRS service" contains the HPLMN when the EHPLMN list is not present or is empty, or an EHPLMN when the list is present. -/
abbrev homeIsNeverForbidden : Rule (IdleDeed [addsTo forbiddenPlmns, addsTo forbiddenForGprs]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is aboutHome
  demands x := x.done = false
  respected := { deed := addsTo forbiddenPlmns, done := false, known := [isRejected plmnNotAllowed, aboutHome] }
  broken := { deed := addsTo forbiddenPlmns, known := [isRejected plmnNotAllowed, aboutHome] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeIsNeverForbidden.watch : Watch homeIsNeverForbidden where read := occasions [addsTo forbiddenPlmns, addsTo forbiddenForGprs]

/-- In manual or automatic mode, a VPLMN from which EPS services not allowed in this PLMN or GPRS services not allowed in this PLMN is received, in response to a GPRS attach, routing area update, EPS attach or tracking area update request or in a network initiated GPRS or EPS detach request, is added to the "forbidden PLMNs for GPRS service". -/
abbrev gprsForbiddenListed : Rule (IdleDeed [addsTo forbiddenPlmns, addsTo forbiddenForGprs]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.deed = addsTo forbiddenForGprs ∧ ¬ x.is aboutHome ∧ (x.is (isRejected gprsNotAllowedInPlmn) ∨ x.is (isRejected epsNotAllowedInPlmn))
  demands x := x.done = true
  respected := { deed := addsTo forbiddenForGprs, known := [isRejected gprsNotAllowedInPlmn] }
  broken := { deed := addsTo forbiddenForGprs, done := false, known := [isRejected gprsNotAllowedInPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gprsForbiddenListed.watch : Watch gprsForbiddenListed where read := occasions [addsTo forbiddenPlmns, addsTo forbiddenForGprs]

/-- The ME may store in its memory an extension of the "forbidden PLMNs": a VPLMN that answers with one of these causes may be stored there if the phone is not configured to use T3245, the message is not integrity protected, and the PLMN-specific attempt counter that the phone maintains for it is less than the maximum value. -/
abbrev mayUseExtension : Rule (IdleDeed [addsTo forbiddenExtension]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := forbidding x.known = true ∧ ¬ x.is aboutHome ∧ ¬ x.is usesT3245 ∧ ¬ x.is integrityProtected ∧ x.is maintainsCounters ∧ ¬ x.is counterAtMaximum
  demands x := x.done = true
  respected := { deed := addsTo forbiddenExtension, known := [isRejected plmnNotAllowed, maintainsCounters] }
  broken := { deed := addsTo forbiddenExtension, done := false, known := [isRejected plmnNotAllowed, maintainsCounters] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseExtension.watch : Watch mayUseExtension where read := occasions [addsTo forbiddenExtension]

/-- The extension holds only what the permission lets in: the phone stores a PLMN there only if it is a VPLMN that has just answered with one of these causes, while the phone is not configured to use T3245, the answer is not integrity protected, and the PLMN-specific attempt counter that it maintains for this VPLMN is below the maximum. -/
abbrev extensionOnlyThen : Rule (IdleDeed [addsTo forbiddenExtension]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.done = true
  demands x := forbidding x.known = true ∧ ¬ x.is aboutHome ∧ ¬ x.is usesT3245 ∧ ¬ x.is integrityProtected ∧ x.is maintainsCounters ∧ ¬ x.is counterAtMaximum
  respected := { deed := addsTo forbiddenExtension, known := [isRejected plmnNotAllowed, maintainsCounters] }
  broken := { deed := addsTo forbiddenExtension, known := [isRejected plmnNotAllowed, maintainsCounters, integrityProtected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extensionOnlyThen.watch : Watch extensionOnlyThen where read := occasions [addsTo forbiddenExtension]

/-- A PLMN is removed from the "forbidden PLMNs" after a successful location registration, not for disaster roaming services, that follows a subsequent manual selection of it; when T3245 expires, if the phone is configured to use it; when T3247 expires, if it is not and maintains no PLMN-specific attempt counters. If it maintains them and the counter of this PLMN is greater than zero and less than the maximum, the expiry of T3247 removes the PLMN from the list stored in memory. -/
abbrev forbiddenPlmnRemoved : Rule (IdleDeed [removesFrom forbiddenPlmns, removesFrom forbiddenExtension]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = removesFrom forbiddenPlmns ∧ ((x.is lrAccepted ∧ x.is onUserSelected ∧ ¬ x.is registeredForDisasterRoaming) ∨ (x.is (expires t3245) ∧ x.is usesT3245) ∨ (x.is (expires t3247) ∧ ¬ x.is usesT3245 ∧ ¬ x.is maintainsCounters))) ∨ (x.deed = removesFrom forbiddenExtension ∧ x.is (expires t3247) ∧ ¬ x.is usesT3245 ∧ x.is maintainsCounters ∧ x.is counterBetween)
  demands x := x.done = true
  respected := { deed := removesFrom forbiddenPlmns, known := [lrAccepted, onUserSelected] }
  broken := { deed := removesFrom forbiddenPlmns, done := false, known := [lrAccepted, onUserSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenPlmnRemoved.watch : Watch forbiddenPlmnRemoved where read := occasions [removesFrom forbiddenPlmns, removesFrom forbiddenExtension]

/-- A PLMN is removed from the "forbidden PLMNs for GPRS service" after a successful GPRS attach, routing area update, EPS attach, tracking area update or registration procedure that follows a subsequent manual selection of it; when T3245 expires, if the phone is configured to use it; when T3247 expires, if it is not, maintains PLMN-specific PS-attempt counters, and the one of this PLMN is greater than zero and less than the maximum. -/
abbrev gprsForbiddenRemoved : Rule (IdleDeed [removesFrom forbiddenForGprs]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is psProcedureSucceeds ∧ x.is onUserSelected) ∨ (x.is (expires t3245) ∧ x.is usesT3245) ∨ (x.is (expires t3247) ∧ ¬ x.is usesT3245 ∧ x.is maintainsPsCounters ∧ x.is psCounterBetween)
  demands x := x.done = true
  respected := { deed := removesFrom forbiddenForGprs, known := [psProcedureSucceeds, onUserSelected] }
  broken := { deed := removesFrom forbiddenForGprs, done := false, known := [psProcedureSucceeds, onUserSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gprsForbiddenRemoved.watch : Watch gprsForbiddenRemoved where read := occasions [removesFrom forbiddenForGprs]

/-- A phone attaching or attached for emergency bearer services or for access to RLOS, registering or registered for emergency services, or registered for disaster roaming services under the criteria of 4.4.3.1.1, may access PLMNs of the "forbidden PLMNs" and of the "forbidden PLMNs for GPRS service". One registering or registered for emergency services may access the SNPNs of its lists of temporarily and permanently forbidden SNPNs, those for localized services and for onboarding services included. -/
abbrev emergencyPassesOver : Rule (IdleDeed (accessesDespite forbiddenPlmns :: accessesDespite forbiddenForGprs :: snpnForbiddenLists.map accessesDespite)) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is emergencyRegistration ∨ (x.deed ∉ snpnForbiddenLists.map accessesDespite ∧ (x.is emergencyBearer ∨ x.is rlosBearer ∨ (x.is registeredForDisasterRoaming ∧ x.is disasterCriteria)))
  demands x := x.done = true
  respected := { deed := accessesDespite forbiddenPlmns, known := [emergencyBearer] }
  broken := { deed := accessesDespite forbiddenPlmns, done := false, known := [emergencyBearer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyPassesOver.watch : Watch emergencyPassesOver where read := occasions (accessesDespite forbiddenPlmns :: accessesDespite forbiddenForGprs :: snpnForbiddenLists.map accessesDespite)

/-- As a result of such an access, the phone removes no entry from these lists. -/
abbrev emergencyRemovesNothing : Rule (IdleDeed (removesAfterAccess forbiddenPlmns :: removesAfterAccess forbiddenForGprs :: snpnForbiddenLists.map removesAfterAccess)) where
  sources := [⟨"23.122", "3.1"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is emergencyBearer ∨ x.is rlosBearer ∨ x.is emergencyRegistration ∨ x.is registeredForDisasterRoaming
  demands x := x.done = false
  respected := { deed := removesAfterAccess forbiddenPlmns, done := false, known := [emergencyBearer] }
  broken := { deed := removesAfterAccess forbiddenPlmns, known := [emergencyBearer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyRemovesNothing.watch : Watch emergencyRemovesNothing where read := occasions (removesAfterAccess forbiddenPlmns :: removesAfterAccess forbiddenForGprs :: snpnForbiddenLists.map removesAfterAccess)

/-- In A/Gb mode, an ME that does not support SoLSA may consider a cell with the escape PLMN code to be part of a forbidden PLMN. -/
abbrev escapePlmn : Rule (IdleDeed [takesEscapeAsForbidden]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ ¬ x.is supportsSolsa ∧ x.is escapeCode
  demands x := x.done = true
  respected := { deed := takesEscapeAsForbidden, known := [inAGb, escapeCode] }
  broken := { deed := takesEscapeAsForbidden, done := false, known := [inAGb, escapeCode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def escapePlmn.watch : Watch escapePlmn where read := occasions [takesEscapeAsForbidden]

/-- Each UE capable of S101 mode keeps a list "forbidden PLMNs for attach in S101 mode". -/
abbrev s101ListKept : Rule (IdleDeed [maintains forbiddenInS101]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is s101Capable
  demands x := x.done = true
  respected := { deed := maintains forbiddenInS101, known := [s101Capable] }
  broken := { deed := maintains forbiddenInS101, done := false, known := [s101Capable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def s101ListKept.watch : Watch s101ListKept where read := occasions [maintains forbiddenInS101]

/-- In GAN mode, a phone that receives Location not allowed may attempt to select another PLMN. -/
abbrev ganMayReselect : Rule (IdleDeed [otherPlmnForGan]) where
  sources := [⟨"23.122", "3.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is ganMode ∧ x.is ganLocationNotAllowed
  demands x := x.done = true
  respected := { deed := otherPlmnForGan, known := [ganLocationNotAllowed, ganMode] }
  broken := { deed := otherPlmnForGan, done := false, known := [ganLocationNotAllowed, ganMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ganMayReselect.watch : Watch ganMayReselect where read := occasions [otherPlmnForGan]

def forbiddenListsThirdScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, usesT3245), (.cause, isRejected plmnNotAllowed), (.deed, addsTo forbiddenPlmns)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, aboutHome), (.cause, isRejected plmnNotAllowed), (.omission, addsTo forbiddenPlmns)] ++
  story 9 "ue 3" [(.fact, isUe), (.cause, isRejected gprsNotAllowedInPlmn), (.deed, addsTo forbiddenForGprs)] ++
  story 12 "ue 4" [(.fact, isUe), (.fact, maintainsCounters), (.cause, isRejected plmnNotAllowed), (.deed, addsTo forbiddenExtension)] ++
  story 16 "ue 5" [(.fact, isUe), (.fact, onUserSelected), (.cause, lrAccepted), (.deed, removesFrom forbiddenPlmns)] ++
  story 20 "ue 6" [(.fact, isUe), (.fact, onUserSelected), (.cause, psProcedureSucceeds), (.deed, removesFrom forbiddenForGprs)] ++
  story 24 "ue 7" [(.fact, isUe), (.fact, emergencyBearer), (.deed, accessesDespite forbiddenPlmns)] ++
  story 27 "ue 8" [(.fact, isUe), (.fact, emergencyBearer), (.omission, removesAfterAccess forbiddenPlmns)] ++
  story 30 "ue 9" [(.fact, isUe), (.fact, inAGb), (.fact, escapeCode), (.deed, takesEscapeAsForbidden)] ++
  story 34 "ue 10" [(.fact, isUe), (.fact, s101Capable), (.deed, maintains forbiddenInS101)] ++
  story 37 "ue 11" [(.fact, isUe), (.fact, ganMode), (.cause, ganLocationNotAllowed), (.deed, otherPlmnForGan)]

def forbiddenListsThirdSubject : Subject where
  title := "23.122: forbidden PLMNs"
  members := [⟨forbiddenPlmnListed.watch⟩, ⟨homeIsNeverForbidden.watch⟩, ⟨gprsForbiddenListed.watch⟩, ⟨mayUseExtension.watch⟩, ⟨extensionOnlyThen.watch⟩,
    ⟨forbiddenPlmnRemoved.watch⟩, ⟨gprsForbiddenRemoved.watch⟩, ⟨emergencyPassesOver.watch⟩, ⟨emergencyRemovesNothing.watch⟩,
    ⟨escapePlmn.watch⟩, ⟨s101ListKept.watch⟩, ⟨ganMayReselect.watch⟩]
  scenario := forbiddenListsThirdScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
