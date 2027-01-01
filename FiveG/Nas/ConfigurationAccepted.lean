import FiveG.Nas.CommonReading
import FiveG.Nas.TransportReading

/-! What the UE does with a CONFIGURATION UPDATE COMMAND (24.501 5.4.4.3, and 5.4.4.5 for the abnormal cases). The rejected S-NSSAIs are in `UeCompletion`, the update of the "CAG information list" itself in `CagNotAllowed`: they are the same as for a DEREGISTRATION REQUEST. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## At reception -/

/-- Upon receiving a CONFIGURATION UPDATE COMMAND, a NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND, a paging indication, a NOTIFICATION or a DL NAS TRANSPORT, the UE stops T3346 if running. -/
abbrev stopsT3346WhenReached : Rule (Step endsT3346) where
  sources := [⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.6.2.2.1"⟩, ⟨"24.501", "5.6.3.2"⟩, ⟨"24.501", "5.4.7.2.1"⟩, ⟨"24.501", "5.4.5.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (runs t3346) ∧ x.concerns [stops t3346]
  demands x := x.done = true
  respected := { facts := [(runs t3346, true)], deed := stops t3346, done := true }
  broken := { facts := [(runs t3346, true)], deed := stops t3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3346WhenReached.watch : Watch stopsT3346WhenReached where read := fun es => onlyAbout [stops t3346] (ueSteps endsT3346 .whole es ++ commonSteps isUe endsT3346 es ++ transportAbout [stops t3346] isUe endsT3346 es)

/-- If the message indicates "acknowledgement requested", the UE sends a CONFIGURATION UPDATE COMPLETE. -/
abbrev completesConfiguration : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (commandSays acknowledgementRequested) ∧ x.concerns [comesToSend configurationCompleteName]
  demands x := x.done = true
  respected := { facts := [(commandSays acknowledgementRequested, true)], deed := comesToSend configurationCompleteName, done := true }
  broken := { facts := [(commandSays acknowledgementRequested, true)], deed := comesToSend configurationCompleteName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completesConfiguration.watch : Watch completesConfiguration where read := fun es => onlyAbout [comesToSend configurationCompleteName] (ueSteps (gets configurationCommandName) .whole es)

/-- Otherwise it does not answer with a CONFIGURATION UPDATE COMPLETE. Left out: one that it still owes for an earlier message. -/
abbrev completesOnlyIfAsked : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot (commandSays acknowledgementRequested) ∧ x.isNot completeOwed ∧ x.concerns [sendsKind configurationCompleteName]
  demands x := x.done = false
  respected := { facts := [(commandSays acknowledgementRequested, false), (completeOwed, false)], deed := sendsKind configurationCompleteName, done := false }
  broken := { facts := [(commandSays acknowledgementRequested, false), (completeOwed, false)], deed := sendsKind configurationCompleteName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completesOnlyIfAsked.watch : Watch completesOnlyIfAsked where read := fun es => onlyAbout [sendsKind configurationCompleteName] (ueSteps (gets configurationCommandName) .whole es)

/-! ## What becomes valid, what is stored, what is deleted -/

/-- The IE received, and what the UE considers as valid and as invalid. NITZ information is in five IEs. LADN information and extended LADN information of length zero leave nothing new that is valid. -/
def receivedIsValid : List StepCase :=
  [([carries 0x77], [], [considersNewValid guti5g, considersOldInvalid guti5g]),
   ([carries 0x54], [], [considersNewValid taiList, considersOldInvalid taiList]),
   ([carries 0x1b], [], [considersNewValid truncatedTmsi, considersOldInvalid truncatedTmsi]),
   ([carries 0x27], [], [considersNewValid serviceAreaList, considersOldInvalid serviceAreaList]),
   ([carries 0x43], [], [considersNewValid nitzInformation, considersOldInvalid nitzInformation]),
   ([carries 0x45], [], [considersNewValid nitzInformation, considersOldInvalid nitzInformation]),
   ([carries 0x46], [], [considersNewValid nitzInformation, considersOldInvalid nitzInformation]),
   ([carries 0x47], [], [considersNewValid nitzInformation, considersOldInvalid nitzInformation]),
   ([carries 0x49], [], [considersNewValid nitzInformation, considersOldInvalid nitzInformation]),
   ([carries 0x15], [], [considersNewValid allowedNssai, considersOldInvalid allowedNssai]),
   ([carries 0x31], [], [considersNewValid configuredNssai, considersOldInvalid configuredNssai]),
   ([carries 0x79], [], [considersOldInvalid ladnInformation]),
   ([commandSays (withContents ladnInformation)], [], [considersNewValid ladnInformation]),
   ([carries 0x78], [], [considersOldInvalid extendedLadn]),
   ([commandSays (withContents extendedLadn)], [], [considersNewValid extendedLadn])]

/-- The UE considers the new 5G-GUTI, TAI list, truncated 5G-S-TMSI configuration, service area list, NITZ information, LADN information, extended LADN information, allowed NSSAI for the access of the message, configured NSSAI for the registered PLMN or SNPN as valid if it receives it, and the old one as invalid. -/
abbrev considersReceivedValid : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase receivedIsValid
  demands x := x.done = true
  respected := { facts := [(carries 0x77, true)], deed := considersNewValid guti5g, done := true }
  broken := { facts := [(carries 0x77, true)], deed := considersNewValid guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def considersReceivedValid.watch : Watch considersReceivedValid where read := fun es => onlyAbout (receivedIsValid.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- The IE that is not in the message, and what then stays valid. For the service area list the text says "if any": it has to be known that there is one. -/
def keptIsValid : List StepCase :=
  [([], [carries 0x77], [considersOldValid guti5g]),
   ([], [carries 0x54], [considersOldValid taiList]),
   ([], [carries 0x1b], [considersOldValid truncatedTmsi]),
   ([], [carries 0x15], [considersOldValid allowedNssai]),
   ([], [carries 0x31], [considersOldValid configuredNssai]),
   ([hasStored serviceAreaList], [carries 0x27], [considersOldValid serviceAreaList]),
   ([], [carries 0x43, carries 0x45, carries 0x46, carries 0x47, carries 0x49], [considersOldValid nitzInformation]),
   ([], [carries 0x79], [considersOldValid ladnInformation]),
   ([], [carries 0x78], [considersOldValid extendedLadn])]

/-- Otherwise it considers the old one as valid. -/
abbrev considersOldStillValid : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keptIsValid
  demands x := x.done = true
  respected := { facts := [(carries 0x77, false)], deed := considersOldValid guti5g, done := true }
  broken := { facts := [(carries 0x77, false)], deed := considersOldValid guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def considersOldStillValid.watch : Watch considersOldStillValid where read := fun es => onlyAbout (keptIsValid.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- What the message has, with what the UE supports or is, and what the UE stores. For the discontinuous coverage maximum time offset and the T3447 value, storing is replacing the value received before. -/
def receivedIsStored : List StepCase :=
  [([carries 0x15], [], [stores allowedNssai]),
   ([carries 0x31], [], [stores configuredNssai]),
   ([carries 0x70], [], [stores nssrgInformation]),
   ([carries 0x7b], [], [stores locationValidity]),
   ([carries 0x5b], [], [stores timeValidity]),
   ([carries 0x61], [], [stores onDemandNssai]),
   ([carries 0x74], [], [stores partiallyAllowed]),
   ([carries 0x7a], [], [stores partiallyRejected]),
   ([carries 0x73], [], [stores nsagInformation]),
   ([carries 0x4c], [], [stores alternativeNssai]),
   ([carries 0x4f], [], [stores coverageOffset]),
   ([commandSays (withContents accessCategories)], [], [stores accessCategories]),
   ([carries 0x75], [snpnMode], [stores cagInformation]),
   ([carries 0x71], [snpnMode], [stores cagInformation]),
   ([carries 0x6c, supportsServiceGap], [], [stores t3447Value]),
   ([carries 0x67, supportsRacs], [nbN1], [stores radioCapabilityId]),
   ([carries 0x14, supportsMint], [], [stores roamingWaitRange]),
   ([carries 0x14, supportsMintEps], [], [stores roamingWaitRange]),
   ([carries 0x2c, supportsMint], [], [stores waitRange]),
   ([carries 0x2c, supportsMintEps], [], [stores waitRange]),
   ([commandSays (withContents utilizationInformation), supportsUtilizationControl], [], [stores utilizationWithPlmn])]

/-- The UE stores what the message gives: the NSSAIs and the information about S-NSSAIs as 4.6.2.2 says, operator-defined access category definitions for the RPLMN, the "CAG information list" and the UE radio capability ID as annex C says, the T3447 value if it indicated support for service gap control, the disaster wait ranges if it supports MINT or MINT-EPS, the access technology utilization control information with the current PLMN if it supports it. -/
abbrev storesReceived : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase receivedIsStored
  demands x := x.done = true
  respected := { facts := [(carries 0x15, true)], deed := stores allowedNssai, done := true }
  broken := { facts := [(carries 0x15, true)], deed := stores allowedNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesReceived.watch : Watch storesReceived where read := fun es => onlyAbout (receivedIsStored.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- What the message says or does not have, and what the UE deletes. The stored SUCI goes with a new 5G-GUTI. -/
def receivedDeletes : List StepCase :=
  [([carries 0x77], [], [deletes suciItem]),
   ([carries 0x31], [carries 0x70], [deletes nssrgInformation]),
   ([carries 0x31], [carries 0x7b], [deletes locationValidity]),
   ([carries 0x31], [carries 0x5b], [deletes timeValidity]),
   ([carries 0x31], [carries 0x61], [deletes onDemandNssai]),
   ([commandSays sliceSubscriptionChanged], [], [deletes otherSlicing, deletes sliceTais]),
   ([carries 0x76], [], [deletes accessCategories]),
   ([commandSays deletionRequested, supportsRacs], [nbN1], [deletes assignedRadioIds]),
   ([carries 0x13, supportsMint], [], [deletes disasterPlmns]),
   ([carries 0x13, supportsMintEps], [], [deletes disasterPlmns]),
   ([carries 0x14, supportsMint], [], [deletes roamingWaitRange]),
   ([carries 0x14, supportsMintEps], [], [deletes roamingWaitRange]),
   ([carries 0x2c, supportsMint], [], [deletes waitRange]),
   ([carries 0x2c, supportsMintEps], [], [deletes waitRange]),
   ([carries 0x63, commandSays (withoutContents utilizationInformation), supportsUtilizationControl], [], [deletes utilizationInformation]),
   ([commandSays (withoutContents lpWuspsInformation), supportsLpWusps], [], [deletes lpWuspsInformation])]

/-- The UE deletes: the stored SUCI, with a new 5G-GUTI; the NSSRG, location validity, time validity information and the on-demand NSSAI, with a new configured NSSAI that comes without them; the slicing information of the other PLMNs and SNPNs, and the forbidden tracking areas added for rejected S-NSSAIs, when the network slicing subscription changed; the operator-defined access category definitions for the RPLMN when the IE is there, with definitions or not; the network-assigned UE radio capability IDs when asked; the former list of PLMNs for disaster condition and wait ranges, if it supports MINT or MINT-EPS; the access technology utilization control or LP-WUSPS assistance information when the IE has length zero. -/
abbrev deletesOutdated : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase receivedDeletes
  demands x := x.done = true
  respected := { facts := [(carries 0x77, true)], deed := deletes suciItem, done := true }
  broken := { facts := [(carries 0x77, true)], deed := deletes suciItem, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesOutdated.watch : Watch deletesOutdated where read := fun es => onlyAbout (receivedDeletes.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- The IE that is not in the message, and what the UE then does not delete. -/
def absentKeeps : List StepCase :=
  [([], [carries 0x76], [deletes accessCategories]),
   ([], [carries 0x63], [deletes utilizationInformation])]

/-- Without the IE, the UE does not delete the operator-defined access category definitions, and maintains the access technology utilization control information. -/
abbrev keepsWithoutIe : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase absentKeeps
  demands x := x.done = false
  respected := { facts := [(carries 0x76, false)], deed := deletes accessCategories, done := false }
  broken := { facts := [(carries 0x76, false)], deed := deletes accessCategories, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsWithoutIe.watch : Watch keepsWithoutIe where read := fun es => onlyAbout (absentKeeps.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- A UE that supports MINT, MINT-EPS or both may store the "list of PLMN(s) to be used in disaster condition" received. -/
abbrev mayStoreDisasterPlmns : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is (carries 0x13) ∧ (x.is supportsMint ∨ x.is supportsMintEps) ∧ x.concerns [stores disasterPlmns]
  demands x := x.done = true
  respected := { facts := [(carries 0x13, true), (supportsMint, true)], deed := stores disasterPlmns, done := true }
  broken := { facts := [(carries 0x13, true), (supportsMint, true)], deed := stores disasterPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStoreDisasterPlmns.watch : Watch mayStoreDisasterPlmns where read := fun es => onlyAbout [stores disasterPlmns] (ueSteps (gets configurationCommandName) .whole es)

/-- What the UE already has stored, and stores for each PLMN of the registration area. -/
def storedForEach : List StepCase :=
  [([areaOfSeveralPlmns, hasStored allowedNssai], [], [storesForEach allowedNssai]),
   ([areaOfSeveralPlmns, hasStored forArea], [], [storesForEach forArea]),
   ([areaOfSeveralPlmns, hasStored forNssaa], [], [storesForEach forNssaa]),
   ([areaOfSeveralPlmns, hasStored forMaximum], [], [storesForEach forMaximum]),
   ([areaOfSeveralPlmns, hasStored pendingNssai], [], [storesForEach pendingNssai])]

/-- If the registration area contains TAIs of different PLMNs, which are equivalent PLMNs, the UE stores the allowed NSSAI, the rejected NSSAI for the current registration area, for the failed or revoked NSSAA and for the maximum number of UEs reached, and the pending NSSAI that it has in the one of each PLMN of the registration area. -/
abbrev storesForEachPlmn : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storedForEach
  demands x := x.done = true
  respected := { facts := [(areaOfSeveralPlmns, true), (hasStored allowedNssai, true)], deed := storesForEach allowedNssai, done := true }
  broken := { facts := [(areaOfSeveralPlmns, true), (hasStored allowedNssai, true)], deed := storesForEach allowedNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesForEachPlmn.watch : Watch storesForEachPlmn where read := fun es => onlyAbout (storedForEach.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- The UE stops the slice deregistration inactivity timer, if running, of an S-NSSAI which is deleted from the on-demand NSSAI. -/
abbrev stopsSliceTimer : Rule (Step (gets configurationCommandName) .slice) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (runs sliceTimer) ∧ x.is noLongerOnDemand ∧ x.concerns [stops sliceTimer]
  demands x := x.done = true
  respected := { facts := [(runs sliceTimer, true), (noLongerOnDemand, true)], deed := stops sliceTimer, done := true }
  broken := { facts := [(runs sliceTimer, true), (noLongerOnDemand, true)], deed := stops sliceTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsSliceTimer.watch : Watch stopsSliceTimer where read := fun es => onlyAbout [stops sliceTimer] (ueSteps (gets configurationCommandName) .slice es)

/-! ## What the UE does with it -/

/-- What the message has, and what the UE does with T3519 and T3447. -/
def receivedTimers : List StepCase :=
  [([carries 0x77, runs t3519], [], [stops t3519]),
   ([commandSays t3447Off, runs t3447], [], [stops t3447]),
   ([commandSays t3447Usable, supportsServiceGap], [], [usesNext t3447])]

/-- With a new 5G-GUTI, the UE stops T3519 if running. If the T3447 value is zero or deactivated, it stops T3447 if running; otherwise, if it indicated support for service gap control, it uses this value the next time that T3447 is started. -/
abbrev adaptsTimers : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase receivedTimers
  demands x := x.done = true
  respected := { facts := [(carries 0x77, true), (runs t3519, true)], deed := stops t3519, done := true }
  broken := { facts := [(carries 0x77, true), (runs t3519, true)], deed := stops t3519, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adaptsTimers.watch : Watch adaptsTimers where read := fun es => onlyAbout (receivedTimers.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- What the message has and the UE is, and what the UE indicates to its lower layers. -/
def toldToLowerLayers : List StepCase :=
  [([over .non, registered .gpp, registered .non, samePlmnOnBoth], [], [tellsLower gutiFor3gpp]),
   ([operatesAsMbsr, carries 0x5c], [], [tellsLower mbsrStatus]),
   ([supportsLpWusDisabling, commandSays wusDisabledStatus], [], [tellsLower wusDisabledStatus]),
   ([supportsLpWusDisabling], [commandSays wusDisabledStatus], [tellsLower wusEnabledStatus])]

/-- The UE provides the 5G-GUTI to the lower layer of 3GPP access if the message is sent over non-3GPP access and the UE is registered in the same PLMN over both. Operating as MBSR, it informs the lower layers of the status of MBSR authorization received. If it supports LP-WUS disabling, it indicates to them the LP-WUS status received, or "LP-WUS enabled" without this IE. -/
abbrev tellsLowerLayers : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase toldToLowerLayers
  demands x := x.done = true
  respected := { facts := [(over .non, true), (registered .gpp, true), (registered .non, true), (samePlmnOnBoth, true)], deed := tellsLower gutiFor3gpp, done := true }
  broken := { facts := [(over .non, true), (registered .gpp, true), (registered .non, true), (samePlmnOnBoth, true)], deed := tellsLower gutiFor3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsLowerLayers.watch : Watch tellsLowerLayers where read := fun es => onlyAbout (toldToLowerLayers.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- What the message has and the UE is, and what the UE passes to its upper layers. -/
def toldToUpperLayers : List StepCase :=
  [([carries 0x72], [], [tellsUpper serviceLevelContainer]),
   ([commandSays slarFailure], [], [tellsUpper serviceLevelResponse]),
   ([commandSays uasEnabled, supportsUas], [registeredForUas], [tellsUpper serviceLevelStatus])]

/-- The UE passes to the upper layers the service-level-AA container; the service-level-AA response whose SLAR field says "not successful or revoked"; and, if it supports UAS services and is not registered for them, the service status indication "UAS services enabled". -/
abbrev tellsUpperLayers : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase toldToUpperLayers
  demands x := x.done = true
  respected := { facts := [(carries 0x72, true)], deed := tellsUpper serviceLevelContainer, done := true }
  broken := { facts := [(carries 0x72, true)], deed := tellsUpper serviceLevelContainer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsUpperLayers.watch : Watch tellsUpperLayers where read := fun es => onlyAbout (toldToUpperLayers.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- What the UE uses, and what lets it do so. Without the Updated LP-WUSPS assistance information IE, it goes on with the information that it has. -/
def receivedIsUsed : List StepCase :=
  [([carries 0x1f, supportsPeips], [], [uses peipsInformation]),
   ([commandSays (withContents lpWuspsInformation), supportsLpWusps], [], [uses lpWuspsInformation]),
   ([hasStored lpWuspsInformation], [carries 0x64], [uses lpWuspsInformation])]

/-- The UE uses the PEIPS and the LP-WUSPS assistance information received if it supports it, and the LP-WUSPS assistance information that it has if the message has none. -/
abbrev usesAssistance : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase receivedIsUsed
  demands x := x.done = true
  respected := { facts := [(carries 0x1f, true), (supportsPeips, true)], deed := uses peipsInformation, done := true }
  broken := { facts := [(carries 0x1f, true), (supportsPeips, true)], deed := uses peipsInformation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesAssistance.watch : Watch usesAssistance where read := fun es => onlyAbout (receivedIsUsed.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- It stops the use of LP-WUSPS assistance information if the IE has length zero. -/
abbrev stopsUsingLpWusps : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (carries 0x64) ∧ x.is (commandSays (withoutContents lpWuspsInformation)) ∧ x.is supportsLpWusps ∧ x.isNot (commandSays (withContents lpWuspsInformation)) ∧ x.concerns [uses lpWuspsInformation]
  demands x := x.done = false
  respected := { facts := [(carries 0x64, true), (commandSays (withoutContents lpWuspsInformation), true), (supportsLpWusps, true), (commandSays (withContents lpWuspsInformation), false)], deed := uses lpWuspsInformation, done := false }
  broken := { facts := [(carries 0x64, true), (commandSays (withoutContents lpWuspsInformation), true), (supportsLpWusps, true), (commandSays (withContents lpWuspsInformation), false)], deed := uses lpWuspsInformation, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsUsingLpWusps.watch : Watch stopsUsingLpWusps where read := fun es => onlyAbout [uses lpWuspsInformation] (ueSteps (gets configurationCommandName) .whole es)

/-- What the message says and the UE is, and what the UE then considers or does. -/
def receivedStatus : List StepCase :=
  [([commandSays smsNotAvailable], [], [considersNoSms]),
   ([commandSays emergencyRegistered], [registeredForEmergency], [considersEmergency]),
   ([commandSays reconnectionRequested, supportsRanTiming], [], [performs ranTimingHandling])]

/-- With "SMS over NAS not available", the UE considers that SMS over NAS transport is not allowed by the network. With "Registered for emergency services", if it is not so, it considers itself registered for emergency services. With "Reconnection requested", if it supports it, it operates as 5.3.1.4, 5.5.1.3.2 and 5.6.1.1 say. -/
abbrev followsStatus : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase receivedStatus
  demands x := x.done = true
  respected := { facts := [(commandSays smsNotAvailable, true)], deed := considersNoSms, done := true }
  broken := { facts := [(commandSays smsNotAvailable, true)], deed := considersNoSms, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def followsStatus.watch : Watch followsStatus where read := fun es => onlyAbout (receivedStatus.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- With "SMS over NAS available", once the generic UE configuration update procedure is completed, the UE may ask for the use of SMS over NAS transport through a registration procedure for mobility and periodic registration update. -/
abbrev mayRegisterForSms : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is (commandSays smsAvailable) ∧ x.concerns [updating (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(commandSays smsAvailable, true)], deed := updating (comesToSend registrationRequestName), done := true }
  broken := { facts := [(commandSays smsAvailable, true)], deed := updating (comesToSend registrationRequestName), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRegisterForSms.watch : Watch mayRegisterForSms where read := fun es => onlyAbout [updating (comesToSend registrationRequestName)] (ueSteps (gets configurationCommandName) .whole es)

/-- In SNPN access operation mode, the UE ignores the content of the CAG information list IE. -/
abbrev ignoresCagInSnpn : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (carries 0x75) ∧ x.is snpnMode ∧ x.concerns [ignores cagListContent]
  demands x := x.done = true
  respected := { facts := [(carries 0x75, true), (snpnMode, true)], deed := ignores cagListContent, done := true }
  broken := { facts := [(carries 0x75, true), (snpnMode, true)], deed := ignores cagListContent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresCagInSnpn.watch : Watch ignoresCagInSnpn where read := fun es => onlyAbout [ignores cagListContent] (ueSteps (gets configurationCommandName) .whole es)

/-! ## The CAG cell -/

/-- Where the UE is, what the received "CAG information list" says for the current PLMN, and what follows. First: from a CAG cell or not, a cell of another kind or of another CAG is to be found. Then: no CAG-ID is authorized and the UE may only use CAG cells, without and with an emergency PDU session. Last: the list has no entry for the current PLMN. -/
def cagListLeavesCell : List StepCase :=
  [([hasUpdatedCagEntry, supportsCag, cagCell], [cellCagAuthorized, onlyViaCag], [enters registeredLimited, (enters registeredLimited).over .gpp, performs cellSearchCag]),
   ([hasUpdatedCagEntry, supportsCag, cagCell, onlyViaCag, someCagAuthorized], [cellCagAuthorized], [enters registeredLimited, (enters registeredLimited).over .gpp, performs cellSearchCag]),
   ([hasUpdatedCagEntry, supportsCag, onlyViaCag, someCagAuthorized], [cagCell], [enters registeredLimited, (enters registeredLimited).over .gpp, performs cellSearchCag]),
   ([hasUpdatedCagEntry, supportsCag, cagCell, onlyViaCag], [cellCagAuthorized, someCagAuthorized, hasEmergency], [enters registeredPlmnSearch, (enters registeredPlmnSearch).over .gpp, performs plmnSelectionCag]),
   ([hasUpdatedCagEntry, supportsCag, onlyViaCag], [cagCell, someCagAuthorized, hasEmergency], [enters registeredPlmnSearch, (enters registeredPlmnSearch).over .gpp, performs plmnSelectionCag]),
   ([hasUpdatedCagEntry, supportsCag, cagCell, onlyViaCag, hasEmergency], [cellCagAuthorized, someCagAuthorized], [enters registeredLimited, (enters registeredLimited).over .gpp]),
   ([hasUpdatedCagEntry, supportsCag, onlyViaCag, hasEmergency], [cagCell, someCagAuthorized], [enters registeredLimited, (enters registeredLimited).over .gpp]),
   ([cagCell], [hasUpdatedCagEntry], [enters registeredLimited, (enters registeredLimited).over .gpp, performs cellSearchCag])]

/-- If the received "CAG information list" does not let the UE stay in its cell, the UE enters 5GMM-REGISTERED.LIMITED-SERVICE and searches for a suitable cell with the updated list; or, if it is only allowed to access 5GS via CAG cells and no CAG-ID is authorized, it enters 5GMM-REGISTERED.PLMN-SEARCH and applies the PLMN selection process with the updated list or, with an emergency PDU session, enters 5GMM-REGISTERED.LIMITED-SERVICE. -/
abbrev leavesCellForCag : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot snpnMode ∧ (x.is (carries 0x75) ∨ x.is (carries 0x71)) ∧ x.inCase cagListLeavesCell
  demands x := x.done = true
  respected := { facts := [(hasUpdatedCagEntry, true), (supportsCag, true), (cagCell, true), (carries 0x75, true), (snpnMode, false), (cellCagAuthorized, false), (onlyViaCag, false)], deed := enters registeredLimited, done := true }
  broken := { facts := [(hasUpdatedCagEntry, true), (supportsCag, true), (cagCell, true), (carries 0x75, true), (snpnMode, false), (cellCagAuthorized, false), (onlyViaCag, false)], deed := enters registeredLimited, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesCellForCag.watch : Watch leavesCellForCag where read := fun es => onlyAbout (cagListLeavesCell.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- The cases where the received list lets the UE stay in its cell: an authorized CAG cell; a cell that is no CAG cell, without "only allowed to access 5GS via CAG cells" or without an entry for the current PLMN. -/
def cagListKeepsCell : List StepCase :=
  [([hasUpdatedCagEntry, supportsCag, cagCell, cellCagAuthorized], [], [performs cellSearchCag, performs plmnSelectionCag]),
   ([hasUpdatedCagEntry, supportsCag], [cagCell, onlyViaCag], [performs cellSearchCag, performs plmnSelectionCag]),
   ([], [hasUpdatedCagEntry, cagCell], [performs cellSearchCag, performs plmnSelectionCag])]

/-- In the other cases, it neither searches for a suitable cell nor selects a PLMN with the updated list. -/
abbrev staysInCellForCag : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot snpnMode ∧ (x.is (carries 0x75) ∨ x.is (carries 0x71)) ∧ x.inCase cagListKeepsCell
  demands x := x.done = false
  respected := { facts := [(hasUpdatedCagEntry, true), (supportsCag, true), (cagCell, true), (cellCagAuthorized, true), (carries 0x75, true), (snpnMode, false)], deed := performs cellSearchCag, done := false }
  broken := { facts := [(hasUpdatedCagEntry, true), (supportsCag, true), (cagCell, true), (cellCagAuthorized, true), (carries 0x75, true), (snpnMode, false)], deed := performs cellSearchCag, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysInCellForCag.watch : Watch staysInCellForCag where read := fun es => onlyAbout (cagListKeepsCell.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-! ## PDU sessions -/

/-- When the UE releases locally a PDU session: a UE that is told that it is registered for emergency services, all but the emergency one; a UE with an emergency PDU session that the CAG information list keeps from its cell and from all CAG cells, all those associated with 3GPP access but the emergency one. -/
def commandReleases : List StepCase :=
  [([commandSays emergencyRegistered], [registeredForEmergency, emergencySession], [releases]),
   ([carries 0x75, hasUpdatedCagEntry, supportsCag, cagCell, onlyViaCag, hasEmergency, sessionOn .gpp], [snpnMode, cellCagAuthorized, someCagAuthorized, emergencySession], [releases]),
   ([carries 0x75, hasUpdatedCagEntry, supportsCag, onlyViaCag, hasEmergency, sessionOn .gpp], [snpnMode, cagCell, someCagAuthorized, emergencySession], [releases]),
   ([carries 0x71, hasUpdatedCagEntry, supportsCag, cagCell, onlyViaCag, hasEmergency, sessionOn .gpp], [snpnMode, cellCagAuthorized, someCagAuthorized, emergencySession], [releases]),
   ([carries 0x71, hasUpdatedCagEntry, supportsCag, onlyViaCag, hasEmergency, sessionOn .gpp], [snpnMode, cagCell, someCagAuthorized, emergencySession], [releases])]

/-- The UE locally releases all non-emergency PDU sessions when the message makes it registered for emergency services; and all PDU sessions associated with 3GPP access except the emergency one when it has one, no CAG-ID is authorized for the current PLMN, it is only allowed to access 5GS via CAG cells, and its cell is not an authorized CAG cell. -/
abbrev releasesForEmergencyOnly : Rule (Step (gets configurationCommandName) .session) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase commandReleases
  demands x := x.done = true
  respected := { facts := [(commandSays emergencyRegistered, true), (registeredForEmergency, false), (emergencySession, false)], deed := releases, done := true }
  broken := { facts := [(commandSays emergencyRegistered, true), (registeredForEmergency, false), (emergencySession, false)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesForEmergencyOnly.watch : Watch releasesForEmergencyOnly where read := fun es => onlyAbout (commandReleases.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .session es)

/-- The same, for the emergency PDU session. -/
def commandSpares : List StepCase :=
  [([commandSays emergencyRegistered, emergencySession], [registeredForEmergency], [releases]),
   ([carries 0x75, hasUpdatedCagEntry, supportsCag, cagCell, onlyViaCag, hasEmergency, emergencySession], [snpnMode, cellCagAuthorized, someCagAuthorized], [releases]),
   ([carries 0x75, hasUpdatedCagEntry, supportsCag, onlyViaCag, hasEmergency, emergencySession], [snpnMode, cagCell, someCagAuthorized], [releases]),
   ([carries 0x71, hasUpdatedCagEntry, supportsCag, cagCell, onlyViaCag, hasEmergency, emergencySession], [snpnMode, cellCagAuthorized, someCagAuthorized], [releases]),
   ([carries 0x71, hasUpdatedCagEntry, supportsCag, onlyViaCag, hasEmergency, emergencySession], [snpnMode, cagCell, someCagAuthorized], [releases])]

/-- It does not then release the emergency PDU session. -/
abbrev leavesEmergencySession : Rule (Step (gets configurationCommandName) .session) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase commandSpares
  demands x := x.done = false
  respected := { facts := [(commandSays emergencyRegistered, true), (emergencySession, true), (registeredForEmergency, false)], deed := releases, done := false }
  broken := { facts := [(commandSays emergencyRegistered, true), (emergencySession, true), (registeredForEmergency, false)], deed := releases, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesEmergencySession.watch : Watch leavesEmergencySession where read := fun es => onlyAbout (commandSpares.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .session es)

/-! ## The registration that the message asks for -/

/-- What makes the UE wait for the release of the N1 NAS signalling connection before the registration requested: no other information element; a partially allowed NSSAI; or one of `sliceReasons`: a new allowed NSSAI, configured NSSAI, NSSRG information, the Network slicing subscription change indication. -/
def sliceReasons : List Act := [carries 0x15, carries 0x31, carries 0x70, commandSays sliceSubscriptionChanged]
def releaseReasons : List Act := [commandSays noOtherElement, carries 0x74] ++ sliceReasons
/-- What makes the UE register over the existing N1 NAS signalling connection, if the message has none of `sliceReasons`: MICO indication; "release of N1 NAS signalling connection not required"; "Network-assigned UE radio capability IDs deletion requested", for a UE that supports RACS and is not in NB-N1 mode. -/
def existingReasons : List (List Act × List Act) := [([carries 0xb0], sliceReasons), ([commandSays noReleaseRequired], sliceReasons), ([commandSays deletionRequested, supportsRacs], nbN1 :: sliceReasons)]
/-- After the release: without a Tsor-cm timer that was running and has stopped; with one. -/
def afterRelease : List StepCase := releaseReasons.map (fun a => ([a], [tsorTimersStopped], [updating (comesToSend registrationRequestName)])) ++ releaseReasons.map fun a => ([a, tsorTimersStopped], [], [performs higherPriorityPlmn])
/-- At the reception of the message, for a registration over the existing connection. -/
def overExisting : List StepCase := existingReasons.map fun r => (commandSays registrationRequested :: r.1, r.2, [updating (comesToSend registrationRequestName)])

/-- If the message indicates "registration requested" and has no other information element, or has a new allowed, partially allowed or configured NSSAI, new NSSRG information or the Network slicing subscription change indication, then, once the N1 NAS signalling connection is released, and the emergency PDU session if there was one, the UE starts a registration procedure for mobility and periodic registration update; if any Tsor-cm timer was running and has stopped, it attempts to obtain service on a higher priority PLMN instead. -/
abbrev registersAfterRelease : Rule (Step readyToRegister) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase afterRelease
  demands x := x.done = true
  respected := { facts := [(commandSays noOtherElement, true), (tsorTimersStopped, false)], deed := updating (comesToSend registrationRequestName), done := true }
  broken := { facts := [(commandSays noOtherElement, true), (tsorTimersStopped, false)], deed := updating (comesToSend registrationRequestName), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersAfterRelease.watch : Watch registersAfterRelease where read := fun es => onlyAbout (afterRelease.flatMap (·.2.2)) (ueSteps readyToRegister .whole es)

/-- If the message indicates "registration requested" and has none of a new allowed NSSAI, configured NSSAI, NSSRG information and the Network slicing subscription change indication, but a MICO indication, "release of N1 NAS signalling connection not required", or the request to delete the network-assigned UE radio capability IDs for a UE that supports RACS and is not in NB-N1 mode, the UE starts a registration procedure for mobility and periodic registration update. -/
abbrev registersOverExisting : Rule (Step (gets configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase overExisting
  demands x := x.done = true
  respected := { facts := [(commandSays registrationRequested, true), (carries 0xb0, true), (carries 0x15, false), (carries 0x31, false), (carries 0x70, false), (commandSays sliceSubscriptionChanged, false)], deed := updating (comesToSend registrationRequestName), done := true }
  broken := { facts := [(commandSays registrationRequested, true), (carries 0xb0, true), (carries 0x15, false), (carries 0x31, false), (carries 0x70, false), (commandSays sliceSubscriptionChanged, false)], deed := updating (comesToSend registrationRequestName), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersOverExisting.watch : Watch registersOverExisting where read := fun es => onlyAbout (overExisting.flatMap (·.2.2)) (ueSteps (gets configurationCommandName) .whole es)

/-- In all these cases, the registration comes after the completion of the generic UE configuration update procedure: the CONFIGURATION UPDATE COMPLETE, if one was requested, is sent before the REGISTRATION REQUEST. -/
abbrev registersOnceCompleted : Rule AskedRegistration where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∃ a ∈ releaseReasons, x.is a) ∨ (∃ r ∈ existingReasons, (∀ a ∈ r.1, x.is a) ∧ ∀ a ∈ r.2, x.isNot a)
  demands x := x.completed = true
  respected := ⟨[(commandSays noOtherElement, true), (hasEmergency, false)], true, true⟩
  broken := ⟨[(commandSays noOtherElement, true), (hasEmergency, false)], false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersOnceCompleted.watch : Watch registersOnceCompleted where read := askedRegistrations

/-- In the first cases, it comes after the release of the existing N1 NAS signalling connection and of the emergency PDU session, if there is one. -/
abbrev registersOnceReleased : Rule AskedRegistration where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∃ a ∈ releaseReasons, x.is a)
  demands x := x.released = true ∧ ¬ x.is hasEmergency
  respected := ⟨[(commandSays noOtherElement, true), (hasEmergency, false)], true, true⟩
  broken := ⟨[(commandSays noOtherElement, true), (hasEmergency, false)], true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersOnceReleased.watch : Watch registersOnceReleased where read := askedRegistrations

/-- In the others, it comes via the existing N1 NAS signalling connection. -/
abbrev registersWithoutRelease : Rule AskedRegistration where
  sources := [⟨"24.501", "5.4.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∃ r ∈ existingReasons, (∀ a ∈ r.1, x.is a) ∧ ∀ a ∈ r.2, x.isNot a)
  demands x := x.released = false
  respected := ⟨[(carries 0xb0, true), (carries 0x15, false), (carries 0x31, false), (carries 0x70, false), (commandSays sliceSubscriptionChanged, false)], true, false⟩
  broken := ⟨[(carries 0xb0, true), (carries 0x15, false), (carries 0x31, false), (carries 0x70, false), (commandSays sliceSubscriptionChanged, false)], true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersWithoutRelease.watch : Watch registersWithoutRelease where read := askedRegistrations

/-- With a MICO indication, or "release of N1 NAS signalling connection not required", or a deletion of the UE radio capability IDs, together with a partially allowed NSSAI and no other information about slices, the text asks for the registration both after the release of the existing connection and via this connection: 5.4.4.3 a) names the partially allowed NSSAI, b), c) and d) do not exclude it. -/
def released_against_existing : Clash registersOnceReleased registersWithoutRelease where
  situation := ⟨(carries 0x74, true) :: [(carries 0xb0, true), (carries 0x15, false), (carries 0x31, false), (carries 0x70, false), (commandSays sliceSubscriptionChanged, false)], true, true⟩
  meet := by decide +kernel
  never := fun x _ _ => by rintro ⟨⟨h, _⟩, k⟩; simp_all

/-! ## Access identities 1 and 2 -/

/-- The access identity of an indicator: as long as the indicator is valid for the access and the UE is in N1 mode; once it has ended, unless the UE has the access identity by itself; outside N1 mode. -/
def identityHeld : List StepCase := [1, 2].flatMap fun n => Access.all.map fun a => ([(givenIdentity n).over a], [outsideN1], [(actsWithIdentity n).over a])
def identityEnded : List StepCase := [1, 2].flatMap fun n => Access.all.flatMap fun a => [([], [(givenIdentity n).over a, identityOfItsOwn n], [(actsWithIdentity n).over a]), ([outsideN1], [], [(actsWithIdentity n).over a])]

/-- After "Access identity 1 valid" (MPS) or "Access identity 2 valid" (MCS), the UE acts as a UE with this access identity in all NG-RAN of the registered PLMN or SNPN and its equivalent ones if the message came via 3GPP access, in non-3GPP access of them if it came via non-3GPP access, and in both if the UE is registered to the same PLMN or SNPN over both accesses. This holds until a REGISTRATION ACCEPT or a CONFIGURATION UPDATE COMMAND received in one of these ways says that it is not valid, or the UE selects a non-equivalent PLMN or SNPN. The same after a REGISTRATION ACCEPT. -/
abbrev actsWithIdentityGiven : Rule (Step standing) where
  sources := [⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase identityHeld
  demands x := x.done = true
  respected := { facts := [((givenIdentity 1).over .gpp, true), (outsideN1, false)], deed := (actsWithIdentity 1).over .gpp, done := true }
  broken := { facts := [((givenIdentity 1).over .gpp, true), (outsideN1, false)], deed := (actsWithIdentity 1).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsWithIdentityGiven.watch : Watch actsWithIdentityGiven where read := fun es => onlyAbout (identityHeld.flatMap (·.2.2)) (ueSteps standing .whole es)

/-- Once this has ended, the UE does not act so any more, unless it is configured by itself for this access identity. In no case does it outside N1 mode, where the access identity is not applicable. The same after a REGISTRATION ACCEPT. -/
abbrev actsWithIdentityNoLonger : Rule (Step standing) where
  sources := [⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase identityEnded
  demands x := x.done = false
  respected := { facts := [((givenIdentity 1).over .gpp, false), (identityOfItsOwn 1, false)], deed := (actsWithIdentity 1).over .gpp, done := false }
  broken := { facts := [((givenIdentity 1).over .gpp, false), (identityOfItsOwn 1, false)], deed := (actsWithIdentity 1).over .gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actsWithIdentityNoLonger.watch : Watch actsWithIdentityNoLonger where read := fun es => onlyAbout (identityEnded.flatMap (·.2.2)) (ueSteps standing .whole es)

/-! ## Abnormal cases -/

/-- Transmission failure of the CONFIGURATION UPDATE COMPLETE while the current TAI is not in the TAI list: the UE aborts the generic UE configuration update procedure and initiates a registration procedure for mobility and periodic registration update. -/
abbrev abortsUpdateOutsideArea : Rule (Step completeNotTransmitted) where
  sources := [⟨"24.501", "5.4.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot inTaiList ∧ x.concerns [aborts configurationUpdate, updating (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(inTaiList, false)], deed := aborts configurationUpdate, done := true }
  broken := { facts := [(inTaiList, false)], deed := aborts configurationUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsUpdateOutsideArea.watch : Watch abortsUpdateOutsideArea where read := fun es => onlyAbout [aborts configurationUpdate, updating (comesToSend registrationRequestName)] (ueSteps completeNotTransmitted .whole es)

/-- The UE receives a CONFIGURATION UPDATE COMMAND after a SERVICE REQUEST that does not ask for the release of the NAS signalling connection; after a DEREGISTRATION REQUEST whose access type is not the access of the message. -/
def updateGoesOn : List StepCase :=
  [([isConfigurationUpdate, servicePending], [underWay, asksControlPlane, requestTypeIs 1], [continues serviceProcedure, continues commonProcedure]),
   ([isConfigurationUpdate, underWay, over .gpp], [requestFor .gpp, isServiceLevelAa], [continues ueDeregistration, continues commonProcedure]),
   ([isConfigurationUpdate, underWay, over .non], [requestFor .non, isServiceLevelAa], [continues ueDeregistration, continues commonProcedure])]

/-- If the UE receives a CONFIGURATION UPDATE COMMAND before its service request procedure is completed, and the SERVICE REQUEST did not have the request type "NAS signalling connection release", or after a DEREGISTRATION REQUEST for another access than the one of the message, it proceeds with both procedures. -/
abbrev proceedsWithUpdate : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.4.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateGoesOn
  demands x := x.done = true
  respected := { facts := [(isConfigurationUpdate, true), (servicePending, true), (underWay, false), (asksControlPlane, false), (requestTypeIs 1, false)], deed := continues serviceProcedure, done := true }
  broken := { facts := [(isConfigurationUpdate, true), (servicePending, true), (underWay, false), (asksControlPlane, false), (requestTypeIs 1, false)], deed := continues serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceedsWithUpdate.watch : Watch proceedsWithUpdate where read := fun es => onlyAbout (updateGoesOn.flatMap (·.2.2)) (ueSteps getsCommon .whole es)

/-- The same cases, for what the UE then does not do. -/
def updateIsHeard : List StepCase :=
  [([isConfigurationUpdate, servicePending], [underWay, asksControlPlane, requestTypeIs 1], [ignores theMessage]),
   ([isConfigurationUpdate, underWay, over .gpp], [requestFor .gpp, isServiceLevelAa], [ignores theMessage]),
   ([isConfigurationUpdate, underWay, over .non], [requestFor .non, isServiceLevelAa], [ignores theMessage])]

/-- It does not then ignore the message. -/
abbrev doesNotIgnoreUpdate : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.4.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateIsHeard
  demands x := x.done = false
  respected := { facts := [(isConfigurationUpdate, true), (servicePending, true), (underWay, false), (asksControlPlane, false), (requestTypeIs 1, false)], deed := ignores theMessage, done := false }
  broken := { facts := [(isConfigurationUpdate, true), (servicePending, true), (underWay, false), (asksControlPlane, false), (requestTypeIs 1, false)], deed := ignores theMessage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotIgnoreUpdate.watch : Watch doesNotIgnoreUpdate where read := fun es => onlyAbout (updateIsHeard.flatMap (·.2.2)) (ueSteps getsCommon .whole es)

/-- If the SERVICE REQUEST had the request type "NAS signalling connection release", the UE ignores the CONFIGURATION UPDATE COMMAND and proceeds with the service request procedure. -/
abbrev ignoresUpdateForRelease : Rule (Step getsCommon) where
  sources := [⟨"24.501", "5.4.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is isConfigurationUpdate ∧ x.is servicePending ∧ x.is (requestTypeIs 1) ∧ x.isNot underWay ∧ x.isNot asksControlPlane ∧ x.concerns [ignores theMessage, continues serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(isConfigurationUpdate, true), (servicePending, true), (requestTypeIs 1, true), (underWay, false), (asksControlPlane, false)], deed := ignores theMessage, done := true }
  broken := { facts := [(isConfigurationUpdate, true), (servicePending, true), (requestTypeIs 1, true), (underWay, false), (asksControlPlane, false)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresUpdateForRelease.watch : Watch ignoresUpdateForRelease where read := fun es => onlyAbout [ignores theMessage, continues serviceProcedure] (ueSteps getsCommon .whole es)

end FiveG.Nas
