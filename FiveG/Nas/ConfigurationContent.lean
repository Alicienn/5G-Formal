import FiveG.Nas.Reading

/-! When the AMF sends a CONFIGURATION UPDATE COMMAND, over which access, and what it puts in it (24.501 5.4.4.1, 5.4.4.2, 8.2.19.2 to 8.2.19.48). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## The procedure -/

/-- The AMF initiates the generic UE configuration update procedure by sending the CONFIGURATION UPDATE COMMAND to the UE. When the UE is in 5GMM-IDLE mode, this waits for the paging or notification procedure. -/
abbrev startsConfigurationUpdate : Rule (Step toUpdate) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [comesToSend configurationCommandName]
  demands x := x.done = true
  respected := { facts := [], deed := comesToSend configurationCommandName, done := true }
  broken := { facts := [], deed := comesToSend configurationCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsConfigurationUpdate.watch : Watch startsConfigurationUpdate where read := fun es => onlyAbout [comesToSend configurationCommandName] (networkSteps toUpdate .whole es)

/-- The procedure can only be used when the UE has an established 5GMM context and is in 5GMM-CONNECTED mode, here for the access of the message. -/
abbrev updatesWhenConnected : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (∃ a ∈ Access.all, x.is (over a) ∧ (x.is (connected a) ∨ x.isNot (connected a))) ∧ x.concerns [sendsKind configurationCommandName]
  demands x := ∃ a ∈ Access.all, x.is (over a) ∧ x.is (connected a) ∧ ¬ (x.isNot (registered a) ∧ x.isNot (registering a))
  respected := { facts := [(over .gpp, true), (connected .gpp, true), (registered .gpp, true)], deed := sendsKind configurationCommandName, done := true }
  broken := { facts := [(over .gpp, true), (connected .gpp, false), (registered .gpp, true)], deed := sendsKind configurationCommandName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesWhenConnected.watch : Watch updatesWhenConnected where read := fun es => onlyAbout [sendsKind configurationCommandName] (networkSteps (sendsKind configurationCommandName) .whole es)

/-- The UE is in 5GMM-IDLE mode over an access. -/
def idleIsReached : List StepCase :=
  [([], [connected .gpp], [pages, comesToSend notificationName]),
   ([], [connected .non], [pages, comesToSend notificationName])]

/-- To start the generic UE configuration update for an idle UE, the AMF may page it or notify it first. -/
abbrev mayReachToUpdate : Rule (Step toUpdate) where
  sources := [⟨"24.501", "5.4.4.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase idleIsReached
  demands x := x.done = true
  respected := { facts := [(connected .gpp, false)], deed := pages, done := true }
  broken := { facts := [(connected .gpp, false)], deed := pages, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReachToUpdate.watch : Watch mayReachToUpdate where read := fun es => onlyAbout (idleIsReached.flatMap (·.2.2)) (networkSteps toUpdate .whole es)

/-- If the service request procedure was triggered due to 5GSM downlink signalling pending, the network can assign the new 5G-GUTI after the transport of this signalling. -/
abbrev mayGiveGutiAfterSignalling : Rule (Step toUpdate) where
  sources := [⟨"24.501", "5.4.4.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is (forItem guti5g) ∧ x.is forSessionSignalling ∧ x.is signallingTransported ∧ x.concerns [comesToGive [0x77]]
  demands x := x.done = true
  respected := { facts := [(forItem guti5g, true), (forSessionSignalling, true), (signallingTransported, true)], deed := comesToGive [0x77], done := true }
  broken := { facts := [(forItem guti5g, true), (forSessionSignalling, true), (signallingTransported, true)], deed := comesToGive [0x77], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveGutiAfterSignalling.watch : Watch mayGiveGutiAfterSignalling where read := fun es => onlyAbout [comesToGive [0x77]] (networkSteps toUpdate .whole es)

/-- After a successful service request in response to a paging, or the resumption of the connection in response to a paging, the network initiates the procedure to assign a new 5G-GUTI before the release or the suspension of the N1 NAS signalling connection. -/
abbrev givesGutiAfterPaging : Rule PagedConnection where
  sources := [⟨"24.501", "5.4.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies _ := True
  demands x := x.assigned = true
  respected := ⟨false, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesGutiAfterPaging.watch : Watch givesGutiAfterPaging where read := pagedConnections

/-- What goes over 3GPP access only. Areas: the TAI list, the service area list, LADN information in both its forms, CAG lists in both their IEs, where S-NSSAIs are valid. Radio: the UE radio capability ID or its deletion, NSAG information, timing synchronization of the RAN, the time offset for discontinuous coverage, the control of access technology utilization. The rest: MICO, the truncated 5G-S-TMSI, T3447, the additional configuration indication, the container for service-level AA. -/
abbrev onlyOver3gpp : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.1"⟩, ⟨"24.501", "8.2.19.34"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (over .non) ∧ x.concerns [includes 0x79, includes 0x78, includes 0xb0, includes 0x54, includes 0x27, includes 0x75, includes 0x71, includes 0x67, includes 0xa0, includes 0x1b, includes 0xc0, includes 0x6c, includes 0x72, includes 0x73, includes 0x4b, includes 0x7b, includes 0x4f, includes 0x63]
  demands x := x.done = false
  respected := { facts := [(over .non, true)], deed := includes 0x79, done := false }
  broken := { facts := [(over .non, true)], deed := includes 0x79, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyOver3gpp.watch : Watch onlyOver3gpp where read := fun es => onlyAbout [includes 0x79, includes 0x78, includes 0xb0, includes 0x54, includes 0x27, includes 0x75, includes 0x71, includes 0x67, includes 0xa0, includes 0x1b, includes 0xc0, includes 0x6c, includes 0x72, includes 0x73, includes 0x4b, includes 0x7b, includes 0x4f, includes 0x63] (networkSteps (sendsKind configurationCommandName) .whole es)

/-- What is managed per access type in any case, what only if the UE is not registered to the same PLMN or SNPN over both accesses, and what is managed commonly if it is. -/
def managedHow : List StepCase :=
  [([], [], [manages allowedNssai perAccess, manages forArea perAccess, manages forMaximum perAccess]),
   ([], [samePlmnOnBoth], [manages guti5g perAccess, manages nitzInformation perAccess, manages forPlmn perAccess, manages forNssaa perAccess, manages configuredNssai perAccess, manages nssrgInformation perAccess, manages smsIndication perAccess, manages registrationResult perAccess, manages peipsInformation perAccess, manages mpsIndicator perAccess, manages timeValidity perAccess, manages alternativeNssai perAccess, manages mcsIndicator perAccess, manages lpWuspsInformation perAccess, manages lpWusStatus perAccess]),
   ([samePlmnOnBoth], [], [manages guti5g forBoth, manages nitzInformation forBoth, manages forPlmn forBoth, manages forNssaa forBoth, manages configuredNssai forBoth, manages smsIndication forBoth, manages registrationResult forBoth, manages disasterPlmns forBoth, manages roamingWaitRange forBoth, manages waitRange forBoth, manages peipsInformation forBoth, manages nssrgInformation forBoth, manages mpsIndicator forBoth, manages timeValidity forBoth, manages mcsIndicator forBoth, manages lpWuspsInformation forBoth, manages lpWusStatus forBoth])]

/-- The allowed NSSAI, and the NSSAI rejected for the current registration area or for the maximum number of UEs reached, are managed and sent per access type. So are the 5G-GUTI, NITZ information, NSSAI rejected for the PLMN or SNPN or for a failed or revoked NSSAA, configured NSSAI, NSSRG information, SMS indication, 5GS registration result, PEIPS assistance information, MPS and MCS indicators, S-NSSAI time validity information, alternative NSSAI, LP-WUSPS assistance information and LP-WUS status if the UE is not registered to the same PLMN or SNPN over both accesses. If it is, these are managed commonly, except the alternative NSSAI, and so are the list of PLMNs for disaster condition and the two disaster wait ranges. -/
abbrev managesParameters : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase managedHow
  demands x := x.done = true
  respected := { facts := [], deed := manages allowedNssai perAccess, done := true }
  broken := { facts := [], deed := manages allowedNssai perAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managesParameters.watch : Watch managesParameters where read := fun es => onlyAbout (managedHow.flatMap (·.2.2)) (networkSteps (sendsKind configurationCommandName) .whole es)

/-! ## What the message has in any case -/

/-- The message includes at least one of the parameters of the list of 5.4.4.2, or indicates "registration requested". Left out: a message with the RAN timing synchronization IE, which 5.4.4.1 supports and which is not in this list. -/
abbrev commandHasContent : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot (carries 0x4b) ∧ x.concerns [commandSays somethingToDo]
  demands x := x.done = true
  respected := { facts := [(carries 0x4b, false)], deed := commandSays somethingToDo, done := true }
  broken := { facts := [(carries 0x4b, false)], deed := commandSays somethingToDo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandHasContent.watch : Watch commandHasContent where read := fun es => onlyAbout [commandSays somethingToDo] (networkSteps (sendsKind configurationCommandName) .whole es)

/-- Acknowledgement is requested when the message has a parameter other than NITZ information. -/
abbrev asksForAcknowledgement : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (commandSays beyondNitz) ∧ x.concerns [commandSays acknowledgementRequested]
  demands x := x.done = true
  respected := { facts := [(commandSays beyondNitz, true)], deed := commandSays acknowledgementRequested, done := true }
  broken := { facts := [(commandSays beyondNitz, true)], deed := commandSays acknowledgementRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksForAcknowledgement.watch : Watch asksForAcknowledgement where read := fun es => onlyAbout [commandSays acknowledgementRequested] (networkSteps (sendsKind configurationCommandName) .whole es)

/-- If an acknowledgement is requested, the AMF starts T3555; otherwise not. -/
abbrev startsT3555IfAcknowledged : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is (commandSays acknowledgementRequested) ∨ x.isNot (commandSays acknowledgementRequested)) ∧ x.concerns [starts t3555]
  demands x := x.done = true ↔ x.is (commandSays acknowledgementRequested)
  respected := { facts := [(commandSays acknowledgementRequested, true)], deed := starts t3555, done := true }
  broken := { facts := [(commandSays acknowledgementRequested, true)], deed := starts t3555, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3555IfAcknowledged.watch : Watch startsT3555IfAcknowledged where read := fun es => onlyAbout [starts t3555] (networkSteps (sendsKind configurationCommandName) .whole es)

/-- The MICO indication, the UE radio capability ID deletion indication, the Additional configuration indication. -/
def comesWithRegistration : List StepCase :=
  [([carries 0xb0], [], [commandSays registrationRequested]),
   ([carries 0xa0], [], [commandSays registrationRequested]),
   ([carries 0xc0], [], [commandSays registrationRequested])]

/-- A MICO indication, a UE radio capability ID deletion indication and an Additional configuration indication are sent with "registration requested". -/
abbrev requestsRegistrationWith : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.1"⟩, ⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.2"⟩, ⟨"24.501", "8.2.19.13"⟩, ⟨"24.501", "8.2.19.25"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase comesWithRegistration
  demands x := x.done = true
  respected := { facts := [(carries 0xb0, true)], deed := commandSays registrationRequested, done := true }
  broken := { facts := [(carries 0xb0, true)], deed := commandSays registrationRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsRegistrationWith.watch : Watch requestsRegistrationWith where read := fun es => onlyAbout (comesWithRegistration.flatMap (·.2.2)) (networkSteps (sendsKind configurationCommandName) .whole es)

/-- What the UE is, does not support or has no use for, and the IEs that the message then does not have. -/
def barredContent : List StepCase :=
  [([registeringForOnboarding], [], [includes 0x31, includes 0x15, includes 0x11, includes 0x68]),
   ([registeredForOnboarding], [], [includes 0x31, includes 0x15, includes 0x11, includes 0x68]),
   ([supportsExtendedRejectedNssai], [], [includes 0x11]),
   ([], [supportsExtendedRejectedNssai], [includes 0x68]),
   ([], [supportsExtendedCagList], [includes 0x71]),
   ([], [supportsLadnPerSlice, amfHasLadn, amfHasExtendedLadn], [includes 0x79, includes 0x78]),
   ([carries 0x67], [], [includes 0xa0]),
   ([], [supportsNsag], [includes 0x73]),
   ([], [supportsRacs], [includes 0x67, includes 0xa0]),
   ([], [supportsRanTiming], [includes 0x4b]),
   ([], [supportsDiscontinuousCoverage], [includes 0x4f]),
   ([], [supportsPeips], [includes 0x1f]),
   ([], [acceptsPeips], [includes 0x1f]),
   ([], [supportsNssrg], [includes 0x70]),
   ([], [supportsReplacement], [includes 0x4c]),
   ([], [supportsUsageControl], [includes 0x61]),
   ([], [supportsTimeValidity], [includes 0x5b]),
   ([], [supportsLocationValidity], [includes 0x7b]),
   ([], [supportsLadnPerSlice], [includes 0x78]),
   ([], [supportsUtilizationControl], [includes 0x63]),
   ([], [supportsLpWusps], [includes 0x64]),
   ([nbN1], [], [includes 0x67, includes 0xa0]),
   ([registeredForEmergency], [], [includes 0x1f]),
   ([hasEmergency], [], [includes 0x1f]),
   ([], [nbN1], [includes 0x1b]),
   ([], [supportsMint, supportsMintEps], [includes 0x13, includes 0x14, includes 0x2c])]

/-- The message has no configured, allowed or rejected NSSAI for a UE registering or registered for onboarding services in SNPN; rejected S-NSSAIs are in the Extended rejected NSSAI IE only if the UE supports it, and then not in the Rejected NSSAI IE; no Extended CAG information list IE without support; no LADN information if the AMF has none and the UE does not support LADN per DNN and S-NSSAI; not both the UE radio capability ID and its deletion indication, and neither in NB-N1 mode; the truncated 5G-S-TMSI configuration only in NB-N1 mode; the PEIPS assistance information not without its acceptance, nor for a UE registered for emergency services or with an emergency PDU session. The other IEs that 5.4.4.2 gives only to a UE that supports them are not there without this support. -/
abbrev leavesOut : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.5"⟩, ⟨"24.501", "8.2.19.15"⟩, ⟨"24.501", "8.2.19.16"⟩, ⟨"24.501", "8.2.19.21"⟩, ⟨"24.501", "8.2.19.22"⟩, ⟨"24.501", "8.2.19.24"⟩, ⟨"24.501", "8.2.19.26"⟩, ⟨"24.501", "8.2.19.32"⟩, ⟨"24.501", "8.2.19.33"⟩, ⟨"24.501", "8.2.19.34"⟩, ⟨"24.501", "8.2.19.36"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase barredContent
  demands x := x.done = false
  respected := { facts := [(registeringForOnboarding, true)], deed := includes 0x31, done := false }
  broken := { facts := [(registeringForOnboarding, true)], deed := includes 0x31, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesOut.watch : Watch leavesOut where read := fun es => onlyAbout (barredContent.flatMap (·.2.2)) (networkSteps (sendsKind configurationCommandName) .whole es)

/-- What is so, and what the message then says or has. -/
def commandContent : List StepCase :=
  [([carries 0x68, mappedRequired], [], [commandSays allMapped]),
   ([allowedUnknown, commandSays sliceSubscriptionChanged], [], [commandSays registrationRequested]),
   ([subscribedNssrg, carries 0x15], [], [commandSays sharesNssrg]),
   ([subscribedNssrg, carries 0x31, supportsNssrg], [], [includes 0x70]),
   ([subscribedNssrg, carries 0x31], [supportsNssrg], [commandSays fitsNssrg]),
   ([carries 0x73], [], [commandSays fewNsagAreas]),
   ([supportsLpWusDisabling, lpWusDisabled], [], [commandSays wusDisabledStatus]),
   ([supportsLpWusDisabling], [lpWusDisabled], [commandSays wusEnabledStatus]),
   ([otherSessionsReleased], [], [performs emergencyTreatment, commandSays emergencyRegistered])]

/-- If mapped S-NSSAIs are required, the message gives them for the S-NSSAIs of the Extended rejected NSSAI IE. With "Network slicing subscription changed", if a registration is needed and the AMF is unable to determine an allowed NSSAI, it indicates "registration requested". If the subscription includes NSSRG information, the S-NSSAIs of the allowed NSSAI and the pending ones share an NSSRG value; with a configured NSSAI, the message has the NSSRG information for a UE that supports NSSRG and, for another, each S-NSSAI of the configured NSSAI has all the NSSRG values of the default ones, or all the subscribed S-NSSAIs are there as the UDM lets. At most four NSAG entries have a TAI list. If the UE supports LP-WUS disabling, the message has its LP-WUS status. If the AMF had the non-emergency PDU sessions released because of the updated "CAG information list", the network behaves as if the UE is registered for emergency services, and the message says so. -/
abbrev fitsItsContent : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.2"⟩, ⟨"24.501", "8.2.19.23"⟩, ⟨"24.501", "8.2.19.28"⟩, ⟨"24.501", "8.2.19.48"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase commandContent
  demands x := x.done = true
  respected := { facts := [(carries 0x68, true), (mappedRequired, true)], deed := commandSays allMapped, done := true }
  broken := { facts := [(carries 0x68, true), (mappedRequired, true)], deed := commandSays allMapped, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fitsItsContent.watch : Watch fitsItsContent where read := fun es => onlyAbout (commandContent.flatMap (·.2.2)) (networkSteps (sendsKind configurationCommandName) .whole es)

/-- With "Network slicing subscription changed", if a registration is needed and the AMF is unable to determine an allowed NSSAI, the message does not include one. -/
abbrev noAllowedIfUnknown : Rule (Step (sendsKind configurationCommandName)) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is allowedUnknown ∧ x.is (commandSays sliceSubscriptionChanged) ∧ x.concerns [includes 0x15]
  demands x := x.done = false
  respected := { facts := [(allowedUnknown, true), (commandSays sliceSubscriptionChanged, true)], deed := includes 0x15, done := false }
  broken := { facts := [(allowedUnknown, true), (commandSays sliceSubscriptionChanged, true)], deed := includes 0x15, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAllowedIfUnknown.watch : Watch noAllowedIfUnknown where read := fun es => onlyAbout [includes 0x15] (networkSteps (sendsKind configurationCommandName) .whole es)

/-! ## What the AMF needs to update -/

/-- What the AMF needs to update, with what the UE supports, and what a CONFIGURATION UPDATE COMMAND then gives. -/
def updateGives : List StepCase :=
  [([forItem configuredNssai], [registeringForOnboarding, registeredForOnboarding], [comesToGive [0x31]]),
   ([forItem rejectedNssaiItem, supportsExtendedRejectedNssai], [registeringForOnboarding, registeredForOnboarding], [comesToGive [0x68]]),
   ([forItem rejectedNssaiItem], [supportsExtendedRejectedNssai, registeringForOnboarding, registeredForOnboarding], [comesToGive [0x11]]),
   ([forItem nssrgInformation, supportsNssrg], [], [comesToGive [0x70]]),
   ([forItem timeValidity, supportsTimeValidity], [], [comesToGive [0x5b]]),
   ([forItem locationValidity, supportsLocationValidity], [], [comesToGive [0x7b]]),
   ([forItem onDemandRemoved], [supportsUsageControl], [comesToGive [0x15]]),
   ([forItem partiallyAllowed, supportsPartialSlice], [], [comesToGive [0x74]]),
   ([forItem partiallyRejected, supportsPartialSlice], [], [comesToGive [0x7a]]),
   ([forItem onDemandNssai, supportsUsageControl], [], [comesToGive [0x61]]),
   ([forItem ladnInformation], [], [comesToGive [0x79]]),
   ([forItem extendedLadn, supportsLadnPerSlice], [], [comesToGive [0x78]]),
   ([forItem cagInformation], [], [comesToGive [0x75, 0x71]]),
   ([forItem truncatedTmsi, nbN1, usesControlPlane], [], [comesToGive [0x1b]]),
   ([forItem peipsInformation, supportsPeips, acceptsPeips], [registeredForEmergency, hasEmergency], [comesToGive [0x1f]]),
   ([forItem sliceSubscription], [], [comesToSay sliceSubscriptionChanged]),
   ([forItem allReplacedAvailable], [], [comesToSay (withoutContents alternativeNssai)]),
   ([forItem utilizationInformation, supportsUtilizationControl], [], [comesToSay (withContents utilizationInformation)]),
   ([forItem utilizationRemoval, supportsUtilizationControl], [], [comesToSay (withoutContents utilizationInformation)]),
   ([forItem lpWuspsInformation, supportsLpWusps, acceptsLpWusps], [], [comesToSay (withContents lpWuspsInformation)]),
   ([forItem lpWuspsRemoval, supportsLpWusps], [], [comesToSay (withoutContents lpWuspsInformation)])]

/-- What the AMF needs to update is in a CONFIGURATION UPDATE COMMAND: the configured NSSAI and the rejected NSSAI of a UE that is not onboarding, the latter in the IE that the UE supports; NSSRG information, S-NSSAI time and location validity information, partially allowed and partially rejected NSSAI, on-demand NSSAI and extended LADN information if the UE supports them; the allowed NSSAI without an on-demand S-NSSAI whose timer expired; LADN information; the "CAG information list", in one of its two IEs; the truncated 5G-S-TMSI configuration in NB-N1 mode with control plane CIoT 5GS optimization; the PEIPS assistance information if the UE supports and the network accepts its use; the change of the network slicing subscription; the Alternative NSSAI IE with length zero when all the replaced S-NSSAIs are available; the access technology utilization control and LP-WUSPS assistance information, with length zero for their removal. -/
abbrev givesUpdate : Rule (Step toUpdate) where
  sources := [⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.12"⟩, ⟨"24.501", "8.2.19.14"⟩, ⟨"24.501", "8.2.19.15"⟩, ⟨"24.501", "8.2.19.16"⟩, ⟨"24.501", "8.2.19.20"⟩, ⟨"24.501", "8.2.19.24"⟩, ⟨"24.501", "8.2.19.26"⟩, ⟨"24.501", "8.2.19.28"⟩, ⟨"24.501", "8.2.19.32"⟩, ⟨"24.501", "8.2.19.33"⟩, ⟨"24.501", "8.2.19.37"⟩, ⟨"24.501", "8.2.19.38"⟩, ⟨"24.501", "8.2.19.39"⟩, ⟨"24.501", "8.2.19.40"⟩, ⟨"24.501", "8.2.19.42"⟩, ⟨"24.501", "8.2.19.43"⟩, ⟨"24.501", "8.2.19.45"⟩, ⟨"24.501", "8.2.19.46"⟩, ⟨"24.501", "8.2.19.47"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase updateGives
  demands x := x.done = true
  respected := { facts := [(forItem configuredNssai, true), (registeringForOnboarding, false), (registeredForOnboarding, false)], deed := comesToGive [0x31], done := true }
  broken := { facts := [(forItem configuredNssai, true), (registeringForOnboarding, false), (registeredForOnboarding, false)], deed := comesToGive [0x31], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUpdate.watch : Watch givesUpdate where read := fun es => onlyAbout (updateGives.flatMap (·.2.2)) (networkSteps toUpdate .whole es)

/-- What asks for a registration procedure, and what a CONFIGURATION UPDATE COMMAND then says. -/
def updateRequests : List StepCase :=
  [([forItem renegotiation], [], [comesToSay registrationRequested]),
   ([forItem allowedRelocation], [], [comesToSay registrationWithAllowed]),
   ([forItem reconfiguredRelocation], [], [comesToSay registrationWithAllowed]),
   ([forItem partialRelocation], [], [comesToSay registrationWithPartial]),
   ([forItem configuredRelocation], [], [comesToSay registrationWithConfigured]),
   ([forItem nssrgWithoutCommonValue], [], [comesToSay registrationWithNssrg]),
   ([forItem undeterminedAllowed], [], [comesToSay registrationAlone]),
   ([forItem enhancedCoverage], [], [comesToSay registrationWithoutRelease]),
   ([forItem disasterOver], [], [comesToSay registrationWithoutRelease]),
   ([forItem redirectionToEpc], [], [comesToSay registrationWithoutRelease]),
   ([forItem (identityIsValid 1)], [supportsMpsUpdate], [comesToSay registrationRequested]),
   ([forItem (identityIsNotValid 1)], [supportsMpsUpdate], [comesToSay registrationRequested]),
   ([forItem (identityIsValid 2)], [supportsMcsUpdate], [comesToSay registrationRequested]),
   ([forItem (identityIsNotValid 2)], [supportsMcsUpdate], [comesToSay registrationRequested])]

/-- A CONFIGURATION UPDATE COMMAND indicates "registration requested": to re-negotiate parameters; with the allowed NSSAI if it, or the re-configuration of supported S-NSSAIs, requires an AMF relocation; with the partially allowed or the configured NSSAI that requires one; with new NSSRG information that leaves no value common to the allowed NSSAI; with no other parameter if only the allowed NSSAI changes and the AMF is unable to determine it; with "release of N1 NAS signalling connection not required" for a change in the restriction on enhanced coverage or CE mode B, the end of a disaster condition, a redirection to EPC; and to tell that an access identity is valid or not to a UE that does not support the update of its indicator. -/
abbrev requestsRegistration : Rule (Step toUpdate) where
  sources := [⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.2"⟩, ⟨"24.501", "8.2.19.25"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase updateRequests
  demands x := x.done = true
  respected := { facts := [(forItem renegotiation, true)], deed := comesToSay registrationRequested, done := true }
  broken := { facts := [(forItem renegotiation, true)], deed := comesToSay registrationRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsRegistration.watch : Watch requestsRegistration where read := fun es => onlyAbout (updateRequests.flatMap (·.2.2)) (networkSteps toUpdate .whole es)

/-- What the AMF has to tell, and what a CONFIGURATION UPDATE COMMAND then says. -/
def updateTells : List StepCase :=
  [([forItem emergencyIndication], [], [comesToSay emergencyRegistered]),
   ([forItem uuaaSucceeded], [], [comesToSay slarSuccess]),
   ([forItem uuaaFailed], [], [comesToSay slarFailure]),
   ([forItem uuaaRevoked], [], [comesToSay slarFailure]),
   ([forItem uavIdGiven], [], [comesToSay uavIdGiven]),
   ([forItem payloadGiven], [], [comesToSay payloadGiven]),
   ([forItem payloadTypeGiven], [], [comesToSay payloadTypeGiven]),
   ([forItem c2Authorized], [], [comesToSay c2Success]),
   ([forItem c2Refused], [], [comesToSay c2Failure]),
   ([forItem mbsrNoLonger, operatesAsMbsr, allowedAsUe], [], [comesToSay mbsrRefused]),
   ([forItem mbsrNow], [], [comesToSay mbsrAuthorized]),
   ([forItem (identityIsValid 1), supportsMpsUpdate], [], [comesToSay (orRegistration (indicatorValid 1))]),
   ([forItem (identityIsNotValid 1), supportsMpsUpdate], [], [comesToSay (orRegistration (indicatorNotValid 1))]),
   ([forItem (identityIsValid 2), supportsMcsUpdate], [], [comesToSay (orRegistration (indicatorValid 2))]),
   ([forItem (identityIsNotValid 2), supportsMcsUpdate], [], [comesToSay (orRegistration (indicatorNotValid 2))])]

/-- A CONFIGURATION UPDATE COMMAND says that the UE is registered for emergency services, when the network wants to indicate it. In the Service-level-AA container it gives: the result of the UUAA-MM procedure, or its revocation, in the SLAR field; the CAA-level UAV ID, the payload and the payload type that the UAS-NF provides; the result of the C2 authorization in the C2AR field. It gives the MBSR authorization when it is lost and the UE may still operate as a UE, or when it is won. For a UE that supports the update of the MPS or MCS indicator, it says that access identity 1 or 2 is valid or not valid, or indicates "registration requested". -/
abbrev tellsStatus : Rule (Step toUpdate) where
  sources := [⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.23"⟩, ⟨"24.501", "8.2.19.27"⟩, ⟨"24.501", "8.2.19.35"⟩, ⟨"24.501", "8.2.19.44"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase updateTells
  demands x := x.done = true
  respected := { facts := [(forItem emergencyIndication, true)], deed := comesToSay emergencyRegistered, done := true }
  broken := { facts := [(forItem emergencyIndication, true)], deed := comesToSay emergencyRegistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsStatus.watch : Watch tellsStatus where read := fun es => onlyAbout (updateTells.flatMap (·.2.2)) (networkSteps toUpdate .whole es)

/-- What the AMF may give or say, with what the UE supports. -/
def updateMayGive : List StepCase :=
  [([forItem guti5g], [], [comesToGive [0x77]]),
   ([forItem taiList], [], [comesToGive [0x54]]),
   ([forItem serviceAreaList], [], [comesToGive [0x27]]),
   ([forItem nitzInformation], [], [comesToGive [0x43, 0x45, 0x46, 0x47, 0x49]]),
   ([forItem accessCategories], [], [comesToGive [0x76]]),
   ([forItem smsIndication], [], [comesToGive [0xf0]]),
   ([forItem t3447Value], [], [comesToGive [0x6c]]),
   ([forItem allowedNssai], [registeringForOnboarding, registeredForOnboarding], [comesToGive [0x15]]),
   ([forItem renegotiation], [], [comesToGive [0xb0]]),
   ([forItem nsagInformation, supportsNsag], [], [comesToGive [0x73]]),
   ([forItem coverageOffset, supportsDiscontinuousCoverage], [], [comesToGive [0x4f]]),
   ([forItem radioCapabilityId, supportsRacs], [nbN1], [comesToGive [0x67]]),
   ([forItem radioCapabilityRemoval, supportsRacs], [nbN1], [comesToGive [0xa0]]),
   ([forItem exemptionPolicy, supportsHpaep], [], [comesToGive [0x5c]]),
   ([forItem ladnFromExtended, singleSliceLadn, amfHasExtendedLadn], [supportsLadnPerSlice, amfHasLadn], [comesToGive [0x79]]),
   ([forItem uasEnabled, supportsUas], [], [comesToSay uasEnabled]),
   ([forItem ranTiming, supportsRanTiming], [], [comesToSay reconnectionRequested]),
   ([forItem smsfChange], [], [comesToSay registrationWithoutRelease]),
   ([forItem disasterPlmns, supportsMint], [], [comesToGive [0x13]]),
   ([forItem disasterPlmns, supportsMintEps], [], [comesToGive [0x13]]),
   ([forItem roamingWaitRange, supportsMint], [], [comesToGive [0x14]]),
   ([forItem roamingWaitRange, supportsMintEps], [], [comesToGive [0x14]]),
   ([forItem waitRange, supportsMint], [], [comesToGive [0x2c]]),
   ([forItem waitRange, supportsMintEps], [], [comesToGive [0x2c]])]

/-- The message may give a new 5G-GUTI, TAI list, service area list, NITZ information, operator-defined access category definitions, SMS indication, T3447 value, an allowed NSSAI to a UE that is not onboarding, a MICO indication to re-negotiate MICO mode. If the UE supports it: NSAG information, the discontinuous coverage maximum time offset, a UE radio capability ID or its deletion indication outside NB-N1 mode, the operator policy on the exemption from service area restrictions, "UAS services enabled", "Reconnection requested" for the RAN timing synchronization, the list of PLMNs for disaster condition and the two wait ranges. LADN information made from the extended LADN information, for a UE that does not support LADN per DNN and S-NSSAI and is subscribed to the LADN DNN for a single S-NSSAI, if the AMF has nothing else. "Registration requested" with "release of N1 NAS signalling connection not required", for a change of the SMSF. -/
abbrev mayGive : Rule (Step toUpdate) where
  sources := [⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.3"⟩, ⟨"24.501", "8.2.19.4"⟩, ⟨"24.501", "8.2.19.5"⟩, ⟨"24.501", "8.2.19.6"⟩, ⟨"24.501", "8.2.19.7"⟩, ⟨"24.501", "8.2.19.8"⟩, ⟨"24.501", "8.2.19.9"⟩, ⟨"24.501", "8.2.19.10"⟩, ⟨"24.501", "8.2.19.11"⟩, ⟨"24.501", "8.2.19.13"⟩, ⟨"24.501", "8.2.19.17"⟩, ⟨"24.501", "8.2.19.18"⟩, ⟨"24.501", "8.2.19.19"⟩, ⟨"24.501", "8.2.19.21"⟩, ⟨"24.501", "8.2.19.22"⟩, ⟨"24.501", "8.2.19.29"⟩, ⟨"24.501", "8.2.19.30"⟩, ⟨"24.501", "8.2.19.31"⟩, ⟨"24.501", "8.2.19.34"⟩, ⟨"24.501", "8.2.19.36"⟩, ⟨"24.501", "8.2.19.41"⟩, ⟨"24.501", "8.2.19.44"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase updateMayGive
  demands x := x.done = true
  respected := { facts := [(forItem guti5g, true)], deed := comesToGive [0x77], done := true }
  broken := { facts := [(forItem guti5g, true)], deed := comesToGive [0x77], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGive.watch : Watch mayGive where read := fun es => onlyAbout (updateMayGive.flatMap (·.2.2)) (networkSteps toUpdate .whole es)

/-! ## S-NSSAIs -/

/-- What happened to the S-NSSAI, and where a CONFIGURATION UPDATE COMMAND then has it, or not. `inEither` over an access: in the allowed NSSAI over this access, or in the partially allowed NSSAI over 3GPP access. -/
def updateLists : List StepCase :=
  [([forItem nssaaSucceeded, over .gpp], [], [(comesToList inEither).over .gpp]),
   ([forItem nssaaSucceeded, over .non], [], [(comesToList inEither).over .non]),
   ([forItem nssaaFailed], [], [comesToList forNssaa]),
   ([forItem nssaaRevoked], [], [comesToList outOfAllowed, comesToList forNssaa]),
   ([forItem maximumReached, supportsExtendedRejectedNssai], [], [comesToList inRejected3]),
   ([forItem newAlternative, supportsReplacement], [], [comesToList asAlternative]),
   ([forItem newAlternative, supportsReplacement], [alreadyAllowed], [comesToList inEither]),
   ([forItem newAlternative, supportsReplacement], [alreadyConfigured], [comesToList configuredNssai]),
   ([forItem replacedAvailable], [], [comesToList outOfAlternative]),
   ([forItem replacedOutsideAos], [], [comesToList outOfEither])]

/-- An S-NSSAI whose NSSAA succeeded is in the allowed NSSAI over the access of the requested S-NSSAI, or in the partially allowed NSSAI over 3GPP access. One whose NSSAA failed is in the rejected NSSAI for the failed or revoked NSSAA, with this cause; one of the allowed NSSAI whose authorization is revoked too, and the message gives an allowed NSSAI without it. One of the allowed NSSAI for which the maximum number of UEs is reached is in the Extended rejected NSSAI IE with this cause, if the UE supports it. An alternative S-NSSAI, for a UE that supports network slice replacement, is in the alternative NSSAI and, if it was not there before, in the allowed or partially allowed NSSAI and in the configured NSSAI. A replaced S-NSSAI that is available again is out of the alternative NSSAI given; one that is not supported outside its NS-AoS, while the alternative one is available, is out of the allowed and partially allowed NSSAI given. -/
abbrev listsSlices : Rule (Step toUpdate .slice) where
  sources := [⟨"24.501", "5.4.4.2"⟩, ⟨"24.501", "8.2.19.5"⟩, ⟨"24.501", "8.2.19.26"⟩, ⟨"24.501", "8.2.19.38"⟩, ⟨"24.501", "8.2.19.42"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase updateLists
  demands x := x.done = true
  respected := { facts := [(forItem nssaaSucceeded, true), (over .gpp, true)], deed := (comesToList inEither).over .gpp, done := true }
  broken := { facts := [(forItem nssaaSucceeded, true), (over .gpp, true)], deed := (comesToList inEither).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsSlices.watch : Watch listsSlices where read := fun es => onlyAbout (updateLists.flatMap (·.2.2)) (networkSteps toUpdate .slice es)

/-- For an S-NSSAI in the Extended rejected NSSAI IE for the maximum number of UEs reached, the AMF may include a back-off timer value. -/
abbrev mayTimeRejection : Rule (Step toUpdate .slice) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is (forItem maximumReached) ∧ x.is supportsExtendedRejectedNssai ∧ x.concerns [comesToList withTimer]
  demands x := x.done = true
  respected := { facts := [(forItem maximumReached, true), (supportsExtendedRejectedNssai, true)], deed := comesToList withTimer, done := true }
  broken := { facts := [(forItem maximumReached, true), (supportsExtendedRejectedNssai, true)], deed := comesToList withTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTimeRejection.watch : Watch mayTimeRejection where read := fun es => onlyAbout [comesToList withTimer] (networkSteps toUpdate .slice es)

/-- If the UE does not support extended rejected NSSAI and the maximum number of UEs is reached for the S-NSSAI, the AMF should include it in the Rejected NSSAI IE with "S-NSSAI not available in the current registration area". -/
abbrev shouldRejectInArea : Rule (Step toUpdate .slice) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.is (forItem maximumReached) ∧ x.isNot supportsExtendedRejectedNssai ∧ x.concerns [comesToList forArea]
  demands x := x.done = true
  respected := { facts := [(forItem maximumReached, true), (supportsExtendedRejectedNssai, false)], deed := comesToList forArea, done := true }
  broken := { facts := [(forItem maximumReached, true), (supportsExtendedRejectedNssai, false)], deed := comesToList forArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldRejectInArea.watch : Watch shouldRejectInArea where read := fun es => onlyAbout [comesToList forArea] (networkSteps toUpdate .slice es)

/-- It should not then include it in the allowed NSSAI. -/
abbrev shouldNotAllow : Rule (Step toUpdate .slice) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.is (forItem maximumReached) ∧ x.isNot supportsExtendedRejectedNssai ∧ x.concerns [comesToList allowedNssai]
  demands x := x.done = false
  respected := { facts := [(forItem maximumReached, true), (supportsExtendedRejectedNssai, false)], deed := comesToList allowedNssai, done := false }
  broken := { facts := [(forItem maximumReached, true), (supportsExtendedRejectedNssai, false)], deed := comesToList allowedNssai, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldNotAllow.watch : Watch shouldNotAllow where read := fun es => onlyAbout [comesToList allowedNssai] (networkSteps toUpdate .slice es)

/-- It may then, based on network policies, start a local implementation specific timer for this S-NSSAI. -/
abbrev mayStartSliceTimer : Rule (Step toUpdate .slice) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is (forItem maximumReached) ∧ x.isNot supportsExtendedRejectedNssai ∧ x.concerns [starts localSliceTimer]
  demands x := x.done = true
  respected := { facts := [(forItem maximumReached, true), (supportsExtendedRejectedNssai, false)], deed := starts localSliceTimer, done := true }
  broken := { facts := [(forItem maximumReached, true), (supportsExtendedRejectedNssai, false)], deed := starts localSliceTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartSliceTimer.watch : Watch mayStartSliceTimer where read := fun es => onlyAbout [starts localSliceTimer] (networkSteps toUpdate .slice es)

/-- When this timer expires, the AMF may remove the S-NSSAI from the rejected NSSAI and update the UE by the generic UE configuration update procedure. -/
abbrev mayRestoreSlice : Rule (Step (expires localSliceTimer) .slice) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.concerns [removesRejected forArea, comesToSend configurationCommandName]
  demands x := x.done = true
  respected := { facts := [], deed := removesRejected forArea, done := true }
  broken := { facts := [], deed := removesRejected forArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRestoreSlice.watch : Watch mayRestoreSlice where read := fun es => onlyAbout [removesRejected forArea, comesToSend configurationCommandName] (networkSteps (expires localSliceTimer) .slice es)

/-- The AMF performs NSAC for an S-NSSAI subject to it before this S-NSSAI is included in the allowed NSSAI of a CONFIGURATION UPDATE COMMAND if EAC mode is activated for it, after it if EAC mode is deactivated. -/
abbrev admitsBeforeOrAfter : Rule Admission where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies _ := True
  demands x := if x.eac then x.before = true else x.after = true
  respected := ⟨true, true, false⟩
  broken := ⟨false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def admitsBeforeOrAfter.watch : Watch admitsBeforeOrAfter where read := admissions

/-- The back-off timer values that the AMF selects for one S-NSSAI, for the UEs that it informs together that the maximum number of UEs is reached.
From: 24.501 5.4.4.2 -/
structure SpreadBackOff where
  values : List UInt8
deriving DecidableEq
/-- The network should select these values so that the timeouts of the informed UEs are not synchronised: they are not all the same. -/
abbrev spreadsBackOff : Rule SpreadBackOff where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := 2 ≤ x.values.length
  demands x := ∃ a ∈ x.values, ∃ b ∈ x.values, a ≠ b
  respected := ⟨[0x21, 0x22, 0x23]⟩
  broken := ⟨[0x21, 0x21, 0x21]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- At the network, for each S-NSSAI, the values given in the commands that come before anything else happens to the UEs. -/
def spreadFrom (es : List Event) : List (Nat × Octets × UInt8) := (nodesOf isNetwork es).flatMap fun l => l.flatMap fun (n, _, s, a) =>
  if s == .deed && a.verb == "sends" && isUpdate (Message.type a.about) then (Message.rejected a.about).filterMap fun r => if r.why == 3 then r.backOff.map fun b => (n, r.slice, b.toUInt8) else none else []
def spreadsBackOff.watch : Watch spreadsBackOff where read := fun es => let l := spreadFrom es; (l.map (·.2.1)).eraseDups.map fun s => let own := l.filter (·.2.1 == s); (own.foldl (fun m x => max m x.1) 0, ⟨own.map (·.2.2)⟩)

/-! ## PDU sessions -/

/-- The UE has an emergency PDU session, and the updated "CAG information list" does not authorize its CAG cell, or only allows CAG cells while its cell is not one. Which other PDU sessions may then be released: single access ones over 3GPP access; MA ones without a PDN connection as a user-plane resource and without user plane resources on non-3GPP access; of the MA ones with user plane resources on both accesses, those on 3GPP access. -/
def cagUpdateFrees : List StepCase :=
  [([forItem cagInformation, hasEmergency, cagCell, sessionOn .gpp], [cellCagAuthorized, emergencySession, maSession], [asksSmfRelease]),
   ([forItem cagInformation, hasEmergency, cagCell, maSession], [cellCagAuthorized, emergencySession, sessionOn .non, pdnLeg], [asksSmfRelease]),
   ([forItem cagInformation, hasEmergency, cagCell, maSession, sessionOn .gpp, sessionOn .non], [cellCagAuthorized, emergencySession], [asksSmfUserPlaneRelease .gpp]),
   ([forItem cagInformation, hasEmergency, onlyViaCag, sessionOn .gpp], [cagCell, emergencySession, maSession], [asksSmfRelease]),
   ([forItem cagInformation, hasEmergency, onlyViaCag, maSession], [cagCell, emergencySession, sessionOn .non, pdnLeg], [asksSmfRelease]),
   ([forItem cagInformation, hasEmergency, onlyViaCag, maSession, sessionOn .gpp, sessionOn .non], [cagCell, emergencySession], [asksSmfUserPlaneRelease .gpp])]

/-- If the AMF needs to update the "CAG information list" of a UE that has an emergency PDU session and can determine that this list keeps the UE from its cell, it may indicate to the SMF to release locally the non-emergency PDU sessions over 3GPP access, and the 3GPP access user plane resources of the MA PDU sessions established on both accesses. -/
abbrev mayFreeForCag : Rule (Step toUpdate .session) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase cagUpdateFrees
  demands x := x.done = true
  respected := { facts := [(forItem cagInformation, true), (hasEmergency, true), (cagCell, true), (sessionOn .gpp, true), (cellCagAuthorized, false), (emergencySession, false), (maSession, false)], deed := asksSmfRelease, done := true }
  broken := { facts := [(forItem cagInformation, true), (hasEmergency, true), (cagCell, true), (sessionOn .gpp, true), (cellCagAuthorized, false), (emergencySession, false), (maSession, false)], deed := asksSmfRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayFreeForCag.watch : Watch mayFreeForCag where read := fun es => onlyAbout (cagUpdateFrees.flatMap (·.2.2)) (networkSteps toUpdate .session es)

/-- It does not indicate to the SMF to release the emergency PDU session. -/
abbrev neverFreesEmergency : Rule (Step toUpdate .session) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (forItem cagInformation) ∧ x.is emergencySession ∧ x.concerns [asksSmfRelease]
  demands x := x.done = false
  respected := { facts := [(forItem cagInformation, true), (emergencySession, true)], deed := asksSmfRelease, done := false }
  broken := { facts := [(forItem cagInformation, true), (emergencySession, true)], deed := asksSmfRelease, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neverFreesEmergency.watch : Watch neverFreesEmergency where read := fun es => onlyAbout [asksSmfRelease] (networkSteps toUpdate .session es)

/-- When a UE operating as an MBSR is no longer authorized for it but allowed to operate as a UE, the AMF can request the SMF to release the PDU session for OAM access. -/
abbrev mayFreeOamSession : Rule (Step toUpdate .session) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is (forItem mbsrNoLonger) ∧ x.is operatesAsMbsr ∧ x.is allowedAsUe ∧ x.is oamSession ∧ x.isNot emergencySession ∧ x.concerns [asksSmfRelease]
  demands x := x.done = true
  respected := { facts := [(forItem mbsrNoLonger, true), (operatesAsMbsr, true), (allowedAsUe, true), (oamSession, true), (emergencySession, false)], deed := asksSmfRelease, done := true }
  broken := { facts := [(forItem mbsrNoLonger, true), (operatesAsMbsr, true), (allowedAsUe, true), (oamSession, true), (emergencySession, false)], deed := asksSmfRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayFreeOamSession.watch : Watch mayFreeOamSession where read := fun es => onlyAbout [asksSmfRelease] (networkSteps toUpdate .session es)

end FiveG.Nas
