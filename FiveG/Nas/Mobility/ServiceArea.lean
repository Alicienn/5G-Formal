import FiveG.Nas.Mobility.Vocabulary

/-! Service area restrictions, and mobile initiated connection only mode (24.501 5.3.5, 5.3.6). -/
namespace FiveG.Nas

def serviceAreaNotOverNon3gppCases : List StepCase :=
  [([onNon3gppNotWireline], [], [appliesServiceArea])]

/-- Service area restrictions apply only to 3GPP access and to wireline access: none applies over untrusted or trusted non-3GPP access. -/
abbrev serviceAreaNotOverNon3gpp : Rule (Step serviceAreaMoment) where
  sources := [⟨"24.501", "5.3.5.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase serviceAreaNotOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [(onNon3gppNotWireline, true)], deed := appliesServiceArea, done := false }
  broken := { facts := [(onNon3gppNotWireline, true)], deed := appliesServiceArea, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceAreaNotOverNon3gpp.watch : Watch serviceAreaNotOverNon3gpp where read := fun es => onlyAbout (serviceAreaNotOverNon3gppCases.flatMap (·.2.2)) (ueSteps serviceAreaMoment .whole es ++ networkSteps serviceAreaMoment .whole es)

def mayConveyHpaseCases : List StepCase :=
  [([inAcceptOrCommand, highPriorityUe, supportsHpaep], [], [conveysHpase])]

/-- The network may convey its policy on exemption of high priority access UEs in the HPASE bit of the REGISTRATION ACCEPT or the CONFIGURATION UPDATE COMMAND, to a UE that supports HPAEP. -/
abbrev mayConveyHpase : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.5.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayConveyHpaseCases
  demands x := x.done = true
  respected := { facts := [(inAcceptOrCommand, true), (highPriorityUe, true), (supportsHpaep, true)], deed := conveysHpase, done := true }
  broken := { facts := [(inAcceptOrCommand, true), (highPriorityUe, true), (supportsHpaep, true)], deed := conveysHpase, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayConveyHpase.watch : Watch mayConveyHpase where read := fun es => onlyAbout (mayConveyHpaseCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def oneKindOfAreaCases : List StepCase :=
  [([inAcceptOrCommand], [], [putsBothAreas, putsTooManyTas, putsForeignTas])]

/-- The network sends one kind of area only, allowed or non-allowed; a non-allowed area, or an allowed area that is not all of them, counts 16 tracking areas or fewer; each of them in the registered SNPN, or in the registered PLMN or one of its equivalent PLMNs of the registration area. -/
abbrev oneKindOfArea : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oneKindOfAreaCases
  demands x := x.done = false
  respected := { facts := [(inAcceptOrCommand, true)], deed := putsBothAreas, done := false }
  broken := { facts := [(inAcceptOrCommand, true)], deed := putsBothAreas, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneKindOfArea.watch : Watch oneKindOfArea where read := fun es => onlyAbout (oneKindOfAreaCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def allAllowedWithoutListCases : List StepCase :=
  [([noServiceAreaList], [], [treatsAllAllowed, deletes allowedTas, deletes nonAllowedTas])]

/-- Without Service area list IE in the REGISTRATION ACCEPT, the UE treats all tracking areas of the registered PLMN and its equivalents in the registration area, or of the registered SNPN, as allowed area, and deletes its stored list of allowed or non-allowed tracking areas. -/
abbrev allAllowedWithoutList : Rule (Step getsRegistrationAccept) where
  sources := [⟨"24.501", "5.3.5.2"⟩, ⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allAllowedWithoutListCases
  demands x := x.done = true
  respected := { facts := [(noServiceAreaList, true)], deed := treatsAllAllowed, done := true }
  broken := { facts := [(noServiceAreaList, true)], deed := treatsAllAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allAllowedWithoutList.watch : Watch allAllowedWithoutList where read := fun es => onlyAbout (allAllowedWithoutListCases.flatMap (·.2.2)) (ueSteps getsRegistrationAccept .whole es)

def storesAllowedAreaCases : List StepCase :=
  [([allowedIndication], [allTaisAllowed], [deletes allowedTas, storesAllowedTasGiven, deletes nonAllowedTas]),
   ([allowedIndication, allTaisAllowed], [], [treatsAllAllowed, deletes allowedTas, deletes nonAllowedTas])]

/-- Given an allowed area that is not of the type covering everything, the UE deletes its old list of allowed tracking areas, stores the new ones as this list, and deletes any list of non-allowed tracking areas; given the type covering everything, it treats all tracking areas of the registered PLMN and its equivalents, or of the registered SNPN, as allowed area and deletes its stored lists. -/
abbrev storesAllowedArea : Rule (Step getsServiceAreaList) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesAllowedAreaCases
  demands x := x.done = true
  respected := { facts := [(allowedIndication, true), (allTaisAllowed, false)], deed := deletes allowedTas, done := true }
  broken := { facts := [(allowedIndication, true), (allTaisAllowed, false)], deed := deletes allowedTas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesAllowedArea.watch : Watch storesAllowedArea where read := fun es => onlyAbout (storesAllowedAreaCases.flatMap (·.2.2)) (ueSteps getsServiceAreaList .whole es)

def storesNonAllowedAreaCases : List StepCase :=
  [([], [allowedIndication], [deletes nonAllowedTas, storesNonAllowedTasGiven, deletes allowedTas])]

/-- Given a non-allowed area, the UE deletes its old list of non-allowed tracking areas, stores the new ones as this list, and deletes any list of allowed tracking areas. -/
abbrev storesNonAllowedArea : Rule (Step getsServiceAreaList) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesNonAllowedAreaCases
  demands x := x.done = true
  respected := { facts := [(allowedIndication, false)], deed := deletes nonAllowedTas, done := true }
  broken := { facts := [(allowedIndication, false)], deed := deletes nonAllowedTas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesNonAllowedArea.watch : Watch storesNonAllowedArea where read := fun es => onlyAbout (storesNonAllowedAreaCases.flatMap (·.2.2)) (ueSteps getsServiceAreaList .whole es)

def normalServiceInsideAreaCases : List StepCase :=
  [([registeredOk, hasAllowedList, taiInAllowed], [highPriority], [inNormal, mayStartAnyProcedure]),
   ([registeredOk, hasNonAllowedList, campedInRa], [highPriority, taiInNonAllowed], [inNormal, mayStartAnyProcedure]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, taiInAllowed], [], [inNormal, mayStartAnyProcedure]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, campedInRa], [taiInNonAllowed], [inNormal, mayStartAnyProcedure])]

/-- A UE subject to service area restrictions and successfully registered stays in or enters 5GMM-REGISTERED.NORMAL-SERVICE, and may initiate any 5GMM and 5GSM procedure, while its current TAI is in its list of allowed tracking areas, or while it camps in the registration area out of its list of non-allowed tracking areas. -/
abbrev normalServiceInsideArea : Rule (Step serviceAreaMoment) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase normalServiceInsideAreaCases
  demands x := x.done = true
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (taiInAllowed, true), (highPriority, false)], deed := inNormal, done := true }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (taiInAllowed, true), (highPriority, false)], deed := inNormal, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def normalServiceInsideArea.watch : Watch normalServiceInsideArea where read := fun es => onlyAbout (normalServiceInsideAreaCases.flatMap (·.2.2)) (ueSteps serviceAreaMoment .whole es)

def nonAllowedServiceOutsideAreaCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa], [highPriority, taiInAllowed], [enters registeredNonAllowed]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed], [highPriority], [enters registeredNonAllowed]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa], [taiInAllowed], [enters registeredNonAllowed]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed], [], [enters registeredNonAllowed])]

/-- Such a UE enters 5GMM-REGISTERED.NON-ALLOWED-SERVICE while it camps in the registration area out of its list of allowed tracking areas, or while its current TAI is in its list of non-allowed tracking areas. -/
abbrev nonAllowedServiceOutsideArea : Rule (Step serviceAreaMoment) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nonAllowedServiceOutsideAreaCases
  demands x := x.done = true
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false)], deed := enters registeredNonAllowed, done := true }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false)], deed := enters registeredNonAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonAllowedServiceOutsideArea.watch : Watch nonAllowedServiceOutsideArea where read := fun es => onlyAbout (nonAllowedServiceOutsideAreaCases.flatMap (·.2.2)) (ueSteps serviceAreaMoment .whole es)

def noUplinkStatusInRestrictedUpdateCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa], [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, hasAllowedList, campedInRa, connected .gpp], [highPriority, taiInAllowed, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, hasAllowedList, campedInRa, rrcInactive], [highPriority, taiInAllowed, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed], [highPriority, connected .gpp, rrcInactive, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp], [highPriority, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive], [highPriority, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa], [taiInAllowed, connected .gpp, rrcInactive, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp], [taiInAllowed, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, rrcInactive], [taiInAllowed, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed], [connected .gpp, rrcInactive, forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp], [forEmergency], [includesUplinkInUpdate]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive], [forEmergency], [includesUplinkInUpdate])]

/-- There, in any mode over 3GPP access, it includes no Uplink data status IE in a registration for mobility and periodic registration update, except for emergency services. -/
abbrev noUplinkStatusInRestrictedUpdate : Rule (Step startsMobilityUpdate) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUplinkStatusInRestrictedUpdateCases
  demands x := x.done = false
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (forEmergency, false)], deed := includesUplinkInUpdate, done := false }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (forEmergency, false)], deed := includesUplinkInUpdate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUplinkStatusInRestrictedUpdate.watch : Watch noUplinkStatusInRestrictedUpdate where read := fun es => onlyAbout (noUplinkStatusInRestrictedUpdateCases.flatMap (·.2.2)) (ueSteps startsMobilityUpdate .whole es)

def noFollowOnInRestrictedUpdateCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa], [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [setsFollowOnPending]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed], [highPriority, connected .gpp, rrcInactive, forEmergency, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [setsFollowOnPending]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa], [taiInAllowed, connected .gpp, rrcInactive, forEmergency, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [setsFollowOnPending]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed], [connected .gpp, rrcInactive, forEmergency, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [setsFollowOnPending])]

/-- There, in 5GMM-IDLE mode, with or without suspend indication, it does not set Follow-on request pending in such a registration, except for emergency services, a change of 3GPP PS data off UE status, or sending an SOR transparent container, a UE policy container or a UE parameters update transparent container. -/
abbrev noFollowOnInRestrictedUpdate : Rule (Step startsMobilityUpdate) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFollowOnInRestrictedUpdateCases
  demands x := x.done = false
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (forEmergency, false), (dataOffChange, false), (sendsSorPurpose, false), (sendsPolicyPurpose, false), (sendsParametersPurpose, false)], deed := setsFollowOnPending, done := false }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (forEmergency, false), (dataOffChange, false), (sendsSorPurpose, false), (sendsPolicyPurpose, false), (sendsParametersPurpose, false)], deed := setsFollowOnPending, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFollowOnInRestrictedUpdate.watch : Watch noFollowOnInRestrictedUpdate where read := fun es => onlyAbout (noFollowOnInRestrictedUpdateCases.flatMap (·.2.2)) (ueSteps startsMobilityUpdate .whole es)

def noServiceWhenIdleRestrictedCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa], [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [startsServiceRequest]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed], [highPriority, connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [startsServiceRequest]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa], [taiInAllowed, connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [startsServiceRequest]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed], [connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [startsServiceRequest]),
   ([registeredOk, hasAllowedList, campedInRa], [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [asksResume]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed], [highPriority, connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [asksResume]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa], [taiInAllowed, connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [asksResume]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed], [connected .gpp, rrcInactive, forEmergency, forFallbackPurpose, forPagingPurpose, notificationOverNon3gpp, dataOffChange, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose], [asksResume])]

/-- There, in 5GMM-IDLE mode, it neither initiates a service request nor asks the lower layers to resume a suspended connection, except for emergency services, emergency services fallback, answering paging or a notification received over non-3GPP access, a change of 3GPP PS data off UE status, or sending an SOR transparent container, a UE policy container or a UE parameters update transparent container. -/
abbrev noServiceWhenIdleRestricted : Rule (Step serviceToStart) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noServiceWhenIdleRestrictedCases
  demands x := x.done = false
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (forEmergency, false), (forFallbackPurpose, false), (forPagingPurpose, false), (notificationOverNon3gpp, false), (dataOffChange, false), (sendsSorPurpose, false), (sendsPolicyPurpose, false), (sendsParametersPurpose, false)], deed := startsServiceRequest, done := false }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (forEmergency, false), (forFallbackPurpose, false), (forPagingPurpose, false), (notificationOverNon3gpp, false), (dataOffChange, false), (sendsSorPurpose, false), (sendsPolicyPurpose, false), (sendsParametersPurpose, false)], deed := startsServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServiceWhenIdleRestricted.watch : Watch noServiceWhenIdleRestricted where read := fun es => onlyAbout (noServiceWhenIdleRestrictedCases.flatMap (·.2.2)) (ueSteps serviceToStart .whole es)

def noServiceWhenConnectedRestrictedCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa, connected .gpp], [highPriority, taiInAllowed, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [startsServiceRequest]),
   ([registeredOk, hasAllowedList, campedInRa, rrcInactive], [highPriority, taiInAllowed, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [startsServiceRequest]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp], [highPriority, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [startsServiceRequest]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive], [highPriority, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [startsServiceRequest]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp], [taiInAllowed, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [startsServiceRequest]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, rrcInactive], [taiInAllowed, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [startsServiceRequest]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp], [forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [startsServiceRequest]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive], [forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [startsServiceRequest]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp], [highPriority, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [asksResume]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive], [highPriority, forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [asksResume]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp], [forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [asksResume]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive], [forEmergency, forFallbackPurpose, forPagingPurpose, forNotificationPurpose], [asksResume])]

/-- In 5GMM-CONNECTED mode, with or without RRC inactive indication, it initiates no service request except for emergency services, emergency services fallback, or answering paging or a notification; with a list of non-allowed tracking areas it does not ask to resume a suspended connection either, with the same exceptions. -/
abbrev noServiceWhenConnectedRestricted : Rule (Step serviceToStart) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noServiceWhenConnectedRestrictedCases
  demands x := x.done = false
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), ((connected .gpp), true), (highPriority, false), (taiInAllowed, false), (forEmergency, false), (forFallbackPurpose, false), (forPagingPurpose, false), (forNotificationPurpose, false)], deed := startsServiceRequest, done := false }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), ((connected .gpp), true), (highPriority, false), (taiInAllowed, false), (forEmergency, false), (forFallbackPurpose, false), (forPagingPurpose, false), (forNotificationPurpose, false)], deed := startsServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServiceWhenConnectedRestricted.watch : Watch noServiceWhenConnectedRestricted where read := fun es => onlyAbout (noServiceWhenConnectedRestrictedCases.flatMap (·.2.2)) (ueSteps serviceToStart .whole es)

def noUplinkStatusInRestrictedServiceCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa], [highPriority, taiInAllowed, connected .gpp, rrcInactive, forEmergency], [includesUplinkStatusIe]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed], [highPriority, connected .gpp, rrcInactive, forEmergency], [includesUplinkStatusIe]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa], [taiInAllowed, connected .gpp, rrcInactive, forEmergency], [includesUplinkStatusIe]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed], [connected .gpp, rrcInactive, forEmergency], [includesUplinkStatusIe]),
   ([registeredOk, hasAllowedList, campedInRa, connected .gpp], [highPriority, taiInAllowed, forEmergency], [includesUplinkStatusIe]),
   ([registeredOk, hasAllowedList, campedInRa, rrcInactive], [highPriority, taiInAllowed, forEmergency], [includesUplinkStatusIe]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp], [taiInAllowed, forEmergency], [includesUplinkStatusIe]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, rrcInactive], [taiInAllowed, forEmergency], [includesUplinkStatusIe]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp], [highPriority, forEmergency, forHighPriorityPurpose], [includesUplinkStatusIe]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive], [highPriority, forEmergency, forHighPriorityPurpose], [includesUplinkStatusIe]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp], [forEmergency, forHighPriorityPurpose], [includesUplinkStatusIe]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive], [forEmergency, forHighPriorityPurpose], [includesUplinkStatusIe])]

/-- There, it includes no Uplink data status IE in a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST except for emergency services, or, in 5GMM-CONNECTED mode with a list of non-allowed tracking areas, for high priority access. -/
abbrev noUplinkStatusInRestrictedService : Rule (Step fillsServiceRequest) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUplinkStatusInRestrictedServiceCases
  demands x := x.done = false
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (forEmergency, false)], deed := includesUplinkStatusIe, done := false }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (forEmergency, false)], deed := includesUplinkStatusIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUplinkStatusInRestrictedService.watch : Watch noUplinkStatusInRestrictedService where read := fun es => onlyAbout (noUplinkStatusInRestrictedServiceCases.flatMap (·.2.2)) (ueSteps fillsServiceRequest .whole es)

def uplinkOnlyForEmergencySessionCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa, forEmergency], [highPriority, taiInAllowed, connected .gpp, rrcInactive], [pendingOnlyEmergency]),
   ([registeredOk, hasAllowedList, campedInRa, connected .gpp, forEmergency], [highPriority, taiInAllowed], [pendingOnlyEmergency]),
   ([registeredOk, hasAllowedList, campedInRa, rrcInactive, forEmergency], [highPriority, taiInAllowed], [pendingOnlyEmergency]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, forEmergency], [highPriority, connected .gpp, rrcInactive], [pendingOnlyEmergency]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp, forEmergency], [highPriority], [pendingOnlyEmergency]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive, forEmergency], [highPriority], [pendingOnlyEmergency]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, forEmergency], [taiInAllowed, connected .gpp, rrcInactive], [pendingOnlyEmergency]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp, forEmergency], [taiInAllowed], [pendingOnlyEmergency]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, rrcInactive, forEmergency], [taiInAllowed], [pendingOnlyEmergency]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, forEmergency], [connected .gpp, rrcInactive], [pendingOnlyEmergency]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp, forEmergency], [], [pendingOnlyEmergency]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive, forEmergency], [], [pendingOnlyEmergency])]

/-- For emergency services, it indicates uplink data pending only for the PDU session for emergency services. -/
abbrev uplinkOnlyForEmergencySession : Rule (Step fillsServiceRequest) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase uplinkOnlyForEmergencySessionCases
  demands x := x.done = true
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (forEmergency, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false)], deed := pendingOnlyEmergency, done := true }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (forEmergency, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false)], deed := pendingOnlyEmergency, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkOnlyForEmergencySession.watch : Watch uplinkOnlyForEmergencySession where read := fun es => onlyAbout (uplinkOnlyForEmergencySessionCases.flatMap (·.2.2)) (ueSteps fillsServiceRequest .whole es)

def allowedStatusWhenRestrictedCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa, hasEmergencySession], [highPriority, taiInAllowed, connected .gpp, rrcInactive, isNotification], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, hasEmergencySession], [highPriority, connected .gpp, rrcInactive, isNotification], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, hasEmergencySession], [taiInAllowed, connected .gpp, rrcInactive, isNotification], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, hasEmergencySession], [connected .gpp, rrcInactive, isNotification], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, hasAllowedList, campedInRa], [highPriority, taiInAllowed, connected .gpp, rrcInactive, isNotification, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed], [highPriority, connected .gpp, rrcInactive, isNotification, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa], [taiInAllowed, connected .gpp, rrcInactive, isNotification, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed], [connected .gpp, rrcInactive, isNotification, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, hasAllowedList, campedInRa, connected .gpp, isNotification, hasEmergencySession], [highPriority, taiInAllowed], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, hasAllowedList, campedInRa, rrcInactive, isNotification, hasEmergencySession], [highPriority, taiInAllowed], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp, isNotification, hasEmergencySession], [highPriority], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive, isNotification, hasEmergencySession], [highPriority], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp, isNotification, hasEmergencySession], [taiInAllowed], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, rrcInactive, isNotification, hasEmergencySession], [taiInAllowed], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp, isNotification, hasEmergencySession], [], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive, isNotification, hasEmergencySession], [], [givesAllowedStatus, allowsChosenSessions]),
   ([registeredOk, hasAllowedList, campedInRa, connected .gpp, isNotification], [highPriority, taiInAllowed, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, hasAllowedList, campedInRa, rrcInactive, isNotification], [highPriority, taiInAllowed, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp, isNotification], [highPriority, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive, isNotification], [highPriority, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp, isNotification], [taiInAllowed, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, rrcInactive, isNotification], [taiInAllowed, hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp, isNotification], [hasEmergencySession], [givesAllowedStatus, allowsNoSession]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive, isNotification], [hasEmergencySession], [givesAllowedStatus, allowsNoSession])]

/-- There, answering a paging (in 5GMM-IDLE mode) or a notification (in 5GMM-CONNECTED mode) that indicates non-3GPP access, it includes the Allowed PDU session status IE; with an emergency PDU session established it marks as allowed over 3GPP access the sessions it chooses, otherwise it marks every session as not allowed there. -/
abbrev allowedStatusWhenRestricted : Rule (Step answersNon3gppPaging) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allowedStatusWhenRestrictedCases
  demands x := x.done = true
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (hasEmergencySession, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (isNotification, false)], deed := givesAllowedStatus, done := true }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), (hasEmergencySession, true), (highPriority, false), (taiInAllowed, false), ((connected .gpp), false), (rrcInactive, false), (isNotification, false)], deed := givesAllowedStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedStatusWhenRestricted.watch : Watch allowedStatusWhenRestricted where read := fun es => onlyAbout (allowedStatusWhenRestrictedCases.flatMap (·.2.2)) (ueSteps answersNon3gppPaging .whole es)

def noSmWhenRestrictedCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa, connected .gpp], [highPriority, taiInAllowed, forEmergency, dataOffChange], [startsSmProcedure]),
   ([registeredOk, hasAllowedList, campedInRa, rrcInactive], [highPriority, taiInAllowed, forEmergency, dataOffChange], [startsSmProcedure]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp], [highPriority, forEmergency, dataOffChange], [startsSmProcedure]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive], [highPriority, forEmergency, dataOffChange], [startsSmProcedure]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp], [taiInAllowed, forEmergency, dataOffChange], [startsSmProcedure]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, rrcInactive], [taiInAllowed, forEmergency, dataOffChange], [startsSmProcedure]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp], [forEmergency, dataOffChange], [startsSmProcedure]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive], [forEmergency, dataOffChange], [startsSmProcedure])]

/-- There, in 5GMM-CONNECTED mode, it initiates no 5GSM procedure except for emergency services or a change of 3GPP PS data off UE status. -/
abbrev noSmWhenRestricted : Rule (Step smToStart) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noSmWhenRestrictedCases
  demands x := x.done = false
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), ((connected .gpp), true), (highPriority, false), (taiInAllowed, false), (forEmergency, false), (dataOffChange, false)], deed := startsSmProcedure, done := false }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), ((connected .gpp), true), (highPriority, false), (taiInAllowed, false), (forEmergency, false), (dataOffChange, false)], deed := startsSmProcedure, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSmWhenRestricted.watch : Watch noSmWhenRestricted where read := fun es => onlyAbout (noSmWhenRestrictedCases.flatMap (·.2.2)) (ueSteps smToStart .whole es)

def transportWhenRestrictedCases : List StepCase :=
  [([registeredOk, hasAllowedList, campedInRa, connected .gpp], [highPriority, taiInAllowed, carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot], [performsTransport]),
   ([registeredOk, hasAllowedList, campedInRa, rrcInactive], [highPriority, taiInAllowed, carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot], [performsTransport]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, connected .gpp], [highPriority, carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot], [performsTransport]),
   ([registeredOk, hasNonAllowedList, taiInNonAllowed, rrcInactive], [highPriority, carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot], [performsTransport]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, connected .gpp], [taiInAllowed, carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot], [performsTransport]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasAllowedList, campedInRa, rrcInactive], [taiInAllowed, carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot], [performsTransport]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, connected .gpp], [carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot], [performsTransport]),
   ([registeredOk, highPriority, highPriorityNotExempt, hasNonAllowedList, taiInNonAllowed, rrcInactive], [carriesAllowedSm, carriesNetworkSm, carriesSmsPayload, carriesLpp, carriesUppCmi, carriesSlpp, carriesLcs, sendsSorPurpose, sendsPolicyPurpose, sendsParametersPurpose, carriesCiot], [performsTransport])]

/-- There, in 5GMM-CONNECTED mode, it does not perform the NAS transport procedure for anything but: SMS; LPP; SLPP; location services messages; UPP-CMI, SOR, UE policy, UE parameters update or CIoT user data containers; 5GSM messages of procedures started by the network, or that it may start there. -/
abbrev transportWhenRestricted : Rule (Step transportToStart) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportWhenRestrictedCases
  demands x := x.done = false
  respected := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), ((connected .gpp), true), (highPriority, false), (taiInAllowed, false), (carriesAllowedSm, false), (carriesNetworkSm, false), (carriesSmsPayload, false), (carriesLpp, false), (carriesUppCmi, false), (carriesSlpp, false), (carriesLcs, false), (sendsSorPurpose, false), (sendsPolicyPurpose, false), (sendsParametersPurpose, false), (carriesCiot, false)], deed := performsTransport, done := false }
  broken := { facts := [(registeredOk, true), (hasAllowedList, true), (campedInRa, true), ((connected .gpp), true), (highPriority, false), (taiInAllowed, false), (carriesAllowedSm, false), (carriesNetworkSm, false), (carriesSmsPayload, false), (carriesLpp, false), (carriesUppCmi, false), (carriesSlpp, false), (carriesLcs, false), (sendsSorPurpose, false), (sendsPolicyPurpose, false), (sendsParametersPurpose, false), (carriesCiot, false)], deed := performsTransport, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportWhenRestricted.watch : Watch transportWhenRestricted where read := fun es => onlyAbout (transportWhenRestrictedCases.flatMap (·.2.2)) (ueSteps transportToStart .whole es)

def erasesAreaListsCases : List StepCase :=
  [([], [], [deletes allowedTas, deletes nonAllowedTas])]

/-- Both area lists are erased by the UE when it is switched off, when its UICC holding the USIM is taken out, and when the subscriber data entry of the SNPN changes. -/
abbrev erasesAreaLists : Rule (Step switchOffOrUsim) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase erasesAreaListsCases
  demands x := x.done = true
  respected := { facts := [], deed := deletes allowedTas, done := true }
  broken := { facts := [], deed := deletes allowedTas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def erasesAreaLists.watch : Watch erasesAreaLists where read := fun es => onlyAbout (erasesAreaListsCases.flatMap (·.2.2)) (ueSteps switchOffOrUsim .whole es)

def forbiddenLeavesAreaListsCases : List StepCase :=
  [([forbiddenByRegistrationReject, taWasAllowed], [], [removesTaFromAllowed]),
   ([forbiddenByRegistrationReject, taWasNonAllowed], [], [removesTaFromNonAllowed])]

/-- A tracking area added to a list of 5GS forbidden tracking areas as 5.5.1.2.5 or 5.5.1.3.5 say is removed from the list of allowed tracking areas, and from that of non-allowed tracking areas, where it is. Additions for other reasons are not concerned. -/
abbrev forbiddenLeavesAreaLists : Rule (Step forbiddenTaAdded) where
  sources := [⟨"24.501", "5.3.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forbiddenLeavesAreaListsCases
  demands x := x.done = true
  respected := { facts := [(forbiddenByRegistrationReject, true), (taWasAllowed, true)], deed := removesTaFromAllowed, done := true }
  broken := { facts := [(forbiddenByRegistrationReject, true), (taWasAllowed, true)], deed := removesTaFromAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenLeavesAreaLists.watch : Watch forbiddenLeavesAreaLists where read := fun es => onlyAbout (forbiddenLeavesAreaListsCases.flatMap (·.2.2)) (ueSteps forbiddenTaAdded .whole es)

def enforcesAfterCause28Cases : List StepCase :=
  [([wirelineNode], [], [enforcesWirelineRestrictions, enters registeredNonAllowed])]

/-- Upon #28 over wireline access in a SERVICE REJECT, a DL NAS TRANSPORT of N1 SM information or the PDU session reactivation result error cause IE of a REGISTRATION ACCEPT, the 5G-RG, or the W-AGF acting on behalf of an FN-CRG or an N5GC device, starts enforcing the wireline access service area restrictions and enters 5GMM-REGISTERED.NON-ALLOWED-SERVICE. -/
abbrev enforcesAfterCause28 : Rule (Step getsRestrictionOverWireline) where
  sources := [⟨"24.501", "5.3.5.3"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase enforcesAfterCause28Cases
  demands x := x.done = true
  respected := { facts := [(wirelineNode, true)], deed := enforcesWirelineRestrictions, done := true }
  broken := { facts := [(wirelineNode, true)], deed := enforcesWirelineRestrictions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def enforcesAfterCause28.watch : Watch enforcesAfterCause28 where read := fun es => onlyAbout (enforcesAfterCause28Cases.flatMap (·.2.2)) (ueSteps getsRestrictionOverWireline .whole es)

def wirelineNoUplinkStatusCases : List StepCase :=
  [([wirelineNode, wirelineNonAllowed], [connectedOverWireline, forEmergency, forHighPriorityPurpose], [includesUplinkInUpdate]),
   ([wirelineNode, wirelineNonAllowed, connectedOverWireline], [forEmergency, forFallbackPurpose, forHighPriorityPurpose], [includesUplinkInUpdate])]

/-- In 5GMM-REGISTERED.NON-ALLOWED-SERVICE over wireline access, it includes no Uplink data status IE in a registration for mobility and periodic registration update, except for emergency services or high priority access, and also emergency services fallback in 5GMM-CONNECTED mode. -/
abbrev wirelineNoUplinkStatus : Rule (Step startsMobilityUpdate) where
  sources := [⟨"24.501", "5.3.5.3"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase wirelineNoUplinkStatusCases
  demands x := x.done = false
  respected := { facts := [(wirelineNode, true), (wirelineNonAllowed, true), (connectedOverWireline, false), (forEmergency, false), (forHighPriorityPurpose, false)], deed := includesUplinkInUpdate, done := false }
  broken := { facts := [(wirelineNode, true), (wirelineNonAllowed, true), (connectedOverWireline, false), (forEmergency, false), (forHighPriorityPurpose, false)], deed := includesUplinkInUpdate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineNoUplinkStatus.watch : Watch wirelineNoUplinkStatus where read := fun es => onlyAbout (wirelineNoUplinkStatusCases.flatMap (·.2.2)) (ueSteps startsMobilityUpdate .whole es)

def wirelineNoServiceCases : List StepCase :=
  [([wirelineNode, wirelineNonAllowed], [connectedOverWireline, forEmergency, forFallbackPurpose, forHighPriorityPurpose], [startsServiceRequest]),
   ([wirelineNode, wirelineNonAllowed, connectedOverWireline], [forEmergency, forHighPriorityPurpose], [startsServiceRequest])]

/-- There it initiates no service request except for emergency services or high priority access, and also emergency services fallback in 5GMM-IDLE mode. -/
abbrev wirelineNoService : Rule (Step serviceToStart) where
  sources := [⟨"24.501", "5.3.5.3"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase wirelineNoServiceCases
  demands x := x.done = false
  respected := { facts := [(wirelineNode, true), (wirelineNonAllowed, true), (connectedOverWireline, false), (forEmergency, false), (forFallbackPurpose, false), (forHighPriorityPurpose, false)], deed := startsServiceRequest, done := false }
  broken := { facts := [(wirelineNode, true), (wirelineNonAllowed, true), (connectedOverWireline, false), (forEmergency, false), (forFallbackPurpose, false), (forHighPriorityPurpose, false)], deed := startsServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineNoService.watch : Watch wirelineNoService where read := fun es => onlyAbout (wirelineNoServiceCases.flatMap (·.2.2)) (ueSteps serviceToStart .whole es)

def wirelineNoSmCases : List StepCase :=
  [([wirelineNode, wirelineNonAllowed, connectedOverWireline], [forEmergency, forHighPriorityPurpose], [startsSmProcedure])]

/-- There, in 5GMM-CONNECTED mode, it initiates no 5GSM procedure except for emergency services or high priority access. -/
abbrev wirelineNoSm : Rule (Step smToStart) where
  sources := [⟨"24.501", "5.3.5.3"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase wirelineNoSmCases
  demands x := x.done = false
  respected := { facts := [(wirelineNode, true), (wirelineNonAllowed, true), (connectedOverWireline, true), (forEmergency, false), (forHighPriorityPurpose, false)], deed := startsSmProcedure, done := false }
  broken := { facts := [(wirelineNode, true), (wirelineNonAllowed, true), (connectedOverWireline, true), (forEmergency, false), (forHighPriorityPurpose, false)], deed := startsSmProcedure, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wirelineNoSm.watch : Watch wirelineNoSm where read := fun es => onlyAbout (wirelineNoSmCases.flatMap (·.2.2)) (ueSteps smToStart .whole es)

def rgStopsEnforcingCases : List StepCase :=
  [([is5gRg, enforcingWireline], [], [enforcesWirelineRestrictions])]

/-- The 5G-RG stops enforcing the wireline access service area restrictions when it is switched off, its UICC is removed or it starts using another wireline access network. -/
abbrev rgStopsEnforcing : Rule (Step rgStopsTrigger) where
  sources := [⟨"24.501", "5.3.5.3"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgStopsEnforcingCases
  demands x := x.done = false
  respected := { facts := [(is5gRg, true), (enforcingWireline, true)], deed := enforcesWirelineRestrictions, done := false }
  broken := { facts := [(is5gRg, true), (enforcingWireline, true)], deed := enforcesWirelineRestrictions, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgStopsEnforcing.watch : Watch rgStopsEnforcing where read := fun es => onlyAbout (rgStopsEnforcingCases.flatMap (·.2.2)) (ueSteps rgStopsTrigger .whole es)

def wagfStopsEnforcingCases : List StepCase :=
  [([wagfForFnCrg, enforcingWireline], [], [enforcesWirelineRestrictions]),
   ([wagfForN5gcOfCrg, enforcingWireline], [], [enforcesWirelineRestrictions])]

/-- The W-AGF acting on behalf of the FN-CRG, or of an N5GC device that it serves, stops enforcing them when it determines that the FN-CRG is switched off. -/
abbrev wagfStopsEnforcing : Rule (Step fnCrgOff) where
  sources := [⟨"24.501", "5.3.5.3"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfStopsEnforcingCases
  demands x := x.done = false
  respected := { facts := [(wagfForFnCrg, true), (enforcingWireline, true)], deed := enforcesWirelineRestrictions, done := false }
  broken := { facts := [(wagfForFnCrg, true), (enforcingWireline, true)], deed := enforcesWirelineRestrictions, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfStopsEnforcing.watch : Watch wagfStopsEnforcing where read := fun es => onlyAbout (wagfStopsEnforcingCases.flatMap (·.2.2)) (ueSteps fnCrgOff .whole es)

def noMicoRequestWhenExcludedCases : List StepCase :=
  [([], [via3gpp], [asksMicoMode]),
   ([via3gpp, initialForEmergency], [], [asksMicoMode]),
   ([via3gpp, updateForEmergencyAttempting], [], [asksMicoMode]),
   ([via3gpp, mobilityUpdate, hasEmergencySession], [], [asksMicoMode])]

/-- The UE requests MICO mode neither over non-3GPP access nor, over 3GPP access, in an initial registration for emergency services or for an emergency PDU session, in a mobility and periodic registration update for an emergency PDU session in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE, or in a mobility and periodic registration update with an emergency PDU session established. -/
abbrev noMicoRequestWhenExcluded : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noMicoRequestWhenExcludedCases
  demands x := x.done = false
  respected := { facts := [(via3gpp, false)], deed := asksMicoMode, done := false }
  broken := { facts := [(via3gpp, false)], deed := asksMicoMode, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMicoRequestWhenExcluded.watch : Watch noMicoRequestWhenExcluded where read := fun es => onlyAbout (noMicoRequestWhenExcludedCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def mayAskActiveTimeCases : List StepCase :=
  [([micoAsked], [], [asksActiveTime]),
   ([micoAsked, activeTimeAsked], [], [asksT3512Value])]

/-- With MICO mode, the UE may request an active time value; with it, it may include the Requested T3512 value IE. -/
abbrev mayAskActiveTime : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskActiveTimeCases
  demands x := x.done = true
  respected := { facts := [(micoAsked, true)], deed := asksActiveTime, done := true }
  broken := { facts := [(micoAsked, true)], deed := asksActiveTime, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskActiveTime.watch : Watch mayAskActiveTime where read := fun es => onlyAbout (mayAskActiveTimeCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def micoOnlyWhenGivenCases : List StepCase :=
  [([], [micoGivenLastTime], [usesMicoMode])]

/-- The UE uses MICO mode only if the network gave the MICO indication IE in the last registration procedure. -/
abbrev micoOnlyWhenGiven : Rule (Step usesMico) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase micoOnlyWhenGivenCases
  demands x := x.done = false
  respected := { facts := [(micoGivenLastTime, false)], deed := usesMicoMode, done := false }
  broken := { facts := [(micoGivenLastTime, false)], deed := usesMicoMode, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoOnlyWhenGiven.watch : Watch micoOnlyWhenGiven where read := fun es => onlyAbout (micoOnlyWhenGivenCases.flatMap (·.2.2)) (ueSteps usesMico .whole es)

def activeTimeWhenAcceptedCases : List StepCase :=
  [([acceptsMico, activeTimeAsked, acceptsActiveTime], [], [putsActiveTime])]

/-- When the UE asked for an active time and the network accepts MICO mode and the active time, the AMF includes an active time value in the T3324 IE. -/
abbrev activeTimeWhenAccepted : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase activeTimeWhenAcceptedCases
  demands x := x.done = true
  respected := { facts := [(acceptsMico, true), (activeTimeAsked, true), (acceptsActiveTime, true)], deed := putsActiveTime, done := true }
  broken := { facts := [(acceptsMico, true), (activeTimeAsked, true), (acceptsActiveTime, true)], deed := putsActiveTime, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activeTimeWhenAccepted.watch : Watch activeTimeWhenAccepted where read := fun es => onlyAbout (activeTimeWhenAcceptedCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def mayGiveAllPlmnAreaCases : List StepCase :=
  [([acceptsMico], [activeTimeGiven], [putsAllPlmnArea]),
   ([acceptsMico, strictlyPeriodicAsked], [], [putsStrictlyPeriodic])]

/-- Accepting MICO mode without active time, the AMF may include the all PLMN registration area allocated indication; to a UE that indicated support of the strictly periodic registration timer, it may indicate that it supports it. -/
abbrev mayGiveAllPlmnArea : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveAllPlmnAreaCases
  demands x := x.done = true
  respected := { facts := [(acceptsMico, true), (activeTimeGiven, false)], deed := putsAllPlmnArea, done := true }
  broken := { facts := [(acceptsMico, true), (activeTimeGiven, false)], deed := putsAllPlmnArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveAllPlmnArea.watch : Watch mayGiveAllPlmnArea where read := fun es => onlyAbout (mayGiveAllPlmnAreaCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def shouldNotMixActiveTimeCases : List StepCase :=
  [([acceptsMico, activeTimeGiven], [], [putsAllPlmnArea])]

/-- Giving an active time value, the AMF should not include the all PLMN registration area allocated indication. -/
abbrev shouldNotMixActiveTime : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldNotMixActiveTimeCases
  demands x := x.done = false
  respected := { facts := [(acceptsMico, true), (activeTimeGiven, true)], deed := putsAllPlmnArea, done := false }
  broken := { facts := [(acceptsMico, true), (activeTimeGiven, true)], deed := putsAllPlmnArea, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldNotMixActiveTime.watch : Watch shouldNotMixActiveTime where read := fun es => onlyAbout (shouldNotMixActiveTimeCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def weighsRequestedT3512Cases : List StepCase :=
  [([acceptsMico, t3512Asked], [], [weighsAskedT3512])]

/-- When the UE asked for an active time and a T3512 value and the network accepts MICO mode, the AMF takes the requested value into consideration when it assigns T3512. -/
abbrev weighsRequestedT3512 : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase weighsRequestedT3512Cases
  demands x := x.done = true
  respected := { facts := [(acceptsMico, true), (t3512Asked, true)], deed := weighsAskedT3512, done := true }
  broken := { facts := [(acceptsMico, true), (t3512Asked, true)], deed := weighsAskedT3512, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def weighsRequestedT3512.watch : Watch weighsRequestedT3512 where read := fun es => onlyAbout (weighsRequestedT3512Cases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def amfStartsActiveTimerCases : List StepCase :=
  [([acceptsMico, activeTimeGiven], [], [starts activeTimer, considersReachable]),
   ([acceptsMico], [strictlyPeriodicGiven], [starts implicitTimer])]

/-- When the UE enters 5GMM-IDLE mode, the AMF that gave an active time starts the active timer with this value, and considers the UE reachable for paging while it runs; without strictly periodic registration timer, an AMF that accepted MICO mode starts the implicit de-registration timer for 3GPP access. -/
abbrev amfStartsActiveTimer : Rule (Step entersIdle) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfStartsActiveTimerCases
  demands x := x.done = true
  respected := { facts := [(acceptsMico, true), (activeTimeGiven, true)], deed := starts activeTimer, done := true }
  broken := { facts := [(acceptsMico, true), (activeTimeGiven, true)], deed := starts activeTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStartsActiveTimer.watch : Watch amfStartsActiveTimer where read := fun es => onlyAbout (amfStartsActiveTimerCases.flatMap (·.2.2)) (networkSteps entersIdle .whole es)

def amfStopsActiveTimerCases : List StepCase :=
  [([runs activeTimer], [], [stops activeTimer])]

/-- If the UE enters 5GMM-CONNECTED mode over 3GPP access while the active timer runs, the AMF stops it. -/
abbrev amfStopsActiveTimer : Rule (Step (entersConnected .gpp)) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfStopsActiveTimerCases
  demands x := x.done = true
  respected := { facts := [((runs activeTimer), true)], deed := stops activeTimer, done := true }
  broken := { facts := [((runs activeTimer), true)], deed := stops activeTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStopsActiveTimer.watch : Watch amfStopsActiveTimer where read := fun es => onlyAbout (amfStopsActiveTimerCases.flatMap (·.2.2)) (networkSteps (entersConnected .gpp) .whole es)

def mayActivateMicoInIdleCases : List StepCase :=
  [([micoOk, normalOrNonAllowed, noT3324Given, micoGivenLastTime], [connected .gpp], [activatesMicoNoCell])]

/-- With MICO mode accepted, a UE in 5GMM-IDLE mode over 3GPP access, in 5GMM-REGISTERED.NORMAL-SERVICE or 5GMM-REGISTERED.NON-ALLOWED-SERVICE, given no T3324 value, may deactivate the AS layer and activate MICO mode by entering 5GMM-REGISTERED.NO-CELL-AVAILABLE. -/
abbrev mayActivateMicoInIdle : Rule (Step usesMico) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayActivateMicoInIdleCases
  demands x := x.done = true
  respected := { facts := [(micoOk, true), (normalOrNonAllowed, true), (noT3324Given, true), (micoGivenLastTime, true), ((connected .gpp), false)], deed := activatesMicoNoCell, done := true }
  broken := { facts := [(micoOk, true), (normalOrNonAllowed, true), (noT3324Given, true), (micoGivenLastTime, true), ((connected .gpp), false)], deed := activatesMicoNoCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayActivateMicoInIdle.watch : Watch mayActivateMicoInIdle where read := fun es => onlyAbout (mayActivateMicoInIdleCases.flatMap (·.2.2)) (ueSteps usesMico .whole es)

def startsT3324InIdleCases : List StepCase :=
  [([micoOk, t3324Given], [], [starts t3324])]

/-- Given an active time value in a successful registration, the UE starts T3324 with it after entering 5GMM-IDLE mode over 3GPP access. -/
abbrev startsT3324InIdle : Rule (Step entersIdle) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsT3324InIdleCases
  demands x := x.done = true
  respected := { facts := [(micoOk, true), (t3324Given, true)], deed := starts t3324, done := true }
  broken := { facts := [(micoOk, true), (t3324Given, true)], deed := starts t3324, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3324InIdle.watch : Watch startsT3324InIdle where read := fun es => onlyAbout (startsT3324InIdleCases.flatMap (·.2.2)) (ueSteps entersIdle .whole es)

def mayActivateMicoAtT3324Cases : List StepCase :=
  [([normalOrNonAllowed], [], [activatesMicoNoCell])]

/-- When T3324 expires, the UE in 5GMM-REGISTERED.NORMAL-SERVICE or 5GMM-REGISTERED.NON-ALLOWED-SERVICE may deactivate the AS layer and activate MICO mode by entering 5GMM-REGISTERED.NO-CELL-AVAILABLE. -/
abbrev mayActivateMicoAtT3324 : Rule (Step (expires t3324)) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayActivateMicoAtT3324Cases
  demands x := x.done = true
  respected := { facts := [(normalOrNonAllowed, true)], deed := activatesMicoNoCell, done := true }
  broken := { facts := [(normalOrNonAllowed, true)], deed := activatesMicoNoCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayActivateMicoAtT3324.watch : Watch mayActivateMicoAtT3324 where read := fun es => onlyAbout (mayActivateMicoAtT3324Cases.flatMap (·.2.2)) (ueSteps (expires t3324) .whole es)

def stopsT3324WhenConnectedCases : List StepCase :=
  [([runs t3324], [], [stops t3324])]

/-- If the UE enters 5GMM-CONNECTED mode over 3GPP access while T3324 runs, it stops T3324. -/
abbrev stopsT3324WhenConnected : Rule (Step (entersConnected .gpp)) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsT3324WhenConnectedCases
  demands x := x.done = true
  respected := { facts := [((runs t3324), true)], deed := stops t3324, done := true }
  broken := { facts := [((runs t3324), true)], deed := stops t3324, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3324WhenConnected.watch : Watch stopsT3324WhenConnected where read := fun es => onlyAbout (stopsT3324WhenConnectedCases.flatMap (·.2.2)) (ueSteps (entersConnected .gpp) .whole es)

def micoStopsTimersCases : List StepCase :=
  [([], [], [stopsOtherNasTimers, abortsTheirProcedures, resets registrationCounter, resets serviceCounter])]

/-- When MICO mode is activated, the UE stops every NAS timer except the ones listed and aborts the associated procedures, and resets the registration attempt counter and the service request attempt counter. -/
abbrev micoStopsTimers : Rule (Step micoActivated) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase micoStopsTimersCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsOtherNasTimers, done := true }
  broken := { facts := [], deed := stopsOtherNasTimers, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoStopsTimers.watch : Watch micoStopsTimers where read := fun es => onlyAbout (micoStopsTimersCases.flatMap (·.2.2)) (ueSteps micoActivated .whole es)

def micoKeepsListedTimersCases : List StepCase :=
  [([runs t3512], [], [stops t3512]),
   ([runs t3346], [], [stops t3346]),
   ([runs t3447], [], [stops t3447]),
   ([runs t3448], [], [stops t3448]),
   ([runs t3396], [], [stops t3396]),
   ([runs t3526], [], [stops t3526]),
   ([runs t3584], [], [stops t3584]),
   ([runs t3585], [], [stops t3585]),
   ([runs t3587], [], [stops t3587]),
   ([runs t3245], [], [stops t3245]),
   ([runs t3247], [], [stops t3247])]

/-- It does not stop the timers listed. -/
abbrev micoKeepsListedTimers : Rule (Step micoActivated) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase micoKeepsListedTimersCases
  demands x := x.done = false
  respected := { facts := [((runs t3512), true)], deed := stops t3512, done := false }
  broken := { facts := [((runs t3512), true)], deed := stops t3512, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoKeepsListedTimers.watch : Watch micoKeepsListedTimers where read := fun es => onlyAbout (micoKeepsListedTimersCases.flatMap (·.2.2)) (ueSteps micoActivated .whole es)

def mayLeaveMicoForMbsCases : List StepCase :=
  [([micoAsActive, joinedMbsMulticast], [], [deactivatesMico]),
   ([micoAsActive, broadcastSession], [], [deactivatesMico])]

/-- With MICO mode activated, at a start time or scheduled activation time of a multicast MBS session that it joined, or of a broadcast MBS session, the UE may deactivate MICO mode and activate the AS layer. -/
abbrev mayLeaveMicoForMbs : Rule (Step mbsActivationTime) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayLeaveMicoForMbsCases
  demands x := x.done = true
  respected := { facts := [(micoAsActive, true), (joinedMbsMulticast, true)], deed := deactivatesMico, done := true }
  broken := { facts := [(micoAsActive, true), (joinedMbsMulticast, true)], deed := deactivatesMico, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveMicoForMbs.watch : Watch mayLeaveMicoForMbs where read := fun es => onlyAbout (mayLeaveMicoForMbsCases.flatMap (·.2.2)) (ueSteps mbsActivationTime .whole es)

def mayActAfterMicoCases : List StepCase :=
  [([], [], [starts5gmmProcedure])]

/-- Upon deactivating MICO mode, the UE may initiate 5GMM procedures. -/
abbrev mayActAfterMico : Rule (Step micoDeactivated) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayActAfterMicoCases
  demands x := x.done = true
  respected := { facts := [], deed := starts5gmmProcedure, done := true }
  broken := { facts := [], deed := starts5gmmProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayActAfterMico.watch : Watch mayActAfterMico where read := fun es => onlyAbout (mayActAfterMicoCases.flatMap (·.2.2)) (ueSteps micoDeactivated .whole es)

def emergencyDisablesMicoCases : List StepCase :=
  [([], [], [disablesMico, forgetsStrictlyPeriodic])]

/-- When an emergency PDU session is established after MICO mode was enabled, the UE and the AMF disable MICO mode locally; the UE stops T3512 if it runs, the AMF stops the strictly periodic monitoring timer if it runs, and both behave as if no strictly periodic registration timer supported indication was given in the last registration attempt. -/
abbrev emergencyDisablesMico : Rule (Step emergencyEstablishedAfterMico) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase emergencyDisablesMicoCases
  demands x := x.done = true
  respected := { facts := [], deed := disablesMico, done := true }
  broken := { facts := [], deed := disablesMico, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyDisablesMico.watch : Watch emergencyDisablesMico where read := fun es => onlyAbout (emergencyDisablesMicoCases.flatMap (·.2.2)) (ueSteps emergencyEstablishedAfterMico .whole es ++ networkSteps emergencyEstablishedAfterMico .whole es)

def emergencyStopsT3512Cases : List StepCase :=
  [([runs t3512], [], [stops t3512])]

/-- The UE then stops T3512 if it runs. -/
abbrev emergencyStopsT3512 : Rule (Step emergencyEstablishedAfterMico) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyStopsT3512Cases
  demands x := x.done = true
  respected := { facts := [((runs t3512), true)], deed := stops t3512, done := true }
  broken := { facts := [((runs t3512), true)], deed := stops t3512, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyStopsT3512.watch : Watch emergencyStopsT3512 where read := fun es => onlyAbout (emergencyStopsT3512Cases.flatMap (·.2.2)) (ueSteps emergencyEstablishedAfterMico .whole es)

def emergencyStopsStrictTimerCases : List StepCase :=
  [([runs strictTimer], [], [stops strictTimer])]

/-- The AMF then stops the strictly periodic monitoring timer if it runs. -/
abbrev emergencyStopsStrictTimer : Rule (Step emergencyEstablishedAfterMico) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase emergencyStopsStrictTimerCases
  demands x := x.done = true
  respected := { facts := [((runs strictTimer), true)], deed := stops strictTimer, done := true }
  broken := { facts := [((runs strictTimer), true)], deed := stops strictTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyStopsStrictTimer.watch : Watch emergencyStopsStrictTimer where read := fun es => onlyAbout (emergencyStopsStrictTimerCases.flatMap (·.2.2)) (networkSteps emergencyEstablishedAfterMico .whole es)

def micoStaysOffUntilAcceptedCases : List StepCase :=
  [([micoDisabledForEmergency, micoNotYetAccepted], [], [enablesMico])]

/-- Neither enables MICO mode again until the AMF accepts it in the next registration procedure. -/
abbrev micoStaysOffUntilAccepted : Rule (Step usesMico) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase micoStaysOffUntilAcceptedCases
  demands x := x.done = false
  respected := { facts := [(micoDisabledForEmergency, true), (micoNotYetAccepted, true)], deed := enablesMico, done := false }
  broken := { facts := [(micoDisabledForEmergency, true), (micoNotYetAccepted, true)], deed := enablesMico, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoStaysOffUntilAccepted.watch : Watch micoStaysOffUntilAccepted where read := fun es => onlyAbout (micoStaysOffUntilAcceptedCases.flatMap (·.2.2)) (ueSteps usesMico .whole es ++ networkSteps usesMico .whole es)

def shouldWaitAfterEmergencyCases : List StepCase :=
  [([afterEmergencyServices], [], [asksMicoMode])]

/-- To allow an emergency call back, the UE should wait an implementation-specific time after the completion of emergency services before requesting MICO mode. -/
abbrev shouldWaitAfterEmergency : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldWaitAfterEmergencyCases
  demands x := x.done = false
  respected := { facts := [(afterEmergencyServices, true)], deed := asksMicoMode, done := false }
  broken := { facts := [(afterEmergencyServices, true)], deed := asksMicoMode, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldWaitAfterEmergency.watch : Watch shouldWaitAfterEmergency where read := fun es => onlyAbout (shouldWaitAfterEmergencyCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def strictTimerAfterRegistrationCases : List StepCase :=
  [([acceptsMico, strictlyPeriodicGiven], [], [starts strictTimer])]

/-- Having indicated the strictly periodic registration timer, the AMF starts the strictly periodic monitoring timer with the T3512 value after the registration procedure is completed. -/
abbrev strictTimerAfterRegistration : Rule (Step completesRegistration) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase strictTimerAfterRegistrationCases
  demands x := x.done = true
  respected := { facts := [(acceptsMico, true), (strictlyPeriodicGiven, true)], deed := starts strictTimer, done := true }
  broken := { facts := [(acceptsMico, true), (strictlyPeriodicGiven, true)], deed := starts strictTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def strictTimerAfterRegistration.watch : Watch strictTimerAfterRegistration where read := fun es => onlyAbout (strictTimerAfterRegistrationCases.flatMap (·.2.2)) (networkSteps completesRegistration .whole es)

def strictTimerKeptCases : List StepCase :=
  [([acceptsMico, strictlyPeriodicGiven], [], [stops strictTimer, resets strictTimer])]

/-- The AMF neither stops nor resets the strictly periodic monitoring timer when the NAS signalling connection is established or released. -/
abbrev strictTimerKept : Rule (Step connectionChanges) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase strictTimerKeptCases
  demands x := x.done = false
  respected := { facts := [(acceptsMico, true), (strictlyPeriodicGiven, true)], deed := stops strictTimer, done := false }
  broken := { facts := [(acceptsMico, true), (strictlyPeriodicGiven, true)], deed := stops strictTimer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def strictTimerKept.watch : Watch strictTimerKept where read := fun es => onlyAbout (strictTimerKeptCases.flatMap (·.2.2)) (networkSteps connectionChanges .whole es)

def strictTimerExpiryCases : List StepCase :=
  [([connectionOn], [], [starts strictTimer]),
   ([], [connectionOn], [starts implicitTimer])]

/-- When the strictly periodic monitoring timer expires, the AMF restarts it with the T3512 value if a NAS signalling connection is established, and otherwise starts the implicit de-registration timer. -/
abbrev strictTimerExpiry : Rule (Step (expires strictTimer)) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase strictTimerExpiryCases
  demands x := x.done = true
  respected := { facts := [(connectionOn, true)], deed := starts strictTimer, done := true }
  broken := { facts := [(connectionOn, true)], deed := starts strictTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def strictTimerExpiry.watch : Watch strictTimerExpiry where read := fun es => onlyAbout (strictTimerExpiryCases.flatMap (·.2.2)) (networkSteps (expires strictTimer) .whole es)

def s1DisablesMicoCases : List StepCase :=
  [([singleRegistration], [], [disablesMico])]

/-- Upon completion of an attach or tracking area updating after inter-system change from N1 mode to S1 mode, a UE in single-registration mode disables MICO mode locally. -/
abbrev s1DisablesMico : Rule (Step completesS1Procedure) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase s1DisablesMicoCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true)], deed := disablesMico, done := true }
  broken := { facts := [(singleRegistration, true)], deed := disablesMico, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def s1DisablesMico.watch : Watch s1DisablesMico where read := fun es => onlyAbout (s1DisablesMicoCases.flatMap (·.2.2)) (ueSteps completesS1Procedure .whole es)

def mayRenegotiateMicoCases : List StepCase :=
  [([singleRegistration, fromS1, mobilityUpdate], [], [asksMicoAgain])]

/-- After inter-system change from S1 mode to N1 mode, such a UE may re-negotiate MICO mode in the registration for mobility and periodic registration update. -/
abbrev mayRenegotiateMico : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRenegotiateMicoCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (fromS1, true), (mobilityUpdate, true)], deed := asksMicoAgain, done := true }
  broken := { facts := [(singleRegistration, true), (fromS1, true), (mobilityUpdate, true)], deed := asksMicoAgain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRenegotiateMico.watch : Watch mayRenegotiateMico where read := fun es => onlyAbout (mayRenegotiateMicoCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def mayLeaveMicoCases : List StepCase :=
  [([], [], [deactivatesMico])]

/-- The UE may deactivate MICO mode and activate the AS layer at any time. -/
abbrev mayLeaveMico : Rule (Step micoMoment) where
  sources := [⟨"24.501", "5.3.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayLeaveMicoCases
  demands x := x.done = true
  respected := { facts := [], deed := deactivatesMico, done := true }
  broken := { facts := [], deed := deactivatesMico, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveMico.watch : Watch mayLeaveMico where read := fun es => onlyAbout (mayLeaveMicoCases.flatMap (·.2.2)) (ueSteps micoMoment .whole es)

end FiveG.Nas
