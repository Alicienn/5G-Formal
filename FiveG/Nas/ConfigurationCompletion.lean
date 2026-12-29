import FiveG.Nas.Reading

/-! What the network does with the answer to a CONFIGURATION UPDATE COMMAND (24.501 5.4.4.4), and without it (5.4.4.6). The expiries of T3555 are in `NetworkCompletion`, with those of the other timers that guard a message. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- Upon receipt of the CONFIGURATION UPDATE COMPLETE, the AMF stops T3555. -/
abbrev stopsT3555 : Rule (Step (gets configurationCompleteName)) where
  sources := [⟨"24.501", "5.4.4.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is updateUnderWay ∧ x.concerns [stops t3555]
  demands x := x.done = true
  respected := { facts := [(updateUnderWay, true)], deed := stops t3555, done := true }
  broken := { facts := [(updateUnderWay, true)], deed := stops t3555, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3555.watch : Watch stopsT3555 where read := fun es => onlyAbout [stops t3555] (networkSteps (gets configurationCompleteName) .whole es)

/-- How the AMF learns that the UE has the new configuration, what the CONFIGURATION UPDATE COMMAND had, and what follows. First by the CONFIGURATION UPDATE COMPLETE: where the text says "if any", the old one has to be known. Then, after a failure, by the use of the new 5G-GUTI, for this 5G-GUTI and the TAI list given with it. Last, by the response to a paging with the new 5G-S-TMSI. -/
def takenConfiguration : List StepCase :=
  [([byCompletion, carries 0x77], [], [considersNewValid guti5g, considersOldInvalid guti5g]),
   ([byCompletion, carries 0x54], [], [considersNewValid taiList, considersOldInvalid taiList]),
   ([byCompletion, carries 0x1b], [], [considersNewValid truncatedTmsi, considersOldInvalid truncatedTmsi]),
   ([byCompletion, carries 0x27], [], [considersNewValid serviceAreaList, considersOldInvalid serviceAreaList]),
   ([byCompletion, carries 0x15], [], [considersNewValid allowedNssai, considersOldInvalid allowedNssai]),
   ([byCompletion, carries 0x31], [], [considersNewValid configuredNssai, considersOldInvalid configuredNssai]),
   ([byCompletion, carries 0x75], [], [considersNewValid cagInformation, considersOldInvalid cagInformation]),
   ([byCompletion, carries 0x71], [], [considersNewValid cagInformation, considersOldInvalid cagInformation]),
   ([byCompletion, carries 0x67], [], [considersNewValid radioCapabilityId, considersOldInvalid radioCapabilityId]),
   ([byCompletion, carries 0x79], [], [considersOldInvalid ladnInformation]),
   ([byCompletion, commandSays (withContents ladnInformation)], [], [considersNewValid ladnInformation]),
   ([byCompletion, carries 0x78], [], [considersNewValid extendedLadn, considersOldInvalid extendedLadn]),
   ([byCompletion, carries 0x6c], [], [considersNewValid t3447Value]),
   ([byCompletion, carries 0x1f], [], [considersNewValid peipsInformation]),
   ([byCompletion, carries 0x1f, hadOther peipsInformation], [], [considersOldInvalid peipsInformation]),
   ([byCompletion, carries 0x63], [], [considersNewValid utilizationInformation]),
   ([byCompletion, carries 0x63, hadOther utilizationInformation], [], [considersOldInvalid utilizationInformation]),
   ([byCompletion, carries 0x64], [], [considersNewValid lpWuspsInformation]),
   ([byCompletion, carries 0x64, hadOther lpWuspsInformation], [], [considersOldInvalid lpWuspsInformation]),
   ([byCompletion, carries 0x80], [], [considersNewValid lpWusStatus]),
   ([byCompletion, carries 0x80, hadOther lpWusStatus], [], [considersOldInvalid lpWusStatus]),
   ([byCompletion, commandSays wusDisabledStatus], [], [stores wusDisabledStatus]),
   ([byCompletion, commandSays wusEnabledStatus, hadOther lpWusStatus], [], [deletes wusDisabledStatus]),
   ([carries 0x77], [byCompletion], [considersNewValid guti5g]),
   ([carries 0x54], [byCompletion], [considersNewValid taiList]),
   ([pagingUnderWay], [byCompletion], [considersOldInvalid guti5g]),
   ([pagingUnderWay, carries 0x1f], [byCompletion], [considersNewValid peipsInformation]),
   ([pagingUnderWay, carries 0x1f, hadOther peipsInformation], [byCompletion], [considersOldInvalid peipsInformation]),
   ([pagingUnderWay, carries 0x64], [byCompletion], [considersNewValid lpWuspsInformation]),
   ([pagingUnderWay, carries 0x64, hadOther lpWuspsInformation], [byCompletion], [considersOldInvalid lpWuspsInformation]),
   ([pagingUnderWay, carries 0x80], [byCompletion], [considersNewValid lpWusStatus]),
   ([pagingUnderWay, carries 0x80, hadOther lpWusStatus], [byCompletion], [considersOldInvalid lpWusStatus]),
   ([pagingUnderWay, commandSays wusDisabledStatus], [byCompletion], [stores wusDisabledStatus]),
   ([pagingUnderWay, commandSays wusEnabledStatus, hadOther lpWusStatus], [byCompletion], [deletes wusDisabledStatus])]

/-- Upon receipt of the CONFIGURATION UPDATE COMPLETE, the AMF considers what the CONFIGURATION UPDATE COMMAND gave as valid and what was there before as invalid: 5G-GUTI, TAI list, truncated 5G-S-TMSI configuration, service area list, allowed and configured NSSAI, LADN and extended LADN information, "CAG information list", UE radio capability ID, PEIPS and LP-WUSPS assistance information, access technology utilization control information, LP-WUS status; and the T3447 value as valid. It stores "LP-WUS disabled" in the 5GMM context of the UE, or removes it with "LP-WUS enabled". If the update failed, it considers the new 5G-GUTI as valid once the UE uses it, and the new TAI list given with it; and, upon a response to paging, the old 5G-GUTI as invalid, the PEIPS and LP-WUSPS assistance information and the LP-WUS status as after a completion. -/
abbrev takesNewConfiguration : Rule (Step configurationTaken) where
  sources := [⟨"24.501", "5.4.4.4"⟩, ⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase takenConfiguration
  demands x := x.done = true
  respected := { facts := [(byCompletion, true), (carries 0x77, true)], deed := considersNewValid guti5g, done := true }
  broken := { facts := [(byCompletion, true), (carries 0x77, true)], deed := considersNewValid guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesNewConfiguration.watch : Watch takesNewConfiguration where read := fun es => onlyAbout (takenConfiguration.flatMap (·.2.2)) (networkSteps configurationTaken .whole es)

/-- The T3447 value given, and what the AMF does with it. -/
def takenT3447 : List StepCase :=
  [([byCompletion, commandSays t3447Usable], [], [usesNext t3447]),
   ([byCompletion, commandSays t3447Off, runs t3447], [], [stops t3447])]

/-- If the T3447 value given is neither zero nor deactivated, the AMF uses it the next time that T3447 is started; otherwise it stops T3447 if running. -/
abbrev networkUsesT3447 : Rule (Step configurationTaken) where
  sources := [⟨"24.501", "5.4.4.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase takenT3447
  demands x := x.done = true
  respected := { facts := [(byCompletion, true), (commandSays t3447Usable, true)], deed := usesNext t3447, done := true }
  broken := { facts := [(byCompletion, true), (commandSays t3447Usable, true)], deed := usesNext t3447, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkUsesT3447.watch : Watch networkUsesT3447 where read := fun es => onlyAbout (takenT3447.flatMap (·.2.2)) (networkSteps configurationTaken .whole es)

/-- If there are active PDU sessions associated with S-NSSAIs that are not in the new allowed NSSAI, the AMF notifies their SMFs to initiate the network-requested PDU session release procedure. -/
abbrev endsSessionsOfSlices : Rule (Step configurationTaken .session) where
  sources := [⟨"24.501", "5.4.4.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is byCompletion ∧ x.is (carries 0x15) ∧ x.is sliceNoLongerAllowed ∧ x.concerns [notifiesForRelease]
  demands x := x.done = true
  respected := { facts := [(byCompletion, true), (carries 0x15, true), (sliceNoLongerAllowed, true)], deed := notifiesForRelease, done := true }
  broken := { facts := [(byCompletion, true), (carries 0x15, true), (sliceNoLongerAllowed, true)], deed := notifiesForRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsSessionsOfSlices.watch : Watch endsSessionsOfSlices where read := fun es => onlyAbout [notifiesForRelease] (networkSteps configurationTaken .session es)

/-- Why the connection is to be released at the completion, for a UE without an emergency PDU session. -/
def completionReleases : List StepCase :=
  [([byCompletion, commandSays registrationRequested, carries 0x15], [hasEmergency], [performs connectionRelease]),
   ([byCompletion, commandSays registrationRequested, carries 0x31], [hasEmergency], [performs connectionRelease]),
   ([byCompletion, commandSays registrationRequested, commandSays sliceSubscriptionChanged], [hasEmergency], [performs connectionRelease]),
   ([byCompletion, commandSays registrationRequested, commandSays noOtherElement], [hasEmergency], [performs connectionRelease]),
   ([byCompletion, cagIdsRemoved], [hasEmergency], [performs connectionRelease]),
   ([byCompletion, cagOnlyNow], [hasEmergency], [performs connectionRelease])]

/-- After the completion, the AMF initiates the release of the N1 NAS signalling connection of a UE without an emergency PDU session if the message indicated "registration requested" and had an allowed NSSAI, a configured NSSAI, "Network slicing subscription changed" or no other parameter; or if the update removed authorized CAG-IDs for the serving or an equivalent PLMN, or newly set the "indication that the UE is only allowed to access 5GS via CAG cells" for one of them. -/
abbrev releasesAfterUpdate : Rule (Step configurationTaken) where
  sources := [⟨"24.501", "5.4.4.4"⟩, ⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase completionReleases
  demands x := x.done = true
  respected := { facts := [(byCompletion, true), (commandSays registrationRequested, true), (carries 0x15, true), (hasEmergency, false)], deed := performs connectionRelease, done := true }
  broken := { facts := [(byCompletion, true), (commandSays registrationRequested, true), (carries 0x15, true), (hasEmergency, false)], deed := performs connectionRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterUpdate.watch : Watch releasesAfterUpdate where read := fun es => onlyAbout (completionReleases.flatMap (·.2.2)) (networkSteps configurationTaken .whole es)

/-- The same for a UE with an emergency PDU session. -/
def completionSpares : List StepCase :=
  [([byCompletion, hasEmergency, commandSays registrationRequested, carries 0x15], [], [performs connectionRelease]),
   ([byCompletion, hasEmergency, commandSays registrationRequested, carries 0x31], [], [performs connectionRelease]),
   ([byCompletion, hasEmergency, commandSays registrationRequested, commandSays sliceSubscriptionChanged], [], [performs connectionRelease]),
   ([byCompletion, hasEmergency, commandSays registrationRequested, commandSays noOtherElement], [], [performs connectionRelease]),
   ([byCompletion, hasEmergency, cagIdsRemoved], [], [performs connectionRelease]),
   ([byCompletion, hasEmergency, cagOnlyNow], [], [performs connectionRelease])]

/-- It does not do so for these reasons if an emergency PDU session has been established for the UE. -/
abbrev keepsEmergencyConnection : Rule (Step configurationTaken) where
  sources := [⟨"24.501", "5.4.4.4"⟩, ⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase completionSpares
  demands x := x.done = false
  respected := { facts := [(byCompletion, true), (hasEmergency, true), (commandSays registrationRequested, true), (carries 0x15, true)], deed := performs connectionRelease, done := false }
  broken := { facts := [(byCompletion, true), (hasEmergency, true), (commandSays registrationRequested, true), (carries 0x15, true)], deed := performs connectionRelease, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsEmergencyConnection.watch : Watch keepsEmergencyConnection where read := fun es => onlyAbout (completionSpares.flatMap (·.2.2)) (networkSteps configurationTaken .whole es)

/-! ## The update fails -/

/-- What the message had besides the new 5G-GUTI, and what is then valid in both its versions. -/
def failureLeavesBoth : List StepCase :=
  [([carries 0x77], [], [considersOldValid guti5g, considersNewValid guti5g]),
   ([carries 0x77, carries 0x54], [], [considersOldValid taiList, considersNewValid taiList]),
   ([carries 0x77, carries 0x1f, hadOther peipsInformation], [], [considersOldValid peipsInformation, considersNewValid peipsInformation]),
   ([carries 0x77, commandSays (withContents lpWuspsInformation), hadOther lpWuspsInformation], [], [considersOldValid lpWuspsInformation, considersNewValid lpWuspsInformation]),
   ([carries 0x77, carries 0x80, hadOther lpWusStatus], [], [considersOldValid lpWusStatus, considersNewValid lpWusStatus])]

/-- On a lower layer failure before the CONFIGURATION UPDATE COMPLETE, or on the fifth expiry of T3555, if the message had a new 5G-GUTI, the AMF considers the old and the new 5G-GUTI as valid, and also the old and the new TAI list if it gave one, and the old and the new PEIPS assistance information, LP-WUSPS assistance information and LP-WUS status if it gave a new one and the UE had a different one. -/
abbrev keepsBothValid : Rule (Step configurationFails) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase failureLeavesBoth
  demands x := x.done = true
  respected := { facts := [(carries 0x77, true)], deed := considersOldValid guti5g, done := true }
  broken := { facts := [(carries 0x77, true)], deed := considersOldValid guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsBothValid.watch : Watch keepsBothValid where read := fun es => onlyAbout (failureLeavesBoth.flatMap (·.2.2)) (networkSteps configurationFails .whole es)

/-- On a lower layer failure, if the message had no 5G-GUTI, allowed NSSAI, rejected NSSAI, extended rejected NSSAI, PEIPS or LP-WUSPS assistance information nor LP-WUS status, the network aborts the procedure. -/
abbrev abortsAfterFailure : Rule (Step configurationFails) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot byFifthExpiry ∧ x.isNot (carries 0x77) ∧ x.isNot (carries 0x15) ∧ x.isNot (carries 0x11) ∧ x.isNot (carries 0x68) ∧ x.isNot (carries 0x1f) ∧ x.isNot (carries 0x64) ∧ x.isNot (carries 0x80) ∧ x.concerns [aborts configurationUpdate]
  demands x := x.done = true
  respected := { facts := [(byFifthExpiry, false), (carries 0x77, false), (carries 0x15, false), (carries 0x11, false), (carries 0x68, false), (carries 0x1f, false), (carries 0x64, false), (carries 0x80, false)], deed := aborts configurationUpdate, done := true }
  broken := { facts := [(byFifthExpiry, false), (carries 0x77, false), (carries 0x15, false), (carries 0x11, false), (carries 0x68, false), (carries 0x1f, false), (carries 0x64, false), (carries 0x80, false)], deed := aborts configurationUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsAfterFailure.watch : Watch abortsAfterFailure where read := fun es => onlyAbout [aborts configurationUpdate] (networkSteps configurationFails .whole es)

/-- If it had one of them, but no 5G-GUTI, the network either aborts the procedure or retransmits the message on expiry of T3555: at the first four expiries after the failure, one of the two is done. The fifth is in `networkAbortsAtFifth`. -/
abbrev abortsOrSendsAgain : Rule (Step guardExpires) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (guards t3555) ∧ x.is failedBefore ∧ x.isNot fifthExpiry ∧ x.concerns [abortsOrRepeats]
  demands x := x.done = true
  respected := { facts := [(guards t3555, true), (failedBefore, true), (fifthExpiry, false)], deed := abortsOrRepeats, done := true }
  broken := { facts := [(guards t3555, true), (failedBefore, true), (fifthExpiry, false)], deed := abortsOrRepeats, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsOrSendsAgain.watch : Watch abortsOrSendsAgain where read := fun es => onlyAbout [abortsOrRepeats] (networkSteps guardExpires .whole es)

/-- After such a failure with a new 5G-GUTI, the AMF may first use for paging the old 5G-S-TMSI, with the old paging subgroup IDs and LP-WUS status if any, within the area of the old TAI list. -/
abbrev mayPageAsBefore : Rule (Step reachesUnsure) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.isNot noAnswer ∧ x.concerns [pagesWith oldIdentity, pagesWith oldArea]
  demands x := x.done = true
  respected := { facts := [(noAnswer, false)], deed := pagesWith oldIdentity, done := true }
  broken := { facts := [(noAnswer, false)], deed := pagesWith oldIdentity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPageAsBefore.watch : Watch mayPageAsBefore where read := fun es => onlyAbout [pagesWith oldIdentity, pagesWith oldArea] (networkSteps reachesUnsure .whole es)

/-- If a new TAI list was given, it should also be used for this paging. -/
abbrev shouldPageInNewArea : Rule (Step (pagesWith oldIdentity)) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.is newAreaGiven ∧ x.concerns [pagesWith newArea]
  demands x := x.done = true
  respected := { facts := [(newAreaGiven, true)], deed := pagesWith newArea, done := true }
  broken := { facts := [(newAreaGiven, true)], deed := pagesWith newArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldPageInNewArea.watch : Watch shouldPageInNewArea where read := fun es => onlyAbout [pagesWith newArea] (networkSteps (pagesWith oldIdentity) .whole es)

/-- If there is no response to the paging, the network may use the new 5G-S-TMSI, with the new paging subgroup IDs and LP-WUS status if any. -/
abbrev mayPageAsNow : Rule (Step reachesUnsure) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is noAnswer ∧ x.concerns [pagesWith newIdentity]
  demands x := x.done = true
  respected := { facts := [(noAnswer, true)], deed := pagesWith newIdentity, done := true }
  broken := { facts := [(noAnswer, true)], deed := pagesWith newIdentity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPageAsNow.watch : Watch mayPageAsNow where read := fun es => onlyAbout [pagesWith newIdentity] (networkSteps reachesUnsure .whole es)

/-- When it uses the new 5G-S-TMSI and a new TAI list was given with it, the new TAI list is used, instead of the old one. -/
abbrev pagesInNewArea : Rule (Step (pagesWith newIdentity)) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is newAreaGiven ∧ x.concerns [pagesWith newArea, pagesWith oldArea]
  demands x := x.done = true ↔ x.deed = pagesWith newArea
  respected := { facts := [(newAreaGiven, true)], deed := pagesWith newArea, done := true }
  broken := { facts := [(newAreaGiven, true)], deed := pagesWith newArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagesInNewArea.watch : Watch pagesInNewArea where read := fun es => onlyAbout [pagesWith newArea, pagesWith oldArea] (networkSteps (pagesWith newIdentity) .whole es)

/-- If the UE responds with the old 5G-GUTI, the AMF may send the CONFIGURATION UPDATE COMMAND again, or use the identification procedure followed by a new generic UE configuration update procedure. -/
abbrev mayUpdateAgain : Rule (Step answersWithOld) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.concerns [comesToSend configurationCommandName, performs identificationProcedure]
  demands x := x.done = true
  respected := { facts := [], deed := comesToSend configurationCommandName, done := true }
  broken := { facts := [], deed := comesToSend configurationCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUpdateAgain.watch : Watch mayUpdateAgain where read := fun es => onlyAbout [comesToSend configurationCommandName, performs identificationProcedure] (networkSteps answersWithOld .whole es)

/-- If this response to paging comes from a tracking area within the old and the new TAI list, the network sends the CONFIGURATION UPDATE COMMAND again. -/
abbrev updatesAgain : Rule (Step answersWithOld) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is pagingUnderWay ∧ x.is inBothTaiLists ∧ x.concerns [comesToSend configurationCommandName]
  demands x := x.done = true
  respected := { facts := [(pagingUnderWay, true), (inBothTaiLists, true)], deed := comesToSend configurationCommandName, done := true }
  broken := { facts := [(pagingUnderWay, true), (inBothTaiLists, true)], deed := comesToSend configurationCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAgain.watch : Watch updatesAgain where read := fun es => onlyAbout [comesToSend configurationCommandName] (networkSteps answersWithOld .whole es)

/-! ## A request of the UE comes before the completion -/

/-- The request: DEREGISTRATION REQUEST, REGISTRATION REQUEST, SERVICE REQUEST with the request type "NAS signalling connection release"; the procedure that goes on. -/
def requestOvertakes : List StepCase :=
  [([cameBy 0x45], [], [aborts configurationUpdate, continues ueDeregistration]),
   ([cameBy 0x41], [], [aborts configurationUpdate, continues registrationProcedure]),
   ([cameBy 0x4c, requestTypeIs 1], [], [aborts configurationUpdate, continues serviceProcedure])]

/-- If the network receives a DEREGISTRATION REQUEST, a REGISTRATION REQUEST, or a SERVICE REQUEST with the UE request type "NAS signalling connection release", before the generic UE configuration update procedure is completed, it aborts this procedure and progresses the one of the request. -/
abbrev updateIsOvertaken : Rule (Step getsWhileUpdating) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase requestOvertakes
  demands x := x.done = true
  respected := { facts := [(cameBy 0x45, true)], deed := aborts configurationUpdate, done := true }
  broken := { facts := [(cameBy 0x45, true)], deed := aborts configurationUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateIsOvertaken.watch : Watch updateIsOvertaken where read := fun es => onlyAbout (requestOvertakes.flatMap (·.2.2)) (networkSteps getsWhileUpdating .whole es)

/-- With another SERVICE REQUEST, both procedures are progressed. -/
abbrev updateGoesOnBeside : Rule (Step getsWhileUpdating) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (cameBy 0x4c) ∧ x.isNot (requestTypeIs 1) ∧ x.concerns [continues configurationUpdate, continues serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(cameBy 0x4c, true), (requestTypeIs 1, false)], deed := continues configurationUpdate, done := true }
  broken := { facts := [(cameBy 0x4c, true), (requestTypeIs 1, false)], deed := continues configurationUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateGoesOnBeside.watch : Watch updateGoesOnBeside where read := fun es => onlyAbout [continues configurationUpdate, continues serviceProcedure] (networkSteps getsWhileUpdating .whole es)

/-- The generic UE configuration update procedure is then not aborted. -/
abbrev updateIsNotAborted : Rule (Step getsWhileUpdating) where
  sources := [⟨"24.501", "5.4.4.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (cameBy 0x4c) ∧ x.isNot (requestTypeIs 1) ∧ x.isNot (cameBy 0x45) ∧ x.isNot (cameBy 0x41) ∧ x.concerns [aborts configurationUpdate]
  demands x := x.done = false
  respected := { facts := [(cameBy 0x4c, true), (requestTypeIs 1, false), (cameBy 0x45, false), (cameBy 0x41, false)], deed := aborts configurationUpdate, done := false }
  broken := { facts := [(cameBy 0x4c, true), (requestTypeIs 1, false), (cameBy 0x45, false), (cameBy 0x41, false)], deed := aborts configurationUpdate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateIsNotAborted.watch : Watch updateIsNotAborted where read := fun es => onlyAbout [aborts configurationUpdate] (networkSteps getsWhileUpdating .whole es)

end FiveG.Nas
