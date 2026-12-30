import FiveG.Nas.Registration.Vocabulary

/-! The abnormal cases of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.8) -/
namespace FiveG.Nas

def endsUpdateOnFailureCases : List StepCase :=
  [([forUpdate], [], [abortsUpdateProcedure, amfEntersIdle])]

/-- On a lower layer failure before REGISTRATION COMPLETE while T3550 runs, the AMF aborts the update and enters 5GMM-IDLE mode. -/
abbrev endsUpdateOnFailure : Rule (Step layerFailsAtAmf) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase endsUpdateOnFailureCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := true }
  broken := { facts := [(forUpdate, true)], deed := abortsUpdateProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsUpdateOnFailure.watch : Watch endsUpdateOnFailure where read := fun es => onlyAbout (endsUpdateOnFailureCases.flatMap (·.2.2)) (networkSteps layerFailsAtAmf .whole es)

def abortsUpdateAtFifthCases : List StepCase :=
  [([forUpdate, expiredFifth], [], [abortsUpdateProcedure])]

/-- At the fifth expiry of T3550, the AMF aborts the update. -/
abbrev abortsUpdateAtFifth : Rule (Step t3550Expires) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase abortsUpdateAtFifthCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (expiredFifth, true)], deed := abortsUpdateProcedure, done := true }
  broken := { facts := [(forUpdate, true), (expiredFifth, true)], deed := abortsUpdateProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsUpdateAtFifth.watch : Watch abortsUpdateAtFifth where read := fun es => onlyAbout (abortsUpdateAtFifthCases.flatMap (·.2.2)) (networkSteps t3550Expires .whole es)

def holdsOldAndNewCases : List StepCase :=
  [([forUpdate, gaveNewGuti], [oldGutiFromOther, oldGutiNowInvalid], [holdsBothGutis]),
   ([forUpdate, acceptHas "a TAI list"], [oldTaiListInvalid], [holdsBothTaiLists]),
   ([forUpdate, acceptHas "negotiated PEIPS assistance information", peipsAssigned, hadOtherPeips], [oldPeipsInvalid], [holdsBothPeips]),
   ([forUpdate, acceptHas "negotiated WUS assistance information", probabilityAssigned, hadOtherProbability], [oldProbabilityInvalid], [holdsBothProbabilities]),
   ([forUpdate, acceptHas "negotiated LP-WUSPS assistance information", lpWuspsAssigned, hadOtherLpWusps], [oldLpWuspsInvalid], [holdsBothLpWusps]),
   ([forUpdate, acceptHas "an LP-WUS status", lpWusStatusAssigned, hadLpWusStatus], [oldLpWusInvalid], [holdsBothLpWusStatus])]

/-- After an update left without REGISTRATION COMPLETE, the AMF holds valid both the old and the new 5G-GUTI (unless another AMF allocated the old one), TAI list, PEIPS assistance information, UE paging probability information value, LP-WUSPS assistance information and LP-WUS status that the accept changed, until it can consider the old one invalid. -/
abbrev holdsOldAndNew : Rule (Step updateLeftOpen) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase holdsOldAndNewCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (gaveNewGuti, true), (oldGutiFromOther, false), (oldGutiNowInvalid, false)], deed := holdsBothGutis, done := true }
  broken := { facts := [(forUpdate, true), (gaveNewGuti, true), (oldGutiFromOther, false), (oldGutiNowInvalid, false)], deed := holdsBothGutis, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdsOldAndNew.watch : Watch holdsOldAndNew where read := fun es => onlyAbout (holdsOldAndNewCases.flatMap (·.2.2)) (networkSteps updateLeftOpen .whole es)

def dropsOldPagingValuesCases : List StepCase :=
  [([forUpdate, acceptHas "negotiated PEIPS assistance information", peipsIeEmpty], [], [deletes oldPeips]),
   ([forUpdate, acceptHas "negotiated WUS assistance information", wusIeEmpty], [], [deletes oldProbability]),
   ([forUpdate, acceptHas "negotiated LP-WUSPS assistance information", lpWuspsIeEmpty], [], [deletes oldLpWusps]),
   ([forUpdate], [acceptHas "negotiated PEIPS assistance information"], [deletes oldLpWusps]),
   ([forUpdate], [acceptHas "negotiated WUS assistance information"], [deletes oldProbability]),
   ([forUpdate], [acceptHas "negotiated LP-WUSPS assistance information"], [deletes oldLpWusps]),
   ([forUpdate], [acceptHas "an LP-WUS status"], [deletes wusDisabledStatus])]

/-- It deletes the old PEIPS assistance information, UE paging probability information value or LP-WUSPS assistance information when the accept carried the IE empty; when the accept lacked the IE, it deletes the old LP-WUSPS assistance information for the Negotiated PEIPS or LP-WUSPS assistance information IE, the old paging probability for the Negotiated WUS assistance information IE, and a stored LP-WUS disabled for the LP-WUS status IE. -/
abbrev dropsOldPagingValues : Rule (Step updateLeftOpen) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase dropsOldPagingValuesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (acceptHas "negotiated PEIPS assistance information", true), (peipsIeEmpty, true)], deed := deletes oldPeips, done := true }
  broken := { facts := [(forUpdate, true), (acceptHas "negotiated PEIPS assistance information", true), (peipsIeEmpty, true)], deed := deletes oldPeips, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsOldPagingValues.watch : Watch dropsOldPagingValues where read := fun es => onlyAbout (dropsOldPagingValuesCases.flatMap (·.2.2)) (networkSteps updateLeftOpen .whole es)

def takesNewOnNewGutiCases : List StepCase :=
  [([forUpdate], [], [dropsOldGuti]),
   ([forUpdate, acceptHas "a TAI list"], [], [dropsOldTaiList]),
   ([forUpdate, peipsAssigned], [], [takesNewPeips]),
   ([forUpdate, probabilityAssigned], [], [takesNewProbability]),
   ([forUpdate, lpWuspsAssigned], [], [takesNewLpWusps]),
   ([forUpdate, lpWusStatusAssigned], [], [takesNewLpWusStatus]),
   ([forUpdate, lpWusStatusAssigned, newLpWusDisabled], [], [storesLpWusDisabled])]

/-- When the UE uses the new 5G-GUTI, the AMF takes the old 5G-GUTI, and the old TAI list if the accept gave a new one, as invalid, keeps the new PEIPS assistance information, paging probability, LP-WUSPS assistance information and LP-WUS status assigned instead of the old ones, and stores LP-WUS disabled when that is the new status. -/
abbrev takesNewOnNewGuti : Rule (Step newGutiUsedUp) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase takesNewOnNewGutiCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := dropsOldGuti, done := true }
  broken := { facts := [(forUpdate, true)], deed := dropsOldGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesNewOnNewGuti.watch : Watch takesNewOnNewGuti where read := fun es => onlyAbout (takesNewOnNewGutiCases.flatMap (·.2.2)) (networkSteps newGutiUsedUp .whole es)

def sendsNewPagingValuesCases : List StepCase :=
  [([forUpdate, peipsAssigned], [], [sendsUpdatedPeips]),
   ([forUpdate, lpWuspsAssigned], [], [sendsUpdatedLpWusps]),
   ([forUpdate, lpWusStatusAssigned], [], [sendsUpdatedLpWus])]

/-- When the UE uses the old 5G-GUTI, the AMF sends again, by the generic UE configuration update procedure, the new PEIPS assistance information, LP-WUSPS assistance information or LP-WUS status that the accept assigned. -/
abbrev sendsNewPagingValues : Rule (Step oldGutiUsed) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase sendsNewPagingValuesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (peipsAssigned, true)], deed := sendsUpdatedPeips, done := true }
  broken := { facts := [(forUpdate, true), (peipsAssigned, true)], deed := sendsUpdatedPeips, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsNewPagingValues.watch : Watch sendsNewPagingValues where read := fun es => onlyAbout (sendsNewPagingValuesCases.flatMap (·.2.2)) (networkSteps oldGutiUsed .whole es)

def pagesWithAssignedCases : List StepCase :=
  [([forUpdate, peipsAssigned, noOldSubgroup], [], [pagesWithNewSubgroup]),
   ([forUpdate, peipsAssigned, sameSubgroup], [], [pagesWithSameSubgroup]),
   ([forUpdate, lpWuspsAssigned, noOldLpSubgroup], [], [pagesWithNewLpSubgroup]),
   ([forUpdate, lpWuspsAssigned, sameLpSubgroup], [], [pagesWithSameLpSubgroup]),
   ([forUpdate, lpWusStatusAssigned], [lpWusOtherThanOld], [pagesWithSameLpWus]),
   ([forUpdate, probabilityAssigned, noOldProbability], [], [pagesWithNewProbability]),
   ([forUpdate, probabilityAssigned, sameProbability], [], [pagesWithSameProbability])]

/-- To page the UE, the AMF uses a newly assigned Paging subgroup ID, LP-WUSPS paging subgroup ID or paging probability when the UE had none, and the same value when the new one equals the old one; it uses the same LP-WUS status when the new one equals the old one. -/
abbrev pagesWithAssigned : Rule (Step pagesAfterUpdate) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase pagesWithAssignedCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (peipsAssigned, true), (noOldSubgroup, true)], deed := pagesWithNewSubgroup, done := true }
  broken := { facts := [(forUpdate, true), (peipsAssigned, true), (noOldSubgroup, true)], deed := pagesWithNewSubgroup, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagesWithAssigned.watch : Watch pagesWithAssigned where read := fun es => onlyAbout (pagesWithAssignedCases.flatMap (·.2.2)) (networkSteps pagesAfterUpdate .whole es)

def mayPageOldFirstCases : List StepCase :=
  [([forUpdate, peipsAssigned, otherSubgroup], [], [pagesOldThenNewSubgroup]),
   ([forUpdate, lpWuspsAssigned, otherLpSubgroup], [], [pagesOldThenNewLpSubgroup]),
   ([forUpdate, lpWusStatusAssigned, lpWusOtherThanOld], [], [pagesOldThenNewLpWus]),
   ([forUpdate, probabilityAssigned], [noOldProbability, sameProbability], [pagesOldThenNewProbability]),
   ([forUpdate], [], [pagesOldTmsiFirst])]

/-- When a new value differs from the old one, the AMF may page first with the old and then with the new; and it may page first, for some attempts, with the old 5G-S-TMSI in the old TAI list. -/
abbrev mayPageOldFirst : Rule (Step pagesAfterUpdate) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayPageOldFirstCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (peipsAssigned, true), (otherSubgroup, true)], deed := pagesOldThenNewSubgroup, done := true }
  broken := { facts := [(forUpdate, true), (peipsAssigned, true), (otherSubgroup, true)], deed := pagesOldThenNewSubgroup, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPageOldFirst.watch : Watch mayPageOldFirst where read := fun es => onlyAbout (mayPageOldFirstCases.flatMap (·.2.2)) (networkSteps pagesAfterUpdate .whole es)

def shouldPageNewListCases : List StepCase :=
  [([forUpdate, pagesWithOldTmsi, acceptHas "a TAI list"], [], [pagesAlsoInNewList])]

/-- Paging with the old 5G-S-TMSI, the AMF should also use the new TAI list that the accept gave. -/
abbrev shouldPageNewList : Rule (Step pagesAfterUpdate) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase shouldPageNewListCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (pagesWithOldTmsi, true), (acceptHas "a TAI list", true)], deed := pagesAlsoInNewList, done := true }
  broken := { facts := [(forUpdate, true), (pagesWithOldTmsi, true), (acceptHas "a TAI list", true)], deed := pagesAlsoInNewList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldPageNewList.watch : Watch shouldPageNewList where read := fun es => onlyAbout (shouldPageNewListCases.flatMap (·.2.2)) (networkSteps pagesAfterUpdate .whole es)

def mayUpdateAfterAnswerCases : List StepCase :=
  [([forUpdate], [], [startsGenericUcu])]

/-- When the UE answers, the AMF may start the generic UE configuration update procedure. -/
abbrev mayUpdateAfterAnswer : Rule (Step answersPagingAfterUpdate) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayUpdateAfterAnswerCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := startsGenericUcu, done := true }
  broken := { facts := [(forUpdate, true)], deed := startsGenericUcu, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUpdateAfterAnswer.watch : Watch mayUpdateAfterAnswer where read := fun es => onlyAbout (mayUpdateAfterAnswerCases.flatMap (·.2.2)) (networkSteps answersPagingAfterUpdate .whole es)

def updatesAfterAnswerCases : List StepCase :=
  [([forUpdate, answeredInBothLists], [], [startsGenericUcu]),
   ([forUpdate, peipsAssigned, hadOtherPeips], [], [startsGenericUcu]),
   ([forUpdate, lpWuspsAssigned, hadOtherLpWusps], [], [startsGenericUcu]),
   ([forUpdate, lpWusStatusAssigned, lpWusOtherThanOld], [], [startsGenericUcu])]

/-- It starts that procedure when the answer comes from a tracking area of both TAI lists, or when the accept assigned a PEIPS assistance information, LP-WUSPS assistance information or LP-WUS status other than the old one. -/
abbrev updatesAfterAnswer : Rule (Step answersPagingAfterUpdate) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase updatesAfterAnswerCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (answeredInBothLists, true)], deed := startsGenericUcu, done := true }
  broken := { facts := [(forUpdate, true), (answeredInBothLists, true)], deed := startsGenericUcu, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAfterAnswer.watch : Watch updatesAfterAnswer where read := fun es => onlyAbout (updatesAfterAnswerCases.flatMap (·.2.2)) (networkSteps answersPagingAfterUpdate .whole es)

def mayPageNewAfterSilenceCases : List StepCase :=
  [([forUpdate], [], [pagesNewTmsiAfter])]

/-- Without an answer to the paging with the old 5G-S-TMSI, the AMF may page, for some attempts, with the new 5G-S-TMSI and the new values. -/
abbrev mayPageNewAfterSilence : Rule (Step oldPagingUnanswered) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayPageNewAfterSilenceCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := pagesNewTmsiAfter, done := true }
  broken := { facts := [(forUpdate, true)], deed := pagesNewTmsiAfter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPageNewAfterSilence.watch : Watch mayPageNewAfterSilence where read := fun es => onlyAbout (mayPageNewAfterSilenceCases.flatMap (·.2.2)) (networkSteps oldPagingUnanswered .whole es)

def usesNewListAfterSilenceCases : List StepCase :=
  [([forUpdate, pagesWithNewTmsi, gaveNewGuti, acceptHas "a TAI list"], [], [pagesInNewListOnly])]

/-- Then, if the accept gave a new TAI list with the new 5G-GUTI, it pages in the new TAI list instead of the old one. -/
abbrev usesNewListAfterSilence : Rule (Step oldPagingUnanswered) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase usesNewListAfterSilenceCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (pagesWithNewTmsi, true), (gaveNewGuti, true), (acceptHas "a TAI list", true)], deed := pagesInNewListOnly, done := true }
  broken := { facts := [(forUpdate, true), (pagesWithNewTmsi, true), (gaveNewGuti, true), (acceptHas "a TAI list", true)], deed := pagesInNewListOnly, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesNewListAfterSilence.watch : Watch usesNewListAfterSilence where read := fun es => onlyAbout (usesNewListAfterSilenceCases.flatMap (·.2.2)) (networkSteps oldPagingUnanswered .whole es)

def handlesRepeatedUpdateCases : List StepCase :=
  [([forUpdate, contentDiffersUp], [], [abortsPreviousUpdate, progressesNewUpdate]),
   ([forUpdate], [contentDiffersUp], [resendsAccept, restartsT3550Here])]

/-- An update request between the REGISTRATION ACCEPT and the REGISTRATION COMPLETE expected replaces the previous update if its information elements differ; otherwise the AMF sends the REGISTRATION ACCEPT again and restarts T3550. -/
abbrev handlesRepeatedUpdate : Rule (Step updateBeforeComplete) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase handlesRepeatedUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (contentDiffersUp, true)], deed := abortsPreviousUpdate, done := true }
  broken := { facts := [(forUpdate, true), (contentDiffersUp, true)], deed := abortsPreviousUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesRepeatedUpdate.watch : Watch handlesRepeatedUpdate where read := fun es => onlyAbout (handlesRepeatedUpdateCases.flatMap (·.2.2)) (networkSteps updateBeforeComplete .whole es)

def noCountForRepeatedUpdateCases : List StepCase :=
  [([forUpdate], [contentDiffersUp], [countsT3550Again])]

/-- That retransmission does not increment the retransmission counter of T3550. -/
abbrev noCountForRepeatedUpdate : Rule (Step updateBeforeComplete) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase noCountForRepeatedUpdateCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (contentDiffersUp, false)], deed := countsT3550Again, done := false }
  broken := { facts := [(forUpdate, true), (contentDiffersUp, false)], deed := countsT3550Again, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCountForRepeatedUpdate.watch : Watch noCountForRepeatedUpdate where read := fun es => onlyAbout (noCountForRepeatedUpdateCases.flatMap (·.2.2)) (networkSteps updateBeforeComplete .whole es)

def handlesSecondUpdateCases : List StepCase :=
  [([forUpdate, contentDiffersUp], [], [abortsPreviousUpdate, progressesNewUpdate]),
   ([forUpdate], [contentDiffersUp], [goesOnWithFirstUpdate, dropsSecondUpdateRequest])]

/-- Before any answer, a second update request with other information elements replaces the first; with the same ones, the network continues the first and treats the second no further. -/
abbrev handlesSecondUpdate : Rule (Step updateRequestBeforeAnswer) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase handlesSecondUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (contentDiffersUp, true)], deed := abortsPreviousUpdate, done := true }
  broken := { facts := [(forUpdate, true), (contentDiffersUp, true)], deed := abortsPreviousUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesSecondUpdate.watch : Watch handlesSecondUpdate where read := fun es => onlyAbout (handlesSecondUpdateCases.flatMap (·.2.2)) (networkSteps updateRequestBeforeAnswer .whole es)

def resendsAfterHandoverInUpdateCases : List StepCase :=
  [([forUpdate, handoverWentWell, targetInTaiList], [], [resendsUpdateAnswer]),
   ([forUpdate, handoverFailedReported, connectionExists], [], [resendsUpdateAnswer])]

/-- The AMF sends the undelivered REGISTRATION ACCEPT or REJECT again once the intra AMF handover succeeds towards a tracking area of the TAI list, or once its failure is reported while the N1 NAS signalling connection exists. -/
abbrev resendsAfterHandoverInUpdate : Rule (Step updateAnswerUndelivered) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase resendsAfterHandoverInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (handoverWentWell, true), (targetInTaiList, true)], deed := resendsUpdateAnswer, done := true }
  broken := { facts := [(forUpdate, true), (handoverWentWell, true), (targetInTaiList, true)], deed := resendsUpdateAnswer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resendsAfterHandoverInUpdate.watch : Watch resendsAfterHandoverInUpdate where read := fun es => onlyAbout (resendsAfterHandoverInUpdateCases.flatMap (·.2.2)) (networkSteps updateAnswerUndelivered .whole es)

def settlesDeregistrationInUpdateCases : List StepCase :=
  [([forUpdate, switchOffDereg], [], [abortsUpdateSignalling, progressesDeregistration]),
   ([forUpdate], [switchOffDereg], [goesOnWithUpdate, deregistersAfterUpdateAtAmf])]

/-- On a DEREGISTRATION REQUEST before the REGISTRATION COMPLETE expected, the AMF aborts the signalling of the update towards the UE and progresses the de-registration for a switch off; otherwise it proceeds with the update and progresses the de-registration after it succeeds. -/
abbrev settlesDeregistrationInUpdate : Rule (Step deregistersBeforeComplete) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase settlesDeregistrationInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (switchOffDereg, true)], deed := abortsUpdateSignalling, done := true }
  broken := { facts := [(forUpdate, true), (switchOffDereg, true)], deed := abortsUpdateSignalling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesDeregistrationInUpdate.watch : Watch settlesDeregistrationInUpdate where read := fun es => onlyAbout (settlesDeregistrationInUpdateCases.flatMap (·.2.2)) (networkSteps deregistersBeforeComplete .whole es)

def mayRejectUnknownPeriodicCases : List StepCase :=
  [([forUpdate], [], [rejectsWith 10])]

/-- A new AMF without the 5GMM context of the subscription may reject a periodic registration update with #10. -/
abbrev mayRejectUnknownPeriodic : Rule (Step periodicWithoutContext) where
  sources := [⟨"24.501", "5.5.1.3.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase mayRejectUnknownPeriodicCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true)], deed := rejectsWith 10, done := true }
  broken := { facts := [(forUpdate, true)], deed := rejectsWith 10, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectUnknownPeriodic.watch : Watch mayRejectUnknownPeriodic where read := fun es => onlyAbout (mayRejectUnknownPeriodicCases.flatMap (·.2.2)) (networkSteps periodicWithoutContext .whole es)

end FiveG.Nas
