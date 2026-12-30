import FiveG.Nas.Registration.UpdateNetworkAbnormal
import FiveG.Nas.Story

/-! The subjects of: The abnormal cases of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.8) -/
namespace FiveG.Nas

def updNetworkAbnormal0Scenario : List Event :=
  story 1000 "updNe0r0c0" (know [isNetwork, forUpdate] ++ on layerFailsAtAmf [abortsUpdateProcedure, amfEntersIdle] ++ ends)
  ++ story 1100 "updNe0r1c0" (know [isNetwork, forUpdate, expiredFifth] ++ on t3550Expires [abortsUpdateProcedure] ++ ends)
  ++ story 1200 "updNe0r2c0" (know [isNetwork, forUpdate, gaveNewGuti] ++ lack [oldGutiFromOther, oldGutiNowInvalid] ++ on updateLeftOpen [holdsBothGutis] ++ ends)
  ++ story 1300 "updNe0r2c1" (know [isNetwork, forUpdate, acceptHas "a TAI list"] ++ lack [oldTaiListInvalid] ++ on updateLeftOpen [holdsBothTaiLists] ++ ends)
  ++ story 1400 "updNe0r2c2" (know [isNetwork, forUpdate, acceptHas "negotiated PEIPS assistance information", peipsAssigned, hadOtherPeips] ++ lack [oldPeipsInvalid] ++ on updateLeftOpen [holdsBothPeips] ++ ends)
  ++ story 1500 "updNe0r2c3" (know [isNetwork, forUpdate, acceptHas "negotiated WUS assistance information", probabilityAssigned, hadOtherProbability] ++ lack [oldProbabilityInvalid] ++ on updateLeftOpen [holdsBothProbabilities] ++ ends)
  ++ story 1600 "updNe0r2c4" (know [isNetwork, forUpdate, acceptHas "negotiated LP-WUSPS assistance information", lpWuspsAssigned, hadOtherLpWusps] ++ lack [oldLpWuspsInvalid] ++ on updateLeftOpen [holdsBothLpWusps] ++ ends)
  ++ story 1700 "updNe0r2c5" (know [isNetwork, forUpdate, acceptHas "an LP-WUS status", lpWusStatusAssigned, hadLpWusStatus] ++ lack [oldLpWusInvalid] ++ on updateLeftOpen [holdsBothLpWusStatus] ++ ends)
  ++ story 1800 "updNe0r3c0" (know [isNetwork, forUpdate, acceptHas "negotiated PEIPS assistance information", peipsIeEmpty] ++ on updateLeftOpen [deletes oldPeips] ++ ends)
  ++ story 1900 "updNe0r3c1" (know [isNetwork, forUpdate, acceptHas "negotiated WUS assistance information", wusIeEmpty] ++ on updateLeftOpen [deletes oldProbability] ++ ends)
  ++ story 2000 "updNe0r3c2" (know [isNetwork, forUpdate, acceptHas "negotiated LP-WUSPS assistance information", lpWuspsIeEmpty] ++ on updateLeftOpen [deletes oldLpWusps] ++ ends)
  ++ story 2100 "updNe0r3c3" (know [isNetwork, forUpdate] ++ lack [acceptHas "negotiated PEIPS assistance information"] ++ on updateLeftOpen [deletes oldLpWusps] ++ ends)
  ++ story 2200 "updNe0r3c4" (know [isNetwork, forUpdate] ++ lack [acceptHas "negotiated WUS assistance information"] ++ on updateLeftOpen [deletes oldProbability] ++ ends)
  ++ story 2300 "updNe0r3c5" (know [isNetwork, forUpdate] ++ lack [acceptHas "negotiated LP-WUSPS assistance information"] ++ on updateLeftOpen [deletes oldLpWusps] ++ ends)
  ++ story 2400 "updNe0r3c6" (know [isNetwork, forUpdate] ++ lack [acceptHas "an LP-WUS status"] ++ on updateLeftOpen [deletes wusDisabledStatus] ++ ends)
  ++ story 2500 "updNe0r4c0" (know [isNetwork, forUpdate] ++ on newGutiUsedUp [dropsOldGuti] ++ ends)
  ++ story 2600 "updNe0r4c1" (know [isNetwork, forUpdate, acceptHas "a TAI list"] ++ on newGutiUsedUp [dropsOldTaiList] ++ ends)
  ++ story 2700 "updNe0r4c2" (know [isNetwork, forUpdate, peipsAssigned] ++ on newGutiUsedUp [takesNewPeips] ++ ends)
  ++ story 2800 "updNe0r4c3" (know [isNetwork, forUpdate, probabilityAssigned] ++ on newGutiUsedUp [takesNewProbability] ++ ends)
  ++ story 2900 "updNe0r4c4" (know [isNetwork, forUpdate, lpWuspsAssigned] ++ on newGutiUsedUp [takesNewLpWusps] ++ ends)
  ++ story 3000 "updNe0r4c5" (know [isNetwork, forUpdate, lpWusStatusAssigned] ++ on newGutiUsedUp [takesNewLpWusStatus] ++ ends)
  ++ story 3100 "updNe0r4c6" (know [isNetwork, forUpdate, lpWusStatusAssigned, newLpWusDisabled] ++ on newGutiUsedUp [storesLpWusDisabled] ++ ends)

def updNetworkAbnormal0Subject : Subject where
  title := "The abnormal cases of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.8), part 1"
  members := [⟨endsUpdateOnFailure.watch⟩, ⟨abortsUpdateAtFifth.watch⟩, ⟨holdsOldAndNew.watch⟩, ⟨dropsOldPagingValues.watch⟩, ⟨takesNewOnNewGuti.watch⟩]
  scenario := updNetworkAbnormal0Scenario
  together := Or.inr (by decide +kernel)

def updNetworkAbnormal1Scenario : List Event :=
  story 1000 "updNe1r0c0" (know [isNetwork, forUpdate, peipsAssigned] ++ on oldGutiUsed [sendsUpdatedPeips] ++ ends)
  ++ story 1100 "updNe1r0c1" (know [isNetwork, forUpdate, lpWuspsAssigned] ++ on oldGutiUsed [sendsUpdatedLpWusps] ++ ends)
  ++ story 1200 "updNe1r0c2" (know [isNetwork, forUpdate, lpWusStatusAssigned] ++ on oldGutiUsed [sendsUpdatedLpWus] ++ ends)
  ++ story 1300 "updNe1r1c0" (know [isNetwork, forUpdate, peipsAssigned, noOldSubgroup] ++ on pagesAfterUpdate [pagesWithNewSubgroup] ++ ends)
  ++ story 1400 "updNe1r1c1" (know [isNetwork, forUpdate, peipsAssigned, sameSubgroup] ++ on pagesAfterUpdate [pagesWithSameSubgroup] ++ ends)
  ++ story 1500 "updNe1r1c2" (know [isNetwork, forUpdate, lpWuspsAssigned, noOldLpSubgroup] ++ on pagesAfterUpdate [pagesWithNewLpSubgroup] ++ ends)
  ++ story 1600 "updNe1r1c3" (know [isNetwork, forUpdate, lpWuspsAssigned, sameLpSubgroup] ++ on pagesAfterUpdate [pagesWithSameLpSubgroup] ++ ends)
  ++ story 1700 "updNe1r1c4" (know [isNetwork, forUpdate, lpWusStatusAssigned] ++ lack [lpWusOtherThanOld] ++ on pagesAfterUpdate [pagesWithSameLpWus] ++ ends)
  ++ story 1800 "updNe1r1c5" (know [isNetwork, forUpdate, probabilityAssigned, noOldProbability] ++ on pagesAfterUpdate [pagesWithNewProbability] ++ ends)
  ++ story 1900 "updNe1r1c6" (know [isNetwork, forUpdate, probabilityAssigned, sameProbability] ++ on pagesAfterUpdate [pagesWithSameProbability] ++ ends)
  ++ story 2000 "updNe1r2c0" (know [isNetwork, forUpdate, peipsAssigned, otherSubgroup] ++ on pagesAfterUpdate [pagesOldThenNewSubgroup] ++ ends)
  ++ story 2100 "updNe1r2c1" (know [isNetwork, forUpdate, lpWuspsAssigned, otherLpSubgroup] ++ on pagesAfterUpdate [pagesOldThenNewLpSubgroup] ++ ends)
  ++ story 2200 "updNe1r2c2" (know [isNetwork, forUpdate, lpWusStatusAssigned, lpWusOtherThanOld] ++ on pagesAfterUpdate [pagesOldThenNewLpWus] ++ ends)
  ++ story 2300 "updNe1r2c3" (know [isNetwork, forUpdate, probabilityAssigned] ++ lack [noOldProbability, sameProbability] ++ on pagesAfterUpdate [pagesOldThenNewProbability] ++ ends)
  ++ story 2400 "updNe1r2c4" (know [isNetwork, forUpdate] ++ on pagesAfterUpdate [pagesOldTmsiFirst] ++ ends)
  ++ story 2500 "updNe1r3c0" (know [isNetwork, forUpdate, pagesWithOldTmsi, acceptHas "a TAI list"] ++ on pagesAfterUpdate [pagesAlsoInNewList] ++ ends)
  ++ story 2600 "updNe1r4c0" (know [isNetwork, forUpdate] ++ on answersPagingAfterUpdate [startsGenericUcu] ++ ends)
  ++ story 2700 "updNe1r5c0" (know [isNetwork, forUpdate, answeredInBothLists] ++ on answersPagingAfterUpdate [startsGenericUcu] ++ ends)
  ++ story 2800 "updNe1r5c1" (know [isNetwork, forUpdate, peipsAssigned, hadOtherPeips] ++ on answersPagingAfterUpdate [startsGenericUcu] ++ ends)
  ++ story 2900 "updNe1r5c2" (know [isNetwork, forUpdate, lpWuspsAssigned, hadOtherLpWusps] ++ on answersPagingAfterUpdate [startsGenericUcu] ++ ends)
  ++ story 3000 "updNe1r5c3" (know [isNetwork, forUpdate, lpWusStatusAssigned, lpWusOtherThanOld] ++ on answersPagingAfterUpdate [startsGenericUcu] ++ ends)
  ++ story 3100 "updNe1r6c0" (know [isNetwork, forUpdate] ++ on oldPagingUnanswered [pagesNewTmsiAfter] ++ ends)
  ++ story 3200 "updNe1r7c0" (know [isNetwork, forUpdate, pagesWithNewTmsi, gaveNewGuti, acceptHas "a TAI list"] ++ on oldPagingUnanswered [pagesInNewListOnly] ++ ends)

def updNetworkAbnormal1Subject : Subject where
  title := "The abnormal cases of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.8), part 2"
  members := [⟨sendsNewPagingValues.watch⟩, ⟨pagesWithAssigned.watch⟩, ⟨mayPageOldFirst.watch⟩, ⟨shouldPageNewList.watch⟩, ⟨mayUpdateAfterAnswer.watch⟩, ⟨updatesAfterAnswer.watch⟩, ⟨mayPageNewAfterSilence.watch⟩, ⟨usesNewListAfterSilence.watch⟩]
  scenario := updNetworkAbnormal1Scenario
  together := Or.inr (by decide +kernel)

def updNetworkAbnormal2Scenario : List Event :=
  story 1000 "updNe2r0c0" (know [isNetwork, forUpdate, contentDiffersUp] ++ on updateBeforeComplete [abortsPreviousUpdate, progressesNewUpdate] ++ ends)
  ++ story 1100 "updNe2r0c1" (know [isNetwork, forUpdate] ++ lack [contentDiffersUp] ++ on updateBeforeComplete [resendsAccept, restartsT3550Here] ++ ends)
  ++ story 1200 "updNe2r1c0" (know [isNetwork, forUpdate] ++ lack [contentDiffersUp] ++ on updateBeforeComplete [] [countsT3550Again] ++ ends)
  ++ story 1300 "updNe2r2c0" (know [isNetwork, forUpdate, contentDiffersUp] ++ on updateRequestBeforeAnswer [abortsPreviousUpdate, progressesNewUpdate] ++ ends)
  ++ story 1400 "updNe2r2c1" (know [isNetwork, forUpdate] ++ lack [contentDiffersUp] ++ on updateRequestBeforeAnswer [goesOnWithFirstUpdate, dropsSecondUpdateRequest] ++ ends)
  ++ story 1500 "updNe2r3c0" (know [isNetwork, forUpdate, handoverWentWell, targetInTaiList] ++ on updateAnswerUndelivered [resendsUpdateAnswer] ++ ends)
  ++ story 1600 "updNe2r3c1" (know [isNetwork, forUpdate, handoverFailedReported, connectionExists] ++ on updateAnswerUndelivered [resendsUpdateAnswer] ++ ends)
  ++ story 1700 "updNe2r4c0" (know [isNetwork, forUpdate, switchOffDereg] ++ on deregistersBeforeComplete [abortsUpdateSignalling, progressesDeregistration] ++ ends)
  ++ story 1800 "updNe2r4c1" (know [isNetwork, forUpdate] ++ lack [switchOffDereg] ++ on deregistersBeforeComplete [goesOnWithUpdate, deregistersAfterUpdateAtAmf] ++ ends)
  ++ story 1900 "updNe2r5c0" (know [isNetwork, forUpdate] ++ on periodicWithoutContext [rejectsWith 10] ++ ends)

def updNetworkAbnormal2Subject : Subject where
  title := "The abnormal cases of the registration for mobility and periodic registration update in the network (24.501 5.5.1.3.8), part 3"
  members := [⟨handlesRepeatedUpdate.watch⟩, ⟨noCountForRepeatedUpdate.watch⟩, ⟨handlesSecondUpdate.watch⟩, ⟨resendsAfterHandoverInUpdate.watch⟩, ⟨settlesDeregistrationInUpdate.watch⟩, ⟨mayRejectUnknownPeriodic.watch⟩]
  scenario := updNetworkAbnormal2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
