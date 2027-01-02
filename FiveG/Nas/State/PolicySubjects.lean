import FiveG.Nas.State.Policy
import FiveG.Nas.Story

/-! The subjects of: The delivery of UE policies between the PCF and the UE (24.501 annex D). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def policy0Scenario : List Event :=
  story 1000 "Policy0r0c0" (know [isPcf] ++ lack [byUeRequest] ++ on pcfInitiates [usesPtiOfPcf] ++ ends)
  ++ story 1100 "Policy0r1c0" (know [isUe] ++ on ueInitiatesPolicy [usesPtiOfUe] ++ ends)
  ++ story 1200 "Policy0r2c0" (know [isUe] ++ on answersPolicy [repeatsPti] ++ ends)
  ++ story 1300 "Policy0r2n" (know [isPcf] ++ on answersPolicy [repeatsPti] ++ ends)
  ++ story 1400 "Policy0r3c0" (know [isUe] ++ on answersPolicy [] [putsOtherPti] ++ ends)
  ++ story 1500 "Policy0r3n" (know [isPcf] ++ on answersPolicy [] [putsOtherPti] ++ ends)
  ++ story 1600 "Policy0r4c0" (know [isUe] ++ lack [codeOfImsi] ++ on matchesHplmn [] [deemsHplmn] ++ ends)
  ++ story 1700 "Policy0r4n" (know [isPcf] ++ lack [codeOfImsi] ++ on matchesHplmn [] [deemsHplmn] ++ ends)
  ++ story 1800 "Policy0r5c0" (know [isPcf, byProvisioningRequest] ++ on pcfManages [copiesRequestPti] ++ ends)
  ++ story 1900 "Policy0r5c1" (know [isPcf] ++ lack [byProvisioningRequest] ++ on pcfManages [allocatesPolicyPti] ++ ends)
  ++ story 2000 "Policy0r5c2" (know [isPcf] ++ on pcfManages [putsSections, sendsPolicyCommand, startsT3501] ++ ends)
  ++ story 2100 "Policy0r6c0" (know [isPcf, homePcf] ++ on pcfManages [putsNetworkClassmark] ++ ends)
  ++ story 2200 "Policy0r6c1" (know [isPcf, vpsSupported] ++ on pcfManages [putsVpsConfiguration] ++ ends)
  ++ story 2300 "Policy0r7c0" (know [isPcf] ++ lack [homePcf] ++ on pcfManages [] [putsNetworkClassmark] ++ ends)
  ++ story 2400 "Policy0r7c1" (know [isPcf] ++ lack [vpsSupported] ++ on pcfManages [] [putsVpsConfiguration] ++ ends)

def policy0Subject : Subject where
  title := "The delivery of UE policies between the PCF and the UE, part 1"
  members := [⟨pcfPti.watch⟩, ⟨uePti.watch⟩, ⟨samePti.watch⟩, ⟨noOtherPti.watch⟩, ⟨upsiOfHplmn.watch⟩, ⟨pcfSendsCommand.watch⟩, ⟨pcfMayAdd.watch⟩, ⟨pcfAddsNot.watch⟩]
  scenario := policy0Scenario
  together := Or.inr (by decide +kernel)

def policy1Scenario : List Event :=
  story 1000 "Policy1r0c0" (know [isUe] ++ lack [sectionKnown, sectionEmpty] ++ on commandComes [storesSection] ++ ends)
  ++ story 1100 "Policy1r0c1" (know [isUe, sectionKnown] ++ lack [sectionEmpty] ++ on commandComes [replacesSection] ++ ends)
  ++ story 1200 "Policy1r0c2" (know [isUe, sectionKnown, sectionEmpty] ++ on commandComes [deletesSection] ++ ends)
  ++ story 1300 "Policy1r1c0" (know [isUe, classmarkGiven, homeWithoutEhplmn] ++ on commandComes [replacesHandling] ++ ends)
  ++ story 1400 "Policy1r1c1" (know [isUe, classmarkGiven, homeWithEhplmn] ++ on commandComes [replacesHandling] ++ ends)
  ++ story 1500 "Policy1r1c2" (know [isUe, classmarkGiven, homeSnpn] ++ on commandComes [replacesHandling] ++ ends)
  ++ story 1600 "Policy1r2c0" (know [isUe, ueVps, vpsGiven, fullTuples] ++ on commandComes [deletesVps] ++ ends)
  ++ story 1700 "Policy1r2c1" (know [isUe, ueVps, vpsGiven, tuplesGiven] ++ lack [vpsStored] ++ on commandComes [storesVps] ++ ends)
  ++ story 1800 "Policy1r2c2" (know [isUe, ueVps, vpsGiven, tuplesGiven, vpsStored, tupleStored, tupleReceived] ++ lack [fullTuples, tupleWithUpsc] ++ on commandComes [deletesTuple] ++ ends)
  ++ story 1900 "Policy1r2c3" (know [isUe, ueVps, vpsGiven, tuplesGiven, vpsStored, tupleStored, tupleReceived, tupleWithUpsc] ++ lack [fullTuples] ++ on commandComes [replacesTuple] ++ ends)
  ++ story 2000 "Policy1r2c4" (know [isUe, ueVps, vpsGiven, tuplesGiven, vpsStored, tupleStored] ++ lack [fullTuples, tupleReceived] ++ on commandComes [keepsTuple] ++ ends)
  ++ story 2100 "Policy1r2c5" (know [isUe, ueVps, vpsGiven, tuplesGiven, vpsStored, tupleReceived] ++ lack [fullTuples, tupleStored, tupleWithUpsc] ++ on commandComes [ignoresTuple] ++ ends)
  ++ story 2200 "Policy1r2c6" (know [isUe, ueVps, vpsGiven, tuplesGiven, vpsStored, tupleReceived, tupleWithUpsc] ++ lack [fullTuples, tupleStored] ++ on commandComes [addsTuple] ++ ends)
  ++ story 2300 "Policy1r3c0" (know [isUe, fromSnpn] ++ lack [sectionEmpty] ++ on commandComes [tiesNid] ++ ends)
  ++ story 2400 "Policy1r4c0" (know [isUe, registersInOtherNetwork] ++ on sectionsKept [keepsSection] ++ ends)
  ++ story 2500 "Policy1r4c1" (know [isUe, otherNetworkSection, newSectionsToStore] ++ on sectionsKept [deletesSection] ++ ends)
  ++ story 2600 "Policy1r5c0" (know [isUe, allExecuted] ++ on commandExecuted [sendsPolicyComplete] ++ ends)
  ++ story 2700 "Policy1r5c1" (know [isUe] ++ lack [allExecuted] ++ on commandExecuted [sendsPolicyReject, listsFailures] ++ ends)
  ++ story 2800 "Policy1r6c0" (know [isPcf] ++ on completeComes [stopsT3501] ++ ends)
  ++ story 2900 "Policy1r7c0" (know [isPcf] ++ on completeComes [holdsPti] ++ ends)

def policy1Subject : Subject where
  title := "The delivery of UE policies between the PCF and the UE, part 2"
  members := [⟨ueExecutes.watch⟩, ⟨ueTakesHandling.watch⟩, ⟨ueTakesVps.watch⟩, ⟨nidTied.watch⟩, ⟨sectionsMayStay.watch⟩, ⟨ueAnswers.watch⟩, ⟨pcfStopsOnComplete.watch⟩, ⟨pcfHoldsPti.watch⟩]
  scenario := policy1Scenario
  together := Or.inr (by decide +kernel)

def policy2Scenario : List Event :=
  story 1000 "Policy2r0c0" (know [isPcf] ++ on commandRejectComes [stopsT3501, deemsOthersExecuted] ++ ends)
  ++ story 1100 "Policy2r1c0" (know [isPcf] ++ on commandRejectComes [holdsPti] ++ ends)
  ++ story 1200 "Policy2r2c0" (know [isPcf] ++ on ueNotReachable [stopsT3501] ++ ends)
  ++ story 1300 "Policy2r3c0" (know [isPcf, policyExpiriesLeft] ++ lack [policyFifthExpiry] ++ on t3501Expires [resendsPolicyCommand] ++ ends)
  ++ story 1400 "Policy2r3c1" (know [isPcf, policyFifthExpiry] ++ on t3501Expires [abortsPolicy] ++ ends)
  ++ story 1500 "Policy2r4c0" (know [isPcf, policyFifthExpiry] ++ on t3501Expires [] [resendsPolicyCommand] ++ ends)
  ++ story 1600 "Policy2r4c1" (know [isPcf, policyExpiriesLeft] ++ lack [policyFifthExpiry] ++ on t3501Expires [] [abortsPolicy] ++ ends)
  ++ story 1700 "Policy2r5c0" (know [isUe, aboutUrsp, upsiNotHplmn] ++ lack [snpnMode] ++ on badInstruction [putsCause111] ++ ends)
  ++ story 1800 "Policy2r5c1" (know [isUe, aboutUrsp, snpnMode, upsiNotSelectedSnpn] ++ on badInstruction [putsCause111] ++ ends)
  ++ story 1900 "Policy2r5c2" (know [isUe, aboutAndsp, upsiNotHplmn, upsiNotRplmn] ++ lack [snpnMode] ++ on badInstruction [putsCause111] ++ ends)
  ++ story 2000 "Policy2r5c3" (know [isUe, aboutAndsp, snpnMode, upsiNotSubscribedSnpn, upsiNotRsnpn] ++ on badInstruction [putsCause111] ++ ends)
  ++ story 2100 "Policy2r5c4" (know [isUe, aboutUrsp, snpnMode, upsiOfSelectedSnpn, visitsSnpn, storedIndicationForbids] ++ on badInstruction [putsCause111] ++ ends)
  ++ story 2200 "Policy2r5c5" (know [isUe, aboutUrsp, snpnMode, upsiOfSelectedSnpn, visitsSnpn, noStoredIndication, configuredIndicationForbids] ++ on badInstruction [putsCause111] ++ ends)
  ++ story 2300 "Policy2r6c0" (know [isUe] ++ on policyAnswerLost [deemsPolicyComplete] ++ ends)
  ++ story 2400 "Policy2r7c0" (know [isUe] ++ on policyAnswerLost [] [diagnosesError] ++ ends)
  ++ story 2500 "Policy2r8c0" (know [isUe] ++ on commandRepeated [dropsRepeatedCommand, resendsPolicyAnswer] ++ ends)

def policy2Subject : Subject where
  title := "The delivery of UE policies between the PCF and the UE, part 3"
  members := [⟨pcfStopsOnReject.watch⟩, ⟨pcfHoldsPtiOnReject.watch⟩, ⟨pcfStopsUnreachable.watch⟩, ⟨pcfRepeats.watch⟩, ⟨pcfRepeatsNoMore.watch⟩, ⟨badInstructionRefused.watch⟩, ⟨lostAnswerEnds.watch⟩, ⟨lostAnswerNoError.watch⟩, ⟨repeatedCommand.watch⟩]
  scenario := policy2Scenario
  together := Or.inr (by decide +kernel)

def policy3Scenario : List Event :=
  story 1000 "Policy3r0c0" (know [isUe] ++ on ueIndicatesState [allocatesPolicyPti, saysAndsp, saysEpsUrsp, sendsStateIndication] ++ ends)
  ++ story 1100 "Policy3r0c1" (know [isUe, upsiForPlmnThere] ++ lack [snpnMode] ++ on ueIndicatesState [putsPlmnUpsis] ++ ends)
  ++ story 1200 "Policy3r0c2" (know [isUe, snpnMode, upsiForSnpnThere] ++ on ueIndicatesState [putsSnpnUpsis] ++ ends)
  ++ story 1300 "Policy3r0c3" (know [isUe, ueVps] ++ on ueIndicatesState [setsSvpsu] ++ ends)
  ++ story 1400 "Policy3r0c4" (know [isUe, reportsUrspEnforcement] ++ on ueIndicatesState [setsRure] ++ ends)
  ++ story 1500 "Policy3r0c5" (know [isUe, extendedTags] ++ on ueIndicatesState [setsE802] ++ ends)
  ++ story 1600 "Policy3r1c0" (know [isUe] ++ on ueIndicatesState [putsOsIds] ++ ends)
  ++ story 1700 "Policy3r2c0" (know [isPcf] ++ on stateIndicationComes [followsStage2Policy] ++ ends)
  ++ story 1800 "Policy3r3c0" (know [isUe] ++ on appliesPolicy (policyKinds.map considersAllParts) ++ ends)
  ++ story 1900 "Policy3r4c0" (know [isUe, sectionOfHplmn, upscInTuple, vplmnEverywhere, tupleNamesRplmn] ++ on appliesVps [takesAsVpsOfRplmn] ++ ends)
  ++ story 2000 "Policy3r4c1" (know [isUe, sectionOfHplmn, upscInTuple, vplmnEverywhere, tupleNamesRplmnMcc] ++ on appliesVps [takesAsVpsOfRplmn] ++ ends)
  ++ story 2100 "Policy3r4c2" (know [isUe, sectionOfHplmn, upscInTuple, vplmnEverywhere, tupleNamesAny] ++ on appliesVps [takesAsVpsOfRplmn] ++ ends)
  ++ story 2200 "Policy3r4c3" (know [isUe, sectionOfHplmn, upscInTuple, vplmnEverywhere, equivalentIsVplmn, tupleNamesEquivalent] ++ on appliesVps [takesAsVpsOfEquivalent] ++ ends)
  ++ story 2300 "Policy3r4c4" (know [isUe, sectionOfHplmn, upscInTuple, vplmnEverywhere, equivalentIsVplmn, tupleNamesEquivalentMcc] ++ on appliesVps [takesAsVpsOfEquivalent] ++ ends)
  ++ story 2400 "Policy3r4c5" (know [isUe, sectionOfHplmn, upscInTuple, vplmnEverywhere, equivalentIsVplmn, tupleNamesAny] ++ on appliesVps [takesAsVpsOfEquivalent] ++ ends)
  ++ story 2500 "Policy3r4c6" (know [isUe] ++ lack [sectionOfHplmn] ++ on appliesVps [takesAsPgUrsp] ++ ends)
  ++ story 2600 "Policy3r4c7" (know [isUe] ++ lack [upscInTuple] ++ on appliesVps [takesAsPgUrsp] ++ ends)
  ++ story 2700 "Policy3r4c8" (know [isUe] ++ on appliesVps [takesAsSignalled] ++ ends)

def policy3Subject : Subject where
  title := "The delivery of UE policies between the PCF and the UE, part 4"
  members := [⟨ueTellsState.watch⟩, ⟨ueMayTellOs.watch⟩, ⟨pcfTakesState.watch⟩, ⟨policyAssembled.watch⟩, ⟨vpsSorted.watch⟩]
  scenario := policy3Scenario
  together := Or.inr (by decide +kernel)

theorem samePti_or_noOtherPti : Apart samePti noOtherPti := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pcfSendsCommand_or_pcfMayAdd : Apart pcfSendsCommand pcfMayAdd := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pcfSendsCommand_or_pcfAddsNot : Apart pcfSendsCommand pcfAddsNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pcfMayAdd_or_pcfAddsNot : Apart pcfMayAdd pcfAddsNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ueExecutes_or_ueTakesHandling : Apart ueExecutes ueTakesHandling := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ueExecutes_or_ueTakesVps : Apart ueExecutes ueTakesVps := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ueExecutes_or_nidTied : Apart ueExecutes nidTied := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ueTakesHandling_or_ueTakesVps : Apart ueTakesHandling ueTakesVps := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ueTakesHandling_or_nidTied : Apart ueTakesHandling nidTied := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ueTakesVps_or_nidTied : Apart ueTakesVps nidTied := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pcfStopsOnComplete_or_pcfHoldsPti : Apart pcfStopsOnComplete pcfHoldsPti := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pcfStopsOnReject_or_pcfHoldsPtiOnReject : Apart pcfStopsOnReject pcfHoldsPtiOnReject := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem pcfRepeats_or_pcfRepeatsNoMore : Apart pcfRepeats pcfRepeatsNoMore := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem lostAnswerEnds_or_lostAnswerNoError : Apart lostAnswerEnds lostAnswerNoError := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ueTellsState_or_ueMayTellOs : Apart ueTellsState ueMayTellOs := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
