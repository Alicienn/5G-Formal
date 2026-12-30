import FiveG.Ngap.CarriageScenarios

/-! The subjects of the code of NGAP (38.413 9.4 and 9.5), of what carries it (38.410, 38.411, 38.412) and of non-3GPP access (29.413), each with a course of events where all its rules are at work, and the pairs of these rules that no known situation settles. -/
namespace FiveG.Ngap

def codeSubject : Subject where
  title := "NGAP: the ASN.1 of the messages and their encoding"
  members := [⟨encodesInAlignedPer.watch⟩, ⟨sendsKnownProcedure.watch⟩, ⟨givesTheCodeOfTheMessage.watch⟩, ⟨ordersIesAsTheirSet.watch⟩, ⟨givesIesByTheirPresence.watch⟩, ⟨takesIesFromTheirSet.watch⟩, ⟨givesValuesOfTheirTypes.watch⟩,
    ⟨givesTheIdOfEachIe.watch⟩, ⟨sendsTheValueItself.watch⟩, ⟨oneKindOfElementInAList.watch⟩, ⟨wrongConstructionIsAbstractSyntaxError.watch⟩, ⟨mayUsePrivateMessages.watch⟩, ⟨basicFunctionsAreNotPrivate.watch⟩]
  scenario := codeScenario
  together := Or.inr (by decide +kernel)

def interfacePointsSubject : Subject where
  title := "NGAP: the NG interface, layer 1, data link layer and IP"
  members := [⟨connectedThroughNg.watch⟩, ⟨mayHaveSeveralInterfaces.watch⟩, ⟨accessPointFulfilsAlone.watch⟩, ⟨interfaceSelectedByItsFunction.watch⟩, ⟨preventsNoLayer1Technique.watch⟩, ⟨preventsNoDataLinkProtocol.watch⟩,
    ⟨foreseesManagementFunctions.watch⟩, ⟨supportsAnIpVersion.watch⟩, ⟨supportsDiffserv.watch⟩, ⟨deliversPointToPoint.watch⟩]
  scenario := carriageScenario
  together := Or.inr (by decide +kernel)

def associationsSubject : Subject where
  title := "NGAP: SCTP associations and streams"
  members := [⟨supportsSctp.watch⟩, ⟨supportsSeveralEndpoints.watch⟩, ⟨ppidAsAssigned.watch⟩, ⟨ranEstablishesAssociation.watch⟩, ⟨destinationPortAsAssigned.watch⟩, ⟨mayUseDynamicPort.watch⟩, ⟨mayAskForAssociations.watch⟩,
    ⟨mayRestrictAssociation.watch⟩, ⟨selectsAssociationAsSpecified.watch⟩, ⟨mayCarryAnySignalling.watch⟩, ⟨updatesFirstOnNewAssociation.watch⟩, ⟨bindsByGlobalRanNodeId.watch⟩, ⟨reservesOnePairForNonUe.watch⟩, ⟨reservesPairForUes.watch⟩,
    ⟨reservesSeveralPairsForUes.watch⟩, ⟨streamCarriesOnlyItsSignalling.watch⟩, ⟨usesOneStreamForAUe.watch⟩, ⟨keepsTheStreamOfAUe.watch⟩, ⟨mayUseMultiHoming.watch⟩, ⟨maySendInitAgain.watch⟩, ⟨handlesInitAsRfc4960.watch⟩, ⟨congestionMayReduceSignalling.watch⟩]
  scenario := carriageScenario
  together := Or.inr (by decide +kernel)

def oneAssociationSubject : Subject where
  title := "NGAP: a single SCTP association"
  members := [⟨supportsSctp.watch⟩, ⟨ranEstablishesAssociation.watch⟩, ⟨destinationPortAsAssigned.watch⟩, ⟨asksOnlyWhereSeveral.watch⟩]
  scenario := oneAssociationScenario
  together := Or.inr (by decide +kernel)

def untrustedAccessSubject : Subject where
  title := "NGAP for non-3GPP access: an N3IWF"
  members := [⟨usesProceduresOfItsAccess.watch⟩, ⟨behavesAsRanNode.watch⟩, ⟨readsUuAsY2.watch⟩, ⟨ignoresIesOfOtherAccess.watch⟩, ⟨keepsIesOfItsAccess.watch⟩, ⟨takesOverFromOldAmf.watch⟩, ⟨readsIesForItsAccess.watch⟩, ⟨givesNodeIdOfItsAccess.watch⟩,
    ⟨givesLocationOfItsAccess.watch⟩, ⟨givesKeyOfItsAccess.watch⟩, ⟨identifiesUeWithinTheNode.watch⟩]
  scenario := n3iwfScenario
  together := Or.inr (by decide +kernel)

def unlistedMessageSubject : Subject where
  title := "NGAP for non-3GPP access: a message that is not for it"
  members := [⟨handlesUnlistedMessage.watch⟩]
  scenario := unlistedScenario
  together := Or.inr (by decide +kernel)

def wirelineAccessSubject : Subject where
  title := "NGAP for non-3GPP access: a W-AGF"
  members := [⟨usesProceduresOfItsAccess.watch⟩, ⟨behavesAsRanNode.watch⟩, ⟨readsUuAsY2.watch⟩, ⟨ignoresIesOfOtherAccess.watch⟩, ⟨storesRgCharacteristics.watch⟩, ⟨readsIesForItsAccess.watch⟩, ⟨givesNodeIdOfItsAccess.watch⟩, ⟨givesLocationOfItsAccess.watch⟩,
    ⟨givesKeyOfItsAccess.watch⟩, ⟨identifiesUeWithinTheNode.watch⟩]
  scenario := wagfScenario
  together := Or.inr (by decide +kernel)

/-! ## Pairs of rules that never meet -/

theorem asksOnlyWhereSeveral_or_mayAskForAssociations : Apart asksOnlyWhereSeveral mayAskForAssociations := ⟨fun x h k => by simp_all⟩
theorem supportsSctp_or_supportsSeveralEndpoints : Apart supportsSctp supportsSeveralEndpoints := ⟨fun x h k => by simp_all⟩
theorem basicFunctionsAreNotPrivate_or_mayUsePrivateMessages : Apart basicFunctionsAreNotPrivate mayUsePrivateMessages := ⟨fun x h k => by simp_all⟩
theorem preventsNoDataLinkProtocol_or_preventsNoLayer1Technique : Apart preventsNoDataLinkProtocol preventsNoLayer1Technique := ⟨fun x h k => by simp_all⟩
theorem givesLocationOfItsAccess_or_givesNodeIdOfItsAccess : Apart givesLocationOfItsAccess givesNodeIdOfItsAccess := ⟨fun x h k => by simp_all⟩

/-- Two entries of the list of ignored IEs have the same exceptions, or no message in common, or no IE. -/
def exceptionsAgree (a b : IgnoredIes) : Bool := a.exceptFor == b.exceptFor || !(a.messages.any b.messages.contains) || !(a.ies.any fun i => b.ies.any fun j => i.getLast? == j.getLast?)
theorem ignoresIesOfOtherAccess_or_keepsIesOfItsAccess : Apart ignoresIesOfOtherAccess keepsIesOfItsAccess := ⟨by
  rintro x ⟨_, c, hc, out⟩ ⟨e, he, in_⟩
  have all : (ignoredIes.all fun a => ignoredIes.all (exceptionsAgree a)) = true := by decide +kernel
  simp only [IeIgnored.cases, List.mem_filter, Bool.and_eq_true, List.any_eq_true, isAt, beq_iff_eq] at hc he
  obtain ⟨hc, mc, i, hi, li, _⟩ := hc
  obtain ⟨he, me, j, hj, lj, _⟩ := he
  have same := List.all_eq_true.mp (List.all_eq_true.mp all c hc) e he
  simp only [exceptionsAgree, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at same
  rcases same with (same | same) | same
  · exact out (same ▸ in_)
  · exact absurd (List.any_eq_true.mpr ⟨x.message, by simpa using mc, me⟩) (by simp [same])
  · have there : (c.ies.any fun i => e.ies.any fun j => i.getLast? == j.getLast?) = true := List.any_eq_true.mpr ⟨i, hi, List.any_eq_true.mpr ⟨j, hj, by rw [← li, ← lj]; exact beq_self_eq_true _⟩⟩
    simp [there] at same⟩

end FiveG.Ngap
