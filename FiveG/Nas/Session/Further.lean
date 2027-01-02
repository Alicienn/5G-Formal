import FiveG.Nas.Session.ClauseAdditions
import FiveG.Nas.Session.ModificationCommand
import FiveG.Nas.Session.UeModificationInitiation

/-! What the first readings of 24.501 6.3.2.2 and 6.4.2.1 found missing: what a UE without the support does not get, and what it does not start while a timer holds it back. -/
namespace FiveG.Nas

def noPortContainerWithoutSupportCases : List StepCase :=
  [([], [tpmicSet], [commandHas "Port management information container" ""])]

/-- A UE that did not set the TPMIC bit in its 5GSM capability gets no port management information container in the command. -/
abbrev noPortContainerWithoutSupport : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noPortContainerWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(tpmicSet, false)], deed := commandHas "Port management information container" "", done := false }
  broken := { facts := [(tpmicSet, false)], deed := commandHas "Port management information container" "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPortContainerWithoutSupport.watch : Watch noPortContainerWithoutSupport where read := fun es => onlyAbout (noPortContainerWithoutSupportCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noRediscoveryWithoutSupportCases : List StepCase :=
  [([], [indicatedRediscovery], [commandHas epcoIe "EAS rediscovery indication",
     commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv4 address range",
     commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv6 address range",
     commandHas epcoIe "EAS rediscovery indication with impacted EAS FQDN"])]

/-- A UE that did not indicate that it supports EAS rediscovery, neither when it set the PDU session up nor in a request to modify it, gets no EAS rediscovery indication in the command, with an impact or without. -/
abbrev noRediscoveryWithoutSupport : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noRediscoveryWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(indicatedRediscovery, false)], deed := commandHas epcoIe "EAS rediscovery indication", done := false }
  broken := { facts := [(indicatedRediscovery, false)], deed := commandHas epcoIe "EAS rediscovery indication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRediscoveryWithoutSupport.watch : Watch noRediscoveryWithoutSupport where read := fun es => onlyAbout (noRediscoveryWithoutSupportCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

/-- While T3396, T3584, T3585 or the back-off timer holds the UE back, it does not start the modification that gives the network its 5GSM parameters and capabilities: it waits for the timer to expire, and then `capabilitiesAfterBackOff` makes it start. The timers are those of `noRevokingModificationWhileHeldCases`. -/
abbrev noCapabilitiesWhileHeldBack : Rule (Step capabilitiesToGive) where
  sources := [⟨"24.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRevokingModificationWhileHeldCases
  demands x := x.done = false
  respected := { facts := [(blockedBy t3396, true)], deed := initiates ueModificationProc, done := false }
  broken := { facts := [(blockedBy t3396, true)], deed := initiates ueModificationProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCapabilitiesWhileHeldBack.watch : Watch noCapabilitiesWhileHeldBack where read := fun es => onlyAbout (noRevokingModificationWhileHeldCases.flatMap (·.2.2)) (ueSteps capabilitiesToGive .whole es)

/-! ## With the rules on the same occasion -/

theorem sendsModificationCommand_or_noPortContainerWithoutSupport : Apart sendsModificationCommand noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesChangedQos_or_noPortContainerWithoutSupport : Apart givesChangedQos noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filtersWithinUeMaximum_or_noPortContainerWithoutSupport : Apart filtersWithinUeMaximum noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayBindToDedicatedFlow_or_noPortContainerWithoutSupport : Apart mayBindToDedicatedFlow noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayBindToExistingFlow_or_noPortContainerWithoutSupport : Apart mayBindToExistingFlow noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem existingFlowOnlyIfNoDedicated_or_noPortContainerWithoutSupport : Apart existingFlowOnlyIfNoDedicated noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem oneFlowForSegregation_or_noPortContainerWithoutSupport : Apart oneFlowForSegregation noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ruleForSegregatedFlows_or_noPortContainerWithoutSupport : Apart ruleForSegregatedFlows noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem describesNewFlow_or_noPortContainerWithoutSupport : Apart describesNewFlow noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesChangedParameters_or_noPortContainerWithoutSupport : Apart givesChangedParameters noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem learnsCapabilityOfRequest_or_noPortContainerWithoutSupport : Apart learnsCapabilityOfRequest noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveRqTimer_or_noPortContainerWithoutSupport : Apart mayGiveRqTimer noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRqTimerWithoutRqos_or_noPortContainerWithoutSupport : Apart noRqTimerWithoutRqos noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPortContainer_or_noPortContainerWithoutSupport : Apart givesPortContainer noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem firstModificationAfterS1_or_noPortContainerWithoutSupport : Apart firstModificationAfterS1 noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noAlwaysOnUnasked_or_noPortContainerWithoutSupport : Apart noAlwaysOnUnasked noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnForUrllc_or_noPortContainerWithoutSupport : Apart alwaysOnForUrllc noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveProtocolDescription_or_noPortContainerWithoutSupport : Apart mayGiveProtocolDescription noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noProtocolDescriptionOtherwise_or_noPortContainerWithoutSupport : Apart noProtocolDescriptionOtherwise noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersMbsJoin_or_noPortContainerWithoutSupport : Apart answersMbsJoin noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveMbsDetails_or_noPortContainerWithoutSupport : Apart mayGiveMbsDetails noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noMbsBackOffOtherwise_or_noPortContainerWithoutSupport : Apart noMbsBackOffOtherwise noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem tellsMbsRemoval_or_noPortContainerWithoutSupport : Apart tellsMbsRemoval noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayUpdateAtRemoval_or_noPortContainerWithoutSupport : Apart mayUpdateAtRemoval noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem updatesMbsSession_or_noPortContainerWithoutSupport : Apart updatesMbsSession noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesAtsssUpdate_or_noPortContainerWithoutSupport : Apart givesAtsssUpdate noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSsc3Reactivation_or_noPortContainerWithoutSupport : Apart asksSsc3Reactivation noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveAddressLifetime_or_noPortContainerWithoutSupport : Apart mayGiveAddressLifetime noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noAddressLifetimeOtherwise_or_noPortContainerWithoutSupport : Apart noAddressLifetimeOtherwise noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRenegotiateCompression_or_noPortContainerWithoutSupport : Apart mayRenegotiateCompression noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCompressionRenegotiationOtherwise_or_noPortContainerWithoutSupport : Apart noCompressionRenegotiationOtherwise noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesC2Result_or_noPortContainerWithoutSupport : Apart givesC2Result noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesUuaaResult_or_noPortContainerWithoutSupport : Apart givesUuaaResult noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ecsContent_or_noPortContainerWithoutSupport : Apart ecsContent noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDnsServers_or_noPortContainerWithoutSupport : Apart givesDnsServers noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesRediscovery_or_noPortContainerWithoutSupport : Apart givesRediscovery noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem rediscoveryImpactSupported_or_noPortContainerWithoutSupport : Apart rediscoveryImpactSupported noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem restoresPcscf_or_noPortContainerWithoutSupport : Apart restoresPcscf noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem retainsOnAlternativeSlice_or_noPortContainerWithoutSupport : Apart retainsOnAlternativeSlice noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesN3qaiIe_or_noPortContainerWithoutSupport : Apart givesN3qaiIe noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem maySignalSrtp_or_noPortContainerWithoutSupport : Apart maySignalSrtp noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noSrtpOtherwise_or_noPortContainerWithoutSupport : Apart noSrtpOtherwise noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveL4s_or_noPortContainerWithoutSupport : Apart mayGiveL4s noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noL4sOtherwise_or_noPortContainerWithoutSupport : Apart noL4sOtherwise noPortContainerWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem sendsModificationCommand_or_noRediscoveryWithoutSupport : Apart sendsModificationCommand noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesChangedQos_or_noRediscoveryWithoutSupport : Apart givesChangedQos noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem filtersWithinUeMaximum_or_noRediscoveryWithoutSupport : Apart filtersWithinUeMaximum noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayBindToDedicatedFlow_or_noRediscoveryWithoutSupport : Apart mayBindToDedicatedFlow noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayBindToExistingFlow_or_noRediscoveryWithoutSupport : Apart mayBindToExistingFlow noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem existingFlowOnlyIfNoDedicated_or_noRediscoveryWithoutSupport : Apart existingFlowOnlyIfNoDedicated noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem oneFlowForSegregation_or_noRediscoveryWithoutSupport : Apart oneFlowForSegregation noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ruleForSegregatedFlows_or_noRediscoveryWithoutSupport : Apart ruleForSegregatedFlows noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem describesNewFlow_or_noRediscoveryWithoutSupport : Apart describesNewFlow noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesChangedParameters_or_noRediscoveryWithoutSupport : Apart givesChangedParameters noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem learnsCapabilityOfRequest_or_noRediscoveryWithoutSupport : Apart learnsCapabilityOfRequest noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveRqTimer_or_noRediscoveryWithoutSupport : Apart mayGiveRqTimer noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRqTimerWithoutRqos_or_noRediscoveryWithoutSupport : Apart noRqTimerWithoutRqos noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesPortContainer_or_noRediscoveryWithoutSupport : Apart givesPortContainer noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem firstModificationAfterS1_or_noRediscoveryWithoutSupport : Apart firstModificationAfterS1 noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noAlwaysOnUnasked_or_noRediscoveryWithoutSupport : Apart noAlwaysOnUnasked noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem alwaysOnForUrllc_or_noRediscoveryWithoutSupport : Apart alwaysOnForUrllc noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveProtocolDescription_or_noRediscoveryWithoutSupport : Apart mayGiveProtocolDescription noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noProtocolDescriptionOtherwise_or_noRediscoveryWithoutSupport : Apart noProtocolDescriptionOtherwise noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem answersMbsJoin_or_noRediscoveryWithoutSupport : Apart answersMbsJoin noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveMbsDetails_or_noRediscoveryWithoutSupport : Apart mayGiveMbsDetails noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noMbsBackOffOtherwise_or_noRediscoveryWithoutSupport : Apart noMbsBackOffOtherwise noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem tellsMbsRemoval_or_noRediscoveryWithoutSupport : Apart tellsMbsRemoval noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayUpdateAtRemoval_or_noRediscoveryWithoutSupport : Apart mayUpdateAtRemoval noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem updatesMbsSession_or_noRediscoveryWithoutSupport : Apart updatesMbsSession noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesAtsssUpdate_or_noRediscoveryWithoutSupport : Apart givesAtsssUpdate noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem asksSsc3Reactivation_or_noRediscoveryWithoutSupport : Apart asksSsc3Reactivation noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveAddressLifetime_or_noRediscoveryWithoutSupport : Apart mayGiveAddressLifetime noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noAddressLifetimeOtherwise_or_noRediscoveryWithoutSupport : Apart noAddressLifetimeOtherwise noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayRenegotiateCompression_or_noRediscoveryWithoutSupport : Apart mayRenegotiateCompression noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noCompressionRenegotiationOtherwise_or_noRediscoveryWithoutSupport : Apart noCompressionRenegotiationOtherwise noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesC2Result_or_noRediscoveryWithoutSupport : Apart givesC2Result noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesUuaaResult_or_noRediscoveryWithoutSupport : Apart givesUuaaResult noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ecsContent_or_noRediscoveryWithoutSupport : Apart ecsContent noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesDnsServers_or_noRediscoveryWithoutSupport : Apart givesDnsServers noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesRediscovery_or_noRediscoveryWithoutSupport : Apart givesRediscovery noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem restoresPcscf_or_noRediscoveryWithoutSupport : Apart restoresPcscf noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem retainsOnAlternativeSlice_or_noRediscoveryWithoutSupport : Apart retainsOnAlternativeSlice noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem givesN3qaiIe_or_noRediscoveryWithoutSupport : Apart givesN3qaiIe noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem maySignalSrtp_or_noRediscoveryWithoutSupport : Apart maySignalSrtp noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noSrtpOtherwise_or_noRediscoveryWithoutSupport : Apart noSrtpOtherwise noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem mayGiveL4s_or_noRediscoveryWithoutSupport : Apart mayGiveL4s noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noL4sOtherwise_or_noRediscoveryWithoutSupport : Apart noL4sOtherwise noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noPortContainerWithoutSupport_or_noRediscoveryWithoutSupport : Apart noPortContainerWithoutSupport noRediscoveryWithoutSupport := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def rediscoveryImpactSupported_with_noRediscoveryWithoutSupport : Agree rediscoveryImpactSupported noRediscoveryWithoutSupport := ⟨{ facts := [(triggersRediscovery, true), (impactIpv4Supported, false), (indicatedRediscovery, false)], deed := commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv4 address range", done := false }, by decide +kernel⟩
def noCapabilitiesWhileNotAllowed_with_noCapabilitiesWhileHeldBack : Agree noCapabilitiesWhileNotAllowed noCapabilitiesWhileHeldBack := ⟨{ facts := [(inNonAllowedService, true), (highPriority, false), (blockedBy t3396, true)], deed := initiates ueModificationProc, done := false }, by decide +kernel⟩

def furtherSessionScenario : List Event :=
  story 1000 "Fur1" (know [isNetwork] ++ lack [tpmicSet] ++ on buildsModificationCommand [] [commandHas "Port management information container" ""] ++ ends)
  ++ story 2000 "Fur2" (know [isNetwork] ++ lack [indicatedRediscovery] ++ on buildsModificationCommand [] [commandHas epcoIe "EAS rediscovery indication"] ++ ends)
  ++ story 3000 "Fur3" (know [isUe, blockedBy t3396] ++ lack [] ++ on capabilitiesToGive [] [initiates ueModificationProc] ++ ends)
  ++ story 4000 "Fur4" (know [isUe, blockedBy t3584] ++ lack [] ++ on capabilitiesToGive [] [initiates ueModificationProc] ++ ends)
  ++ story 5000 "Fur5" (know [isUe, blockedBy t3585] ++ lack [] ++ on capabilitiesToGive [] [initiates ueModificationProc] ++ ends)
  ++ story 6000 "Fur6" (know [isUe, blockedBy rejectionBackOff] ++ lack [] ++ on capabilitiesToGive [] [initiates ueModificationProc] ++ ends)

def furtherSessionSubject : Subject where
  title := "5GSM: what a modification does not carry without support, and what waits for a timer"
  members := [⟨noPortContainerWithoutSupport.watch⟩, ⟨noRediscoveryWithoutSupport.watch⟩, ⟨noCapabilitiesWhileHeldBack.watch⟩]
  scenario := furtherSessionScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
