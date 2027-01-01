import FiveG.Nas.Session.Congestion
import FiveG.Nas.Story

/-! The subjects of dNN based and S-NSSAI based congestion control, and the back-off after a rejection not due to congestion control (24.501 6.2.7, 6.2.8, 6.2.12). -/
namespace FiveG.Nas

def smCongestion1aScenario : List Event :=
  story 1000 "C0ar0x0" (know [isNetwork, dnnCriteria] ++ on meetsCongestion [startsDnnCongestion] ++ ends)
  ++   story 2000 "C0ar1x0" (know [isNetwork] ++ lack [dnnCriteria] ++ on meetsCongestion [] [startsDnnCongestion] ++ ends)
  ++   story 3000 "C0ar2x0" (know [isNetwork, noDnnGiven] ++ lack [emergencyRequest] ++ on checksCongestion [usesSelectedDnn] ++ ends)
  ++   story 3100 "C0ar2x1" (know [isNetwork, noSliceGiven] ++ lack [emergencyRequest] ++ on checksCongestion [usesSelectedSlice] ++ ends)
  ++   story 4000 "C0ar3x0" (know [isUe, backOffIs t3396] ++ lack [snpnMode, ladnDnn] ++ on getsSmBackOff [timerScope t3396 "per DNN"] ++ ends)
  ++   story 4100 "C0ar3x1" (know [isUe, backOffIs t3396, ladnDnn] ++ lack [snpnMode] ++ on getsSmBackOff [timerScope t3396 "the LADN DNN in the registered PLMN and its equivalent PLMNs"] ++ ends)
  ++   story 4200 "C0ar3x2" (know [isUe, backOffIs t3396, snpnMode] ++ lack [supportsCredentialsHolder, supportsEquivalentSnpns] ++ on getsSmBackOff [timerScope t3396 "per DNN and SNPN"] ++ ends)
  ++   story 4300 "C0ar3x3" (know [isUe, backOffIs t3396, snpnMode, supportsCredentialsHolder] ++ on getsSmBackOff [timerScope t3396 "per DNN, SNPN and selected entry or PLMN subscription"] ++ ends)
  ++   story 4400 "C0ar3x4" (know [isUe, backOffIs t3396, snpnMode, supportsEquivalentSnpns] ++ on getsSmBackOff [timerScope t3396 "per DNN, SNPN and selected entry or PLMN subscription"] ++ ends)
  ++   story 5000 "C0ar4x0" (know [isUe, backOffIs t3396, snpnMode, supportsEquivalentSnpns] ++ on getsSmBackOff [timerScope t3396 "all the equivalent SNPNs"] ++ ends)
  ++   story 5100 "C0ar4x1" (know [isUe, backOffIs t3396, snpnMode] ++ lack [supportsEquivalentSnpns] ++ on getsSmBackOff [timerScope t3396 "the registered SNPN"] ++ ends)
  ++   story 6000 "C0ar5x0" (know [isUe, startedHere] ++ on stopsLadnT3396 [stops t3396] ++ ends)
  ++   story 7000 "C0ar6x0" (know [isUe] ++ lack [startedHere] ++ on stopsLadnT3396 [] [stops t3396] ++ ends)
  ++   story 8000 "C0ar7x0" (know [isUe] ++ on (initiates establishmentProc) [memorizesProvided] ++ ends)
  ++   story 9000 "C0ar8x0" (know [isUe, backOffIs t3396, dnnProvided] ++ on getsSmBackOff [timerScope t3396 "the DNN given at the establishment"] ++ ends)
  ++   story 9100 "C0ar8x1" (know [isUe, backOffIs t3396] ++ lack [dnnProvided] ++ on getsSmBackOff [timerScope t3396 "no DNN"] ++ ends)
  ++   story 10000 "C0ar9x0" (know [isUe, backOffIs t3396, forEmergencyProcedure] ++ lack [dnnProvided] ++ on getsSmBackOff [] [starts t3396] ++ ends)

def smCongestion1aSubject : Subject where
  title := "5GSM: congestion control by DNN, part 1"
  members := [⟨mayStartDnnCongestion.watch⟩, ⟨noDnnCongestionWithoutCriteria.watch⟩, ⟨usesSelectedDnnAndSlice.watch⟩, ⟨t3396Basis.watch⟩, ⟨t3396InSnpn.watch⟩, ⟨stopsLadnT3396Started.watch⟩, ⟨keepsOtherLadnT3396.watch⟩, ⟨memorizesDnnAndSlice.watch⟩, ⟨t3396Association.watch⟩, ⟨noT3396ForEmergency.watch⟩]
  scenario := smCongestion1aScenario
  together := Or.inr (by decide +kernel)

def smCongestion1bScenario : List Event :=
  story 1000 "C0br0x0" (know [isUe, blockedBy t3396] ++ lack [snpnMode, emergencyRequest, highPriority, dataOffChange] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 1100 "C0br0x1" (know [isUe, blockedBy t3396, snpnMode] ++ lack [emergencyRequest, highPriority, dataOffChange] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++   story 2000 "C0br1x0" (know [isUe, hasMmContext, emergencyRequest, blockedBy t3396] ++ on wantsSm [emergencyEstablishment] ++ ends)
  ++   story 2100 "C0br1x1" (know [isUe, hasMmContext, emergencyRequest, blockedBy t3584] ++ on wantsSm [emergencyEstablishment] ++ ends)
  ++   story 2200 "C0br1x2" (know [isUe, hasMmContext, emergencyRequest, blockedBy rejectionBackOff] ++ on wantsSm [emergencyEstablishment] ++ ends)
  ++   story 3000 "C0br2x0" (know [isUe, smCauseIs 26] ++ on rejectedWithoutTimer [usesLocalBackOff "for the DNN"] ++ ends)

def smCongestion1bSubject : Subject where
  title := "5GSM: congestion control by DNN, part 2"
  members := [⟨blockedByT3396.watch⟩, ⟨emergencyDespiteNoDnnTimer.watch⟩, ⟨mayBackOffLocallyFor26.watch⟩]
  scenario := smCongestion1bScenario
  together := Or.inr (by decide +kernel)

def smCongestion2aScenario : List Event :=
  story 1000 "C1ar0x0" (know [isNetwork, sliceCriteria] ++ on meetsCongestion [startsSliceCongestion] ++ ends)
  ++   story 2000 "C1ar1x0" (know [isNetwork] ++ lack [sliceCriteria] ++ on meetsCongestion [] [startsSliceCongestion] ++ ends)
  ++   story 3000 "C1ar2x0" (know [isUe, backOffIs t3584, smCauseIs 67, aboSet] ++ on getsSmBackOff [timerScope t3584 "all PLMNs or all equivalent SNPNs"] ++ ends)
  ++   story 3100 "C1ar2x1" (know [isUe, backOffIs t3584] ++ lack [aboSet] ++ on getsSmBackOff [timerScope t3584 "the registered PLMN or SNPN"] ++ ends)
  ++   story 3200 "C1ar2x2" (know [isUe, backOffIs t3584] ++ lack [smCauseIs 67] ++ on getsSmBackOff [timerScope t3584 "the registered PLMN or SNPN"] ++ ends)
  ++   story 3300 "C1ar2x3" (know [isUe, backOffIs t3584, smCauseIs 67, aboSet, inVplmnOrUnsubscribed, sliceProvided] ++ on getsSmBackOff [timerScope t3584 "the mapped S-NSSAI and DNN of the PDU session"] ++ ends)
  ++   story 4000 "C1ar3x0" (know [isUe, backOffIs t3584] ++ lack [snpnMode] ++ on getsSmBackOff [timerScope t3584 "per S-NSSAI, DNN and PLMN"] ++ ends)
  ++   story 4100 "C1ar3x1" (know [isUe, backOffIs t3584, snpnMode] ++ lack [supportsCredentialsHolder, supportsEquivalentSnpns] ++ on getsSmBackOff [timerScope t3584 "per S-NSSAI, DNN and SNPN"] ++ ends)
  ++   story 4200 "C1ar3x2" (know [isUe, backOffIs t3584, snpnMode, supportsCredentialsHolder] ++ on getsSmBackOff [timerScope t3584 "per S-NSSAI, DNN, SNPN and selected entry or PLMN subscription"] ++ ends)
  ++   story 4300 "C1ar3x3" (know [isUe, backOffIs t3584, snpnMode, supportsEquivalentSnpns] ++ on getsSmBackOff [timerScope t3584 "per S-NSSAI, DNN, SNPN and selected entry or PLMN subscription"] ++ ends)
  ++   story 5000 "C1ar4x0" (know [isUe, backOffIs t3585, smCauseIs 69, aboSet] ++ on getsSmBackOff [timerScope t3585 "all PLMNs or all equivalent SNPNs"] ++ ends)
  ++   story 5100 "C1ar4x1" (know [isUe, backOffIs t3585] ++ lack [aboSet] ++ on getsSmBackOff [timerScope t3585 "the registered PLMN or SNPN"] ++ ends)
  ++   story 5200 "C1ar4x2" (know [isUe, backOffIs t3585] ++ lack [smCauseIs 69] ++ on getsSmBackOff [timerScope t3585 "the registered PLMN or SNPN"] ++ ends)
  ++   story 5300 "C1ar4x3" (know [isUe, backOffIs t3585, smCauseIs 69, aboSet, inVplmnOrUnsubscribed, sliceProvided] ++ on getsSmBackOff [timerScope t3585 "the mapped S-NSSAI of the PDU session"] ++ ends)
  ++   story 6000 "C1ar5x0" (know [isUe, backOffIs t3585, smCauseIs 69, catboSet] ++ on getsSmBackOff [timerScope t3585 "the current access type"] ++ ends)
  ++   story 6100 "C1ar5x1" (know [isUe, backOffIs t3585] ++ lack [catboSet] ++ on getsSmBackOff [timerScope t3585 "both access types", stopsOnOtherAccess] ++ ends)
  ++   story 6200 "C1ar5x2" (know [isUe, backOffIs t3585] ++ lack [smCauseIs 69] ++ on getsSmBackOff [timerScope t3585 "both access types", stopsOnOtherAccess] ++ ends)
  ++   story 7000 "C1ar6x0" (know [isUe, backOffIs t3585] ++ lack [snpnMode] ++ on getsSmBackOff [timerScope t3585 "per S-NSSAI and PLMN"] ++ ends)
  ++   story 7100 "C1ar6x1" (know [isUe, backOffIs t3585, snpnMode] ++ lack [supportsCredentialsHolder, supportsEquivalentSnpns] ++ on getsSmBackOff [timerScope t3585 "per S-NSSAI and SNPN"] ++ ends)
  ++   story 7200 "C1ar6x2" (know [isUe, backOffIs t3585, snpnMode, supportsCredentialsHolder] ++ on getsSmBackOff [timerScope t3585 "per S-NSSAI, SNPN and selected entry or PLMN subscription"] ++ ends)
  ++   story 7300 "C1ar6x3" (know [isUe, backOffIs t3585, snpnMode, supportsEquivalentSnpns] ++ on getsSmBackOff [timerScope t3585 "per S-NSSAI, SNPN and selected entry or PLMN subscription"] ++ ends)
  ++   story 8000 "C1ar7x0" (know [isUe, backOffIs t3584, atEstablishment] ++ on getsSmBackOff [timerScope t3584 "S-NSSAI: the one given at the establishment, or none"] ++ ends)
  ++   story 8100 "C1ar7x1" (know [isUe, backOffIs t3585, atEstablishment] ++ on getsSmBackOff [timerScope t3585 "S-NSSAI: the one given at the establishment, or none"] ++ ends)
  ++   story 9000 "C1ar8x0" (know [isUe, backOffIs t3584, atModificationOrRelease, dnnProvided] ++ on getsSmBackOff [timerScope t3584 "DNN: the one given at the establishment"] ++ ends)
  ++   story 9100 "C1ar8x1" (know [isUe, backOffIs t3584, atModificationOrRelease] ++ lack [dnnProvided] ++ on getsSmBackOff [timerScope t3584 "DNN: none"] ++ ends)
  ++   story 9200 "C1ar8x2" (know [isUe, backOffIs t3584, atModificationOrRelease] ++ lack [sliceProvided] ++ on getsSmBackOff [timerScope t3584 "S-NSSAI: none"] ++ ends)
  ++   story 9300 "C1ar8x3" (know [isUe, backOffIs t3584, atModificationOrRelease, establishedInS1] ++ on getsSmBackOff [timerScope t3584 "S-NSSAI: none"] ++ ends)
  ++   story 9400 "C1ar8x4" (know [isUe, backOffIs t3584, atModificationOrRelease, sliceProvided] ++ lack [establishedInS1] ++ on getsSmBackOff [timerScope t3584 "S-NSSAI: the one of the PDU session"] ++ ends)
  ++   story 10000 "C1ar9x0" (know [isUe, backOffIs t3585, atModificationOrRelease, sliceProvided] ++ lack [establishedInS1] ++ on getsSmBackOff [timerScope t3585 "S-NSSAI: the one of the PDU session"] ++ ends)
  ++   story 10100 "C1ar9x1" (know [isUe, backOffIs t3585, atModificationOrRelease] ++ lack [sliceProvided] ++ on getsSmBackOff [timerScope t3585 "S-NSSAI: none"] ++ ends)
  ++   story 10200 "C1ar9x2" (know [isUe, backOffIs t3585, atModificationOrRelease, establishedInS1] ++ on getsSmBackOff [timerScope t3585 "S-NSSAI: none"] ++ ends)

def smCongestion2aSubject : Subject where
  title := "5GSM: congestion control by S-NSSAI, part 1"
  members := [⟨mayStartSliceCongestion.watch⟩, ⟨noSliceCongestionWithoutCriteria.watch⟩, ⟨t3584Reach.watch⟩, ⟨t3584Basis.watch⟩, ⟨t3585Reach.watch⟩, ⟨t3585Access.watch⟩, ⟨t3585Basis.watch⟩, ⟨sliceTimerAtEstablishment.watch⟩, ⟨t3584AtModification.watch⟩, ⟨t3585AtModification.watch⟩]
  scenario := smCongestion2aScenario
  together := Or.inr (by decide +kernel)

def smCongestion2bScenario : List Event :=
  story 1000 "C1br0x0" (know [isUe, backOffIs t3584, forEmergencyProcedure, sliceProvided] ++ lack [dnnProvided] ++ on getsSmBackOff [] [starts t3584] ++ ends)
  ++   story 2000 "C1br1x0" (know [isUe, blockedBy t3584] ++ lack [emergencyRequest, highPriority, dataOffChange] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 3000 "C1br2x0" (know [isUe, allPlmnsTimer t3584, inHomePlmn, timerMatchesProvided] ++ lack [snpnMode, mappedProvided, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 3100 "C1br2x1" (know [isUe, allPlmnsTimer t3584, timerMatchesMapped] ++ lack [snpnMode, inHomePlmn, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 3200 "C1br2x2" (know [isUe, allPlmnsTimer t3584, inHomePlmn, mappedProvided, timerMatchesMapped] ++ lack [snpnMode, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 3300 "C1br2x3" (know [isUe, allPlmnsTimerNoSlice t3584, timerMatchesProvided] ++ lack [snpnMode, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 4000 "C1br3x0" (know [isUe, snpnMode, supportsEquivalentSnpns, allPlmnsTimer t3584, inSubscribedSnpn, timerMatchesProvided] ++ lack [highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++   story 4100 "C1br3x1" (know [isUe, snpnMode, supportsEquivalentSnpns, allPlmnsTimer t3584, timerMatchesMapped] ++ lack [inSubscribedSnpn, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++   story 4200 "C1br3x2" (know [isUe, snpnMode, supportsEquivalentSnpns, allPlmnsTimerNoSlice t3584, timerMatchesProvided] ++ lack [highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++   story 5000 "C1br4x0" (know [isUe, blockedBy t3585] ++ lack [highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++   story 6000 "C1br5x0" (know [isUe, allPlmnsTimer t3585, inHomePlmn, timerMatchesProvided] ++ lack [snpnMode, mappedProvided, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 6100 "C1br5x1" (know [isUe, allPlmnsTimer t3585, timerMatchesMapped] ++ lack [snpnMode, inHomePlmn, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 6200 "C1br5x2" (know [isUe, allPlmnsTimer t3585, inHomePlmn, mappedProvided, timerMatchesMapped] ++ lack [snpnMode, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 6300 "C1br5x3" (know [isUe, allPlmnsTimerNoSlice t3585, timerMatchesProvided] ++ lack [snpnMode, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc] ++ ends)
  ++   story 7000 "C1br6x0" (know [isUe, snpnMode, supportsEquivalentSnpns, allPlmnsTimer t3585, inSubscribedSnpn, timerMatchesProvided] ++ lack [highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++   story 7100 "C1br6x1" (know [isUe, snpnMode, supportsEquivalentSnpns, allPlmnsTimer t3585, timerMatchesMapped] ++ lack [inSubscribedSnpn, highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++   story 7200 "C1br6x2" (know [isUe, snpnMode, supportsEquivalentSnpns, allPlmnsTimerNoSlice t3585, timerMatchesProvided] ++ lack [highPriority, dataOffChange, emergencyRequest] ++ on wantsSm [] [initiates establishmentProc, initiates ueModificationProc] ++ ends)
  ++   story 8000 "C1br7x0" (know [isUe, smCauseIs 67] ++ on rejectedWithoutTimer [usesLocalBackOff "for the DNN and S-NSSAI"] ++ ends)
  ++   story 9000 "C1br8x0" (know [isUe, smCauseIs 69] ++ on rejectedWithoutTimer [usesLocalBackOff "for the S-NSSAI"] ++ ends)

def smCongestion2bSubject : Subject where
  title := "5GSM: congestion control by S-NSSAI, part 2"
  members := [⟨noT3584ForEmergency.watch⟩, ⟨blockedByT3584.watch⟩, ⟨blockedByT3584Everywhere.watch⟩, ⟨blockedByT3584InEquivalentSnpns.watch⟩, ⟨blockedByT3585.watch⟩, ⟨blockedByT3585Everywhere.watch⟩, ⟨blockedByT3585InEquivalentSnpns.watch⟩, ⟨mayBackOffLocallyFor67.watch⟩, ⟨mayBackOffLocallyFor69.watch⟩]
  scenario := smCongestion2bScenario
  together := Or.inr (by decide +kernel)

def smCongestion3aScenario : List Event :=
  story 1000 "C2ar0x0" (know [isNetwork] ++ lack [smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 68, smCauseIs 26, smCauseIs 67, smCauseIs 69] ++ on rejectsSm [includesBackOff] ++ ends)
  ++   story 2000 "C2ar1x0" (know [isNetwork, smCauseIs 28] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2100 "C2ar1x1" (know [isNetwork, smCauseIs 39] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2200 "C2ar1x2" (know [isNetwork, smCauseIs 46] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2300 "C2ar1x3" (know [isNetwork, smCauseIs 50] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2400 "C2ar1x4" (know [isNetwork, smCauseIs 51] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2500 "C2ar1x5" (know [isNetwork, smCauseIs 54] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2600 "C2ar1x6" (know [isNetwork, smCauseIs 57] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2700 "C2ar1x7" (know [isNetwork, smCauseIs 58] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2800 "C2ar1x8" (know [isNetwork, smCauseIs 61] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 2900 "C2ar1x9" (know [isNetwork, smCauseIs 68] ++ on rejectsSm [] [includesBackOff] ++ ends)
  ++   story 3000 "C2ar2x0" (know [isNetwork] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 54, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86] ++ on rejectsSm [includesReattempt] ++ ends)
  ++   story 4000 "C2ar3x0" (know [isNetwork, smCauseIs 26] ++ on rejectsSm [] [includesReattempt, forEquivalents] ++ ends)
  ++   story 4100 "C2ar3x1" (know [isNetwork, smCauseIs 28] ++ on rejectsSm [] [includesReattempt] ++ ends)
  ++   story 4200 "C2ar3x2" (know [isNetwork, smCauseIs 39] ++ on rejectsSm [] [includesReattempt] ++ ends)
  ++   story 4300 "C2ar3x3" (know [isNetwork, smCauseIs 46] ++ on rejectsSm [] [includesReattempt] ++ ends)
  ++   story 4400 "C2ar3x4" (know [isNetwork, smCauseIs 54] ++ on rejectsSm [] [includesReattempt] ++ ends)
  ++   story 4500 "C2ar3x5" (know [isNetwork, smCauseIs 67] ++ on rejectsSm [] [includesReattempt] ++ ends)
  ++   story 4600 "C2ar3x6" (know [isNetwork, smCauseIs 68] ++ on rejectsSm [] [includesReattempt] ++ ends)
  ++   story 4700 "C2ar3x7" (know [isNetwork, smCauseIs 69] ++ on rejectsSm [] [includesReattempt] ++ ends)
  ++   story 4800 "C2ar3x8" (know [isNetwork, smCauseIs 86] ++ on rejectsSm [] [includesReattempt] ++ ends)
  ++   story 5000 "C2ar4x0" (know [isNetwork] ++ lack [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 54, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86] ++ on rejectsSm [forEquivalents] ++ ends)
  ++   story 6000 "C2ar5x0" (know [isUe, backOffIs rejectionBackOff, reattemptAllowed] ++ lack [smCauseIs 27] ++ on getsSmBackOff [timerScope rejectionBackOff "N1 mode only, for the procedure and its PLMN, DNN and S-NSSAI"] ++ ends)
  ++   story 6100 "C2ar5x1" (know [isUe, backOffIs rejectionBackOff, reattemptAllowed, smCauseIs 27] ++ on getsSmBackOff [timerScope rejectionBackOff "N1 mode only, for the procedure and its PLMN and DNN"] ++ ends)
  ++   story 6200 "C2ar5x2" (know [isUe, backOffIs rejectionBackOff] ++ lack [reattemptAllowed] ++ on getsSmBackOff [timerScope rejectionBackOff "N1 mode and S1 mode, for the procedure and its PLMN and DNN"] ++ ends)
  ++   story 7000 "C2ar6x0" (know [isUe, backOffIs rejectionBackOff, atEstablishment, inHomePlmn] ++ lack [snpnMode, smCauseIs 27, mappedProvided] ++ on getsSmBackOff [timerScope rejectionBackOff "the DNN and S-NSSAI given at the establishment, or none"] ++ ends)
  ++   story 7100 "C2ar6x1" (know [isUe, backOffIs rejectionBackOff, atEstablishment] ++ lack [snpnMode, smCauseIs 27, inHomePlmn] ++ on getsSmBackOff [timerScope rejectionBackOff "the DNN and mapped S-NSSAI given at the establishment, or none"] ++ ends)
  ++   story 7200 "C2ar6x2" (know [isUe, backOffIs rejectionBackOff, atEstablishment, inHomePlmn, mappedProvided] ++ lack [snpnMode, smCauseIs 27] ++ on getsSmBackOff [timerScope rejectionBackOff "the DNN and mapped S-NSSAI given at the establishment, or none"] ++ ends)
  ++   story 7300 "C2ar6x3" (know [isUe, backOffIs rejectionBackOff, atEstablishment, smCauseIs 27] ++ lack [snpnMode] ++ on getsSmBackOff [timerScope rejectionBackOff "the DNN given at the establishment, or none"] ++ ends)
  ++   story 8000 "C2ar7x0" (know [isUe, backOffIs rejectionBackOff, atModification] ++ lack [snpnMode] ++ on getsSmBackOff [timerScope rejectionBackOff "DNN: the one given at the establishment, or none"] ++ ends)
  ++   story 8100 "C2ar7x1" (know [isUe, backOffIs rejectionBackOff, atModification, sliceProvided, inHomePlmn] ++ lack [snpnMode, mappedProvided] ++ on getsSmBackOff [timerScope rejectionBackOff "S-NSSAI: the one of the PDU session"] ++ ends)
  ++   story 8200 "C2ar7x2" (know [isUe, backOffIs rejectionBackOff, atModification, sliceProvided] ++ lack [snpnMode, inHomePlmn] ++ on getsSmBackOff [timerScope rejectionBackOff "S-NSSAI: the mapped one of the PDU session"] ++ ends)
  ++   story 8300 "C2ar7x3" (know [isUe, backOffIs rejectionBackOff, atModification, sliceProvided, inHomePlmn, mappedProvided] ++ lack [snpnMode] ++ on getsSmBackOff [timerScope rejectionBackOff "S-NSSAI: the mapped one of the PDU session"] ++ ends)
  ++   story 8400 "C2ar7x4" (know [isUe, backOffIs rejectionBackOff, atModification] ++ lack [snpnMode, sliceProvided] ++ on getsSmBackOff [timerScope rejectionBackOff "S-NSSAI: none"] ++ ends)
  ++   story 9000 "C2ar8x0" (know [isUe, backOffIs rejectionBackOff, forEmergencyProcedure] ++ lack [dnnProvided, sliceProvided] ++ on getsSmBackOff [] [starts rejectionBackOff] ++ ends)
  ++   story 9100 "C2ar8x1" (know [isUe, backOffIs rejectionBackOff, forEmergencyProcedure, smCauseIs 27] ++ lack [dnnProvided] ++ on getsSmBackOff [] [starts rejectionBackOff] ++ ends)
  ++   story 10000 "C2ar9x0" (know [isUe, hasMmContext, blockedBy rejectionBackOff, highPriority] ++ on wantsSm [startsSm] ++ ends)

def smCongestion3aSubject : Subject where
  title := "5GSM: back-off after a rejection not due to congestion, part 1"
  members := [⟨mayGiveSmBackOff.watch⟩, ⟨noBackOffForSomeCauses.watch⟩, ⟨mayGiveReattempt.watch⟩, ⟨noReattemptForSomeCauses.watch⟩, ⟨mayBackOffForEquivalents.watch⟩, ⟨backOffReach.watch⟩, ⟨backOffAtEstablishment.watch⟩, ⟨backOffAtModification.watch⟩, ⟨noBackOffForEmergency.watch⟩, ⟨highPriorityDespiteBackOff.watch⟩]
  scenario := smCongestion3aScenario
  together := Or.inr (by decide +kernel)

def smCongestion3bScenario : List Event :=
  story 1000 "C2br0x0" (know [isUe, backOffIs rejectionBackOff, snpnMode] ++ on getsSmBackOff [] [usesRatc] ++ ends)
  ++   story 2000 "C2br1x0" (know [isUe, smCauseIs 29] ++ on rejectedWithoutTimer [usesLocalBackOff "for the procedure rejected and the DNN"] ++ ends)
  ++   story 2100 "C2br1x1" (know [isUe, smCauseIs 31] ++ on rejectedWithoutTimer [usesLocalBackOff "for the procedure rejected and the DNN"] ++ ends)
  ++   story 2200 "C2br1x2" (know [isUe, smCauseIs 38] ++ on rejectedWithoutTimer [usesLocalBackOff "for the procedure rejected and the DNN"] ++ ends)

def smCongestion3bSubject : Subject where
  title := "5GSM: back-off after a rejection not due to congestion, part 2"
  members := [⟨noRatcInSnpn.watch⟩, ⟨mayBackOffLocallyAfterFailure.watch⟩]
  scenario := smCongestion3bScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
