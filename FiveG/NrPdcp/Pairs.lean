import FiveG.NrPdcp.Subjects

/-! Pairs of NR PDCP rules that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.NrPdcp

theorem allLinksDeactivated_or_duplicationUnchanged : Apart allLinksDeactivated duplicationUnchanged := ⟨fun x h k => by simp_all⟩
theorem allLinksDeactivated_or_linksActivated : Apart allLinksDeactivated linksActivated := ⟨fun x h k => by simp_all⟩
theorem allLinksDeactivated_or_srbDuplicates : Apart allLinksDeactivated srbDuplicates := ⟨fun x h k => by simp_all⟩
def allLinksDeactivated_with_drbActivated : Agree allLinksDeactivated drbActivated := ⟨{ srb := false, established := false, asked := some true, forLinks := some false, links := [], primary := 0, before := true, active := [1], after_ := true, activeAfter := [] }, by decide +kernel⟩
def allLinksDeactivated_with_drbDeactivated : Agree allLinksDeactivated drbDeactivated := ⟨{ srb := false, established := false, asked := some false, forLinks := some false, links := [], primary := 0, before := true, active := [], after_ := false, activeAfter := [] }, by decide +kernel⟩
theorem amDrbTriggersStatus_or_amMrbTriggersStatus : Apart amDrbTriggersStatus amMrbTriggersStatus := ⟨fun x h k => by simp_all⟩
theorem amDrbTriggersStatus_or_sidelinkTriggersStatus : Apart amDrbTriggersStatus sidelinkTriggersStatus := ⟨fun x h k => by simp_all⟩
theorem amDrbTriggersStatus_or_statusOnlyWhenTriggered : Apart amDrbTriggersStatus statusOnlyWhenTriggered := ⟨fun x h k => by simp_all [StatusTrigger.asked]⟩
theorem amDrbTriggersStatus_or_umDrbTriggersStatus : Apart amDrbTriggersStatus umDrbTriggersStatus := ⟨fun x h k => by simp_all⟩
theorem amMrbLinks_or_dapsLinks : Apart amMrbLinks dapsLinks := ⟨fun x h k => by simp_all⟩
theorem amMrbLinks_or_duplicationLinks : Apart amMrbLinks duplicationLinks := ⟨fun x h k => by simp_all⟩
theorem amMrbLinks_or_ehcOnlyForData : Apart amMrbLinks ehcOnlyForData := ⟨fun x h k => by simp_all⟩
theorem amMrbLinks_or_indirectN3cLinks : Apart amMrbLinks indirectN3cLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem amMrbLinks_or_indirectSrapLinks : Apart amMrbLinks indirectSrapLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem amMrbLinks_or_mayUseUdc : Apart amMrbLinks mayUseUdc := ⟨fun x h k => by simp_all⟩
theorem amMrbLinks_or_n3cForAll : Apart amMrbLinks n3cForAll := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem amMrbLinks_or_otherLinks : Apart amMrbLinks otherLinks := ⟨fun x h k => by simp_all⟩
theorem amMrbLinks_or_relayHasSrap : Apart amMrbLinks relayHasSrap := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem amMrbLinks_or_rohcOnlyForData : Apart amMrbLinks rohcOnlyForData := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem amMrbLinks_or_shortSnForSrbs : Apart amMrbLinks shortSnForSrbs := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem amMrbLinks_or_splitBearerLinks : Apart amMrbLinks splitBearerLinks := ⟨fun x h k => by simp_all⟩
theorem amMrbLinks_or_umMrbLinks : Apart amMrbLinks umMrbLinks := ⟨fun x h k => by simp_all⟩
def amMrbLinks_with_ehcCidLengths : Agree amMrbLinks ehcCidLengths := ⟨{ bearer := .mrb, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def amMrbLinks_with_mayUseEhc : Agree amMrbLinks mayUseEhc := ⟨{ bearer := .mrb, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def amMrbLinks_with_mayUseRohc : Agree amMrbLinks mayUseRohc := ⟨{ bearer := .mrb, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
theorem amMrbTriggersStatus_or_sidelinkTriggersStatus : Apart amMrbTriggersStatus sidelinkTriggersStatus := ⟨fun x h k => by simp_all⟩
theorem amMrbTriggersStatus_or_statusOnlyWhenTriggered : Apart amMrbTriggersStatus statusOnlyWhenTriggered := ⟨fun x h k => by simp_all [StatusTrigger.asked]⟩
theorem amMrbTriggersStatus_or_umDrbTriggersStatus : Apart amMrbTriggersStatus umDrbTriggersStatus := ⟨fun x h k => by simp_all⟩
def askedDiscardIsNotSent_with_confirmedIsNotSentAgain : Agree askedDiscardIsNotSent confirmedIsNotSentAgain := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def askedDiscardIsNotSent_with_deliveredIsNotSentAgain : Agree askedDiscardIsNotSent deliveredIsNotSentAgain := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def askedDiscardIsNotSent_with_discardedIsNotSent : Agree askedDiscardIsNotSent discardedIsNotSent := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def askedDiscardIsNotSent_with_recoverySendsSamePdu : Agree askedDiscardIsNotSent recoverySendsSamePdu := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def askedDiscardIsNotSent_with_resetIsNotSent : Agree askedDiscardIsNotSent resetIsNotSent := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def askedDiscardIsNotSent_with_resubmitsInOrder : Agree askedDiscardIsNotSent resubmitsInOrder := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def askedDiscardIsNotSent_with_resubmitsOnlyWhatIsDue : Agree askedDiscardIsNotSent resubmitsOnlyWhatIsDue := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def askedDiscardIsNotSent_with_resubmittedKeepsCount : Agree askedDiscardIsNotSent resubmittedKeepsCount := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
theorem associatesTxNext_or_incrementsTxNext : Apart associatesTxNext incrementsTxNext := ⟨fun x h k => by simp_all⟩
theorem bitmapOnlyWhenMissing_or_bitmapReachesLastReceived : Apart bitmapOnlyWhenMissing bitmapReachesLastReceived := ⟨fun x h k => by grind⟩
theorem bitmapOnlyWhenMissing_or_bitmapSaysMissing : Apart bitmapOnlyWhenMissing bitmapSaysMissing := ⟨fun x h k => by grind⟩
theorem bitmapOnlyWhenMissing_or_bitmapSaysReceived : Apart bitmapOnlyWhenMissing bitmapSaysReceived := ⟨fun x h k => by grind⟩
theorem bufferFilledWithZeros_or_bufferIsFifo : Apart bufferFilledWithZeros bufferIsFifo := ⟨fun x h k => by simp_all⟩
theorem bufferFilledWithZeros_or_bufferPrefilled : Apart bufferFilledWithZeros bufferPrefilled := ⟨fun x h k => by simp_all⟩
theorem bufferFilledWithZeros_or_bufferResetToZeros : Apart bufferFilledWithZeros bufferResetToZeros := ⟨fun x h k => by simp_all⟩
theorem bufferIsFifo_or_bufferPrefilled : Apart bufferIsFifo bufferPrefilled := ⟨fun x h k => by simp_all⟩
theorem bufferIsFifo_or_bufferResetToZeros : Apart bufferIsFifo bufferResetToZeros := ⟨fun x h k => by simp_all⟩
theorem bufferPrefilled_or_bufferResetToZeros : Apart bufferPrefilled bufferResetToZeros := ⟨fun x h k => by simp_all⟩
theorem cipheringApplied_or_controlNotCiphered : Apart cipheringApplied controlNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem cipheringApplied_or_controlNotProtected : Apart cipheringApplied controlNotProtected := ⟨fun x h k => by simp_all⟩
theorem cipheringApplied_or_integrityApplied : Apart cipheringApplied integrityApplied := ⟨fun x h k => by simp_all⟩
theorem cipheringApplied_or_notAppliedWhenInactive : Apart cipheringApplied notAppliedWhenInactive := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem cipheringApplied_or_protectsHeaderAndData : Apart cipheringApplied protectsHeaderAndData := ⟨fun x h k => by simp_all⟩
theorem cipheringApplied_or_securityCommandNotCiphered : Apart cipheringApplied securityCommandNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem cipheringApplied_or_sidelinkSrb0NotCiphered : Apart cipheringApplied sidelinkSrb0NotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem cipheringApplied_or_sidelinkSrb0NotProtected : Apart cipheringApplied sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem cipheringApplied_or_someBearersNotCiphered : Apart cipheringApplied someBearersNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem cipheringApplied_or_someBearersNotProtected : Apart cipheringApplied someBearersNotProtected := ⟨fun x h k => by simp_all⟩
theorem cipheringApplied_or_uuIntegrityKeys : Apart cipheringApplied uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
def cipheringApplied_with_sidelinkBearerInput : Agree cipheringApplied sidelinkBearerInput := ⟨{ config := { bearer := .slDrb }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 1, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
def cipheringApplied_with_sidelinkDirection : Agree cipheringApplied sidelinkDirection := ⟨{ config := { bearer := .slSrb1 }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 1, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
def cipheringApplied_with_sidelinkKeys : Agree cipheringApplied sidelinkKeys := ⟨{ config := { bearer := .slDrb }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 1, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
def cipheringApplied_with_u2uBearerInput : Agree cipheringApplied u2uBearerInput := ⟨{ config := { bearer := .slDrb, relay := .u2u }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 0, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
theorem ciphersData_or_controlNotCiphered : Apart ciphersData controlNotCiphered := ⟨fun x h k => by simp_all⟩
theorem ciphersData_or_controlNotProtected : Apart ciphersData controlNotProtected := ⟨fun x h k => by simp_all⟩
theorem ciphersData_or_integrityApplied : Apart ciphersData integrityApplied := ⟨fun x h k => by simp_all⟩
theorem ciphersData_or_notAppliedWhenInactive : Apart ciphersData notAppliedWhenInactive := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem ciphersData_or_protectsHeaderAndData : Apart ciphersData protectsHeaderAndData := ⟨fun x h k => by simp_all⟩
theorem ciphersData_or_securityCommandNotCiphered : Apart ciphersData securityCommandNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem ciphersData_or_sidelinkSrb0NotCiphered : Apart ciphersData sidelinkSrb0NotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem ciphersData_or_sidelinkSrb0NotProtected : Apart ciphersData sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem ciphersData_or_someBearersNotCiphered : Apart ciphersData someBearersNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem ciphersData_or_someBearersNotProtected : Apart ciphersData someBearersNotProtected := ⟨fun x h k => by simp_all⟩
theorem ciphersData_or_uuIntegrityKeys : Apart ciphersData uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
def ciphersData_with_sidelinkBearerInput : Agree ciphersData sidelinkBearerInput := ⟨{ config := { bearer := .slDrb }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 1, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
def ciphersData_with_sidelinkDirection : Agree ciphersData sidelinkDirection := ⟨{ config := { bearer := .slSrb1 }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 1, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
def ciphersData_with_sidelinkKeys : Agree ciphersData sidelinkKeys := ⟨{ config := { bearer := .slDrb }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 1, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
def ciphersData_with_u2uBearerInput : Agree ciphersData u2uBearerInput := ⟨{ config := { bearer := .slDrb, relay := .u2u }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 0, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
theorem compressedAfterFeedback_or_fullHeaderPacket : Apart compressedAfterFeedback fullHeaderPacket := ⟨fun x h k => by simp_all⟩
theorem compressedAfterFeedback_or_fullHeaderUntilFeedback : Apart compressedAfterFeedback fullHeaderUntilFeedback := ⟨fun x h k => by simp_all⟩
theorem compressedAfterFeedback_or_zeroCidIsUncompressed : Apart compressedAfterFeedback zeroCidIsUncompressed := ⟨fun x h k => by simp_all⟩
theorem compressedHeaderPacket_or_fullHeaderPacket : Apart compressedHeaderPacket fullHeaderPacket := ⟨fun x h k => by simp_all⟩
theorem compressedHeaderPacket_or_fullHeaderUntilFeedback : Apart compressedHeaderPacket fullHeaderUntilFeedback := ⟨fun x h k => by simp_all⟩
theorem compressedHeaderPacket_or_zeroCidIsUncompressed : Apart compressedHeaderPacket zeroCidIsUncompressed := ⟨fun x h k => by simp_all⟩
theorem compressesForCell_or_decompressesForCell : Apart compressesForCell decompressesForCell := ⟨fun x h k => by simp_all⟩
theorem confirmedDiscardsDuplicates_or_confirmerNotTold : Apart confirmedDiscardsDuplicates confirmerNotTold := ⟨fun x h k => by simp_all⟩
theorem confirmedDiscardsDuplicates_or_deactivatedLinksDiscard : Apart confirmedDiscardsDuplicates deactivatedLinksDiscard := ⟨fun x h k => by simp_all⟩
theorem confirmedDiscardsDuplicates_or_deactivationDiscardsOthers : Apart confirmedDiscardsDuplicates deactivationDiscardsOthers := ⟨fun x h k => by simp_all⟩
theorem confirmedDiscardsDuplicates_or_deactivationDiscardsSecondary : Apart confirmedDiscardsDuplicates deactivationDiscardsSecondary := ⟨fun x h k => by simp_all⟩
theorem confirmedDiscardsDuplicates_or_noOtherDiscardsDuplicates : Apart confirmedDiscardsDuplicates noOtherDiscardsDuplicates := ⟨fun x h k => by simp_all⟩
def confirmedIsNotSentAgain_with_deliveredIsNotSentAgain : Agree confirmedIsNotSentAgain deliveredIsNotSentAgain := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def confirmedIsNotSentAgain_with_discardedIsNotSent : Agree confirmedIsNotSentAgain discardedIsNotSent := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def confirmedIsNotSentAgain_with_recoverySendsSamePdu : Agree confirmedIsNotSentAgain recoverySendsSamePdu := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def confirmedIsNotSentAgain_with_resetIsNotSent : Agree confirmedIsNotSentAgain resetIsNotSent := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def confirmedIsNotSentAgain_with_resubmitsInOrder : Agree confirmedIsNotSentAgain resubmitsInOrder := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def confirmedIsNotSentAgain_with_resubmitsOnlyWhatIsDue : Agree confirmedIsNotSentAgain resubmitsOnlyWhatIsDue := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def confirmedIsNotSentAgain_with_resubmittedKeepsCount : Agree confirmedIsNotSentAgain resubmittedKeepsCount := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
theorem confirmerNotTold_or_deactivatedLinksDiscard : Apart confirmerNotTold deactivatedLinksDiscard := ⟨fun x h k => by simp_all⟩
theorem confirmerNotTold_or_deactivationDiscardsOthers : Apart confirmerNotTold deactivationDiscardsOthers := ⟨fun x h k => by simp_all⟩
theorem confirmerNotTold_or_deactivationDiscardsSecondary : Apart confirmerNotTold deactivationDiscardsSecondary := ⟨fun x h k => by simp_all⟩
theorem confirmerNotTold_or_noOtherDiscardsDuplicates : Apart confirmerNotTold noOtherDiscardsDuplicates := ⟨fun x h k => by simp_all⟩
theorem continuedVariables_or_rxDelivAsConfigured : Apart continuedVariables rxDelivAsConfigured := ⟨fun x h k => by simp_all [InitialCount.continued, PdcpConfig.startsFromFirst, PdcpConfig.mrbFromFirst, PdcpConfig.sidelinkFromFirst, BearerKind.isSrb, BearerKind.isSidelink]⟩
theorem continuedVariables_or_rxDelivFromZero : Apart continuedVariables rxDelivFromZero := ⟨fun x h k => by simp_all⟩
theorem continuedVariables_or_rxNextFromZero : Apart continuedVariables rxNextFromZero := ⟨fun x h k => by simp_all⟩
theorem continuedVariables_or_txNextFromZero : Apart continuedVariables txNextFromZero := ⟨fun x h k => by simp_all⟩
def continuedVariables_with_rxDelivFromFirstPdu : Agree continuedVariables rxDelivFromFirstPdu := ⟨{ config := { bearer := .slSrb4, continuation := some { txNext := 0, rxNext := 0, rxDeliv := 0, rxReord := 0 } }, v := .rxDeliv, bits := 12, first := some 1024, value := 0 }, by decide +kernel⟩
def continuedVariables_with_rxNextFromFirstPdu : Agree continuedVariables rxNextFromFirstPdu := ⟨{ config := { bearer := .slSrb4, continuation := some { txNext := 0, rxNext := 0, rxDeliv := 0, rxReord := 0 } }, v := .rxNext, bits := 12, first := some 4095, value := 0 }, by decide +kernel⟩
theorem controlNotCiphered_or_controlNotProtected : Apart controlNotCiphered controlNotProtected := ⟨fun x h k => by simp_all⟩
theorem controlNotCiphered_or_integrityApplied : Apart controlNotCiphered integrityApplied := ⟨fun x h k => by simp_all⟩
theorem controlNotCiphered_or_protectsHeaderAndData : Apart controlNotCiphered protectsHeaderAndData := ⟨fun x h k => by simp_all⟩
theorem controlNotCiphered_or_sidelinkBearerInput : Apart controlNotCiphered sidelinkBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_sidelinkDirection : Apart controlNotCiphered sidelinkDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_sidelinkKeys : Apart controlNotCiphered sidelinkKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_sidelinkSrb0NotProtected : Apart controlNotCiphered sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem controlNotCiphered_or_someBearersNotProtected : Apart controlNotCiphered someBearersNotProtected := ⟨fun x h k => by simp_all⟩
theorem controlNotCiphered_or_u2uBearerInput : Apart controlNotCiphered u2uBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_usesConfiguredAlgorithm : Apart controlNotCiphered usesConfiguredAlgorithm := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_usesCount : Apart controlNotCiphered usesCount := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_uuBearerInput : Apart controlNotCiphered uuBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_uuCipheringKeys : Apart controlNotCiphered uuCipheringKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_uuDirection : Apart controlNotCiphered uuDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotCiphered_or_uuIntegrityKeys : Apart controlNotCiphered uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
def controlNotCiphered_with_notAppliedWhenInactive : Agree controlNotCiphered notAppliedWhenInactive := ⟨{ config := { bearer := .drb }, step := .ciphering, sending := true, configured := none, active := true, control := true, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
def controlNotCiphered_with_securityCommandNotCiphered : Agree controlNotCiphered securityCommandNotCiphered := ⟨{ config := { bearer := .slDrb }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := true, command := true, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
def controlNotCiphered_with_sidelinkSrb0NotCiphered : Agree controlNotCiphered sidelinkSrb0NotCiphered := ⟨{ config := { bearer := .slSrb0 }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := true, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
def controlNotCiphered_with_someBearersNotCiphered : Agree controlNotCiphered someBearersNotCiphered := ⟨{ config := { bearer := .mrb }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := true, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
theorem controlNotProtected_or_integrityApplied : Apart controlNotProtected integrityApplied := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_protectsHeaderAndData : Apart controlNotProtected protectsHeaderAndData := ⟨fun x h k => by simp_all⟩
theorem controlNotProtected_or_securityCommandNotCiphered : Apart controlNotProtected securityCommandNotCiphered := ⟨fun x h k => by simp_all⟩
theorem controlNotProtected_or_sidelinkBearerInput : Apart controlNotProtected sidelinkBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_sidelinkDirection : Apart controlNotProtected sidelinkDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_sidelinkKeys : Apart controlNotProtected sidelinkKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_sidelinkSrb0NotCiphered : Apart controlNotProtected sidelinkSrb0NotCiphered := ⟨fun x h k => by simp_all⟩
theorem controlNotProtected_or_someBearersNotCiphered : Apart controlNotProtected someBearersNotCiphered := ⟨fun x h k => by simp_all⟩
theorem controlNotProtected_or_u2uBearerInput : Apart controlNotProtected u2uBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_usesConfiguredAlgorithm : Apart controlNotProtected usesConfiguredAlgorithm := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_usesCount : Apart controlNotProtected usesCount := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_uuBearerInput : Apart controlNotProtected uuBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_uuCipheringKeys : Apart controlNotProtected uuCipheringKeys := ⟨fun x h k => by simp_all⟩
theorem controlNotProtected_or_uuDirection : Apart controlNotProtected uuDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem controlNotProtected_or_uuIntegrityKeys : Apart controlNotProtected uuIntegrityKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
def controlNotProtected_with_notAppliedWhenInactive : Agree controlNotProtected notAppliedWhenInactive := ⟨{ config := { bearer := .drb }, step := .integrity, sending := true, configured := none, active := true, control := true, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 4, rekeyed := false, use := none }, by decide +kernel⟩
def controlNotProtected_with_sidelinkSrb0NotProtected : Agree controlNotProtected sidelinkSrb0NotProtected := ⟨{ config := { bearer := .slSrb0 }, step := .integrity, control := true, command := false, configured := some ⟨1, 1⟩, use := none }, by decide +kernel⟩
def controlNotProtected_with_someBearersNotProtected : Agree controlNotProtected someBearersNotProtected := ⟨{ config := { bearer := .mrb }, step := .integrity, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := true, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 4, rekeyed := false, use := none }, by decide +kernel⟩
theorem controlPduSize_or_sduSize : Apart controlPduSize sduSize := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_dapsSource : Apart controlToPrimary dapsSource := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_dapsSourceControl : Apart controlToPrimary dapsSourceControl := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_dapsTarget : Apart controlToPrimary dapsTarget := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_dapsTargetControl : Apart controlToPrimary dapsTargetControl := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_duplicates : Apart controlToPrimary duplicates := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_multiPathControlToPrimary : Apart controlToPrimary multiPathControlToPrimary := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_multiPathDuplicates : Apart controlToPrimary multiPathDuplicates := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_multiPathPrimary : Apart controlToPrimary multiPathPrimary := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_multiPathSplits : Apart controlToPrimary multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_sidelinkControlToOne : Apart controlToPrimary sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_sidelinkDuplicates : Apart controlToPrimary sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_splits : Apart controlToPrimary splits := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_toPrimary : Apart controlToPrimary toPrimary := ⟨fun x h k => by simp_all⟩
theorem controlToPrimary_or_toTheOnlyOne : Apart controlToPrimary toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem criticalHasControlPdus_or_firstThresholdHasControlPdus : Apart criticalHasControlPdus firstThresholdHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasControlPdus_or_firstThresholdHasRetransmissions : Apart criticalHasControlPdus firstThresholdHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasControlPdus_or_laterThresholdsHaveNeither : Apart criticalHasControlPdus laterThresholdsHaveNeither := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasControlPdus_or_thresholdHasNoOther : Apart criticalHasControlPdus thresholdHasNoOther := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasControlPdus_or_thresholdHasUnsent : Apart criticalHasControlPdus thresholdHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasControlPdus_or_volumeHasControlPdus : Apart criticalHasControlPdus volumeHasControlPdus := ⟨fun x h k => by simp_all⟩
theorem criticalHasControlPdus_or_volumeHasNothingElse : Apart criticalHasControlPdus volumeHasNothingElse := ⟨fun x h k => by simp_all⟩
theorem criticalHasControlPdus_or_volumeHasRetransmissions : Apart criticalHasControlPdus volumeHasRetransmissions := ⟨fun x h k => by simp_all⟩
theorem criticalHasControlPdus_or_volumeHasUnsent : Apart criticalHasControlPdus volumeHasUnsent := ⟨fun x h k => by simp_all⟩
theorem criticalHasNothingElse_or_firstThresholdHasControlPdus : Apart criticalHasNothingElse firstThresholdHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasNothingElse_or_firstThresholdHasRetransmissions : Apart criticalHasNothingElse firstThresholdHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasNothingElse_or_laterThresholdsHaveNeither : Apart criticalHasNothingElse laterThresholdsHaveNeither := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasNothingElse_or_thresholdHasNoOther : Apart criticalHasNothingElse thresholdHasNoOther := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasNothingElse_or_thresholdHasUnsent : Apart criticalHasNothingElse thresholdHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasNothingElse_or_volumeHasControlPdus : Apart criticalHasNothingElse volumeHasControlPdus := ⟨fun x h k => by simp_all⟩
theorem criticalHasNothingElse_or_volumeHasNothingElse : Apart criticalHasNothingElse volumeHasNothingElse := ⟨fun x h k => by simp_all⟩
theorem criticalHasNothingElse_or_volumeHasRetransmissions : Apart criticalHasNothingElse volumeHasRetransmissions := ⟨fun x h k => by simp_all⟩
theorem criticalHasNothingElse_or_volumeHasUnsent : Apart criticalHasNothingElse volumeHasUnsent := ⟨fun x h k => by simp_all⟩
theorem criticalHasRetransmissions_or_firstThresholdHasControlPdus : Apart criticalHasRetransmissions firstThresholdHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasRetransmissions_or_firstThresholdHasRetransmissions : Apart criticalHasRetransmissions firstThresholdHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasRetransmissions_or_laterThresholdsHaveNeither : Apart criticalHasRetransmissions laterThresholdsHaveNeither := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasRetransmissions_or_thresholdHasNoOther : Apart criticalHasRetransmissions thresholdHasNoOther := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasRetransmissions_or_thresholdHasUnsent : Apart criticalHasRetransmissions thresholdHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasRetransmissions_or_volumeHasControlPdus : Apart criticalHasRetransmissions volumeHasControlPdus := ⟨fun x h k => by simp_all⟩
theorem criticalHasRetransmissions_or_volumeHasNothingElse : Apart criticalHasRetransmissions volumeHasNothingElse := ⟨fun x h k => by simp_all⟩
theorem criticalHasRetransmissions_or_volumeHasRetransmissions : Apart criticalHasRetransmissions volumeHasRetransmissions := ⟨fun x h k => by simp_all⟩
theorem criticalHasRetransmissions_or_volumeHasUnsent : Apart criticalHasRetransmissions volumeHasUnsent := ⟨fun x h k => by simp_all⟩
theorem criticalHasUnsent_or_firstThresholdHasControlPdus : Apart criticalHasUnsent firstThresholdHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasUnsent_or_firstThresholdHasRetransmissions : Apart criticalHasUnsent firstThresholdHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasUnsent_or_laterThresholdsHaveNeither : Apart criticalHasUnsent laterThresholdsHaveNeither := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasUnsent_or_thresholdHasNoOther : Apart criticalHasUnsent thresholdHasNoOther := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasUnsent_or_thresholdHasUnsent : Apart criticalHasUnsent thresholdHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem criticalHasUnsent_or_volumeHasControlPdus : Apart criticalHasUnsent volumeHasControlPdus := ⟨fun x h k => by simp_all⟩
theorem criticalHasUnsent_or_volumeHasNothingElse : Apart criticalHasUnsent volumeHasNothingElse := ⟨fun x h k => by simp_all⟩
theorem criticalHasUnsent_or_volumeHasRetransmissions : Apart criticalHasUnsent volumeHasRetransmissions := ⟨fun x h k => by simp_all⟩
theorem criticalHasUnsent_or_volumeHasUnsent : Apart criticalHasUnsent volumeHasUnsent := ⟨fun x h k => by simp_all⟩
theorem dapsConfigurationAdds_or_dapsReleaseRemoves : Apart dapsConfigurationAdds dapsReleaseRemoves := ⟨fun x h k => by simp_all⟩
theorem dapsHasTwoSets_or_dapsReleaseRemoves : Apart dapsHasTwoSets dapsReleaseRemoves := ⟨fun x h k => by simp_all⟩
theorem dapsLinks_or_discardTimersOnlyForDrbs : Apart dapsLinks discardTimersOnlyForDrbs := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem dapsLinks_or_ehcOnlyForData : Apart dapsLinks ehcOnlyForData := ⟨fun x h k => by simp_all⟩
theorem dapsLinks_or_indirectN3cLinks : Apart dapsLinks indirectN3cLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem dapsLinks_or_indirectSrapLinks : Apart dapsLinks indirectSrapLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem dapsLinks_or_n3cForAll : Apart dapsLinks n3cForAll := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem dapsLinks_or_otherLinks : Apart dapsLinks otherLinks := ⟨fun x h k => by simp_all⟩
theorem dapsLinks_or_relayHasSrap : Apart dapsLinks relayHasSrap := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem dapsLinks_or_rohcOnlyForData : Apart dapsLinks rohcOnlyForData := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem dapsLinks_or_shortSnForSrbs : Apart dapsLinks shortSnForSrbs := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem dapsLinks_or_udcOnlyForDrb : Apart dapsLinks udcOnlyForDrb := ⟨fun x h k => by simp_all⟩
theorem dapsLinks_or_umMrbLinks : Apart dapsLinks umMrbLinks := ⟨fun x h k => by simp_all⟩
def dapsLinks_with_duplicationLinks : Agree dapsLinks duplicationLinks := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := true }], duplication := true, daps := true }, by decide +kernel⟩
def dapsLinks_with_ehcCidLengths : Agree dapsLinks ehcCidLengths := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := true }], discardTimer := true, ehcSend := true, daps := true }, by decide +kernel⟩
def dapsLinks_with_mayUseEhc : Agree dapsLinks mayUseEhc := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := true }], discardTimer := true, ehcSend := true, daps := true }, by decide +kernel⟩
def dapsLinks_with_mayUseRohc : Agree dapsLinks mayUseRohc := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := true }], discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] }, daps := true }, by decide +kernel⟩
def dapsLinks_with_mayUseUdc : Agree dapsLinks mayUseUdc := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := true }], discardTimer := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none }, daps := true }, by decide +kernel⟩
def dapsLinks_with_splitBearerLinks : Agree dapsLinks splitBearerLinks := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := true }], split := true, daps := true }, by decide +kernel⟩
theorem dapsSourceControl_or_dapsTarget : Apart dapsSourceControl dapsTarget := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_dapsTargetControl : Apart dapsSourceControl dapsTargetControl := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_duplicates : Apart dapsSourceControl duplicates := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_multiPathControlToPrimary : Apart dapsSourceControl multiPathControlToPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_multiPathDuplicates : Apart dapsSourceControl multiPathDuplicates := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_multiPathPrimary : Apart dapsSourceControl multiPathPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_multiPathSplits : Apart dapsSourceControl multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_sidelinkControlToOne : Apart dapsSourceControl sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_sidelinkDuplicates : Apart dapsSourceControl sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_splits : Apart dapsSourceControl splits := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_toPrimary : Apart dapsSourceControl toPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsSourceControl_or_toTheOnlyOne : Apart dapsSourceControl toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_dapsSourceControl : Apart dapsSource dapsSourceControl := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_dapsTarget : Apart dapsSource dapsTarget := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_dapsTargetControl : Apart dapsSource dapsTargetControl := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_duplicates : Apart dapsSource duplicates := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_multiPathControlToPrimary : Apart dapsSource multiPathControlToPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_multiPathDuplicates : Apart dapsSource multiPathDuplicates := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_multiPathPrimary : Apart dapsSource multiPathPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_multiPathSplits : Apart dapsSource multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_sidelinkControlToOne : Apart dapsSource sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_sidelinkDuplicates : Apart dapsSource sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_splits : Apart dapsSource splits := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_toPrimary : Apart dapsSource toPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsSource_or_toTheOnlyOne : Apart dapsSource toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_duplicates : Apart dapsTargetControl duplicates := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_multiPathControlToPrimary : Apart dapsTargetControl multiPathControlToPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_multiPathDuplicates : Apart dapsTargetControl multiPathDuplicates := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_multiPathPrimary : Apart dapsTargetControl multiPathPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_multiPathSplits : Apart dapsTargetControl multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_sidelinkControlToOne : Apart dapsTargetControl sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_sidelinkDuplicates : Apart dapsTargetControl sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_splits : Apart dapsTargetControl splits := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_toPrimary : Apart dapsTargetControl toPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsTargetControl_or_toTheOnlyOne : Apart dapsTargetControl toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_dapsTargetControl : Apart dapsTarget dapsTargetControl := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_duplicates : Apart dapsTarget duplicates := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_multiPathControlToPrimary : Apart dapsTarget multiPathControlToPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_multiPathDuplicates : Apart dapsTarget multiPathDuplicates := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_multiPathPrimary : Apart dapsTarget multiPathPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_multiPathSplits : Apart dapsTarget multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_sidelinkControlToOne : Apart dapsTarget sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_sidelinkDuplicates : Apart dapsTarget sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_splits : Apart dapsTarget splits := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_toPrimary : Apart dapsTarget toPrimary := ⟨fun x h k => by simp_all⟩
theorem dapsTarget_or_toTheOnlyOne : Apart dapsTarget toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem deactivatedLinksDiscard_or_noOtherDiscardsDuplicates : Apart deactivatedLinksDiscard noOtherDiscardsDuplicates := ⟨fun x h k => by simp_all⟩
def deactivatedLinksDiscard_with_deactivationDiscardsOthers : Agree deactivatedLinksDiscard deactivationDiscardsOthers := ⟨{ one := false, by_ := none, link := 1, primary := 0, isAm := false, srap := false, had := true, forBearer := true, forLinks := [1], secondaryDirect := false, told := true }, by decide +kernel⟩
def deactivatedLinksDiscard_with_deactivationDiscardsSecondary : Agree deactivatedLinksDiscard deactivationDiscardsSecondary := ⟨{ one := false, by_ := none, link := 1, primary := 0, isAm := false, srap := false, had := true, forBearer := true, forLinks := [1], secondaryDirect := true, told := true }, by decide +kernel⟩
theorem deactivationDiscardsOthers_or_deactivationDiscardsSecondary : Apart deactivationDiscardsOthers deactivationDiscardsSecondary := ⟨fun x h k => by simp_all⟩
theorem deactivationDiscardsOthers_or_noOtherDiscardsDuplicates : Apart deactivationDiscardsOthers noOtherDiscardsDuplicates := ⟨fun x h k => by simp_all⟩
theorem deactivationDiscardsSecondary_or_noOtherDiscardsDuplicates : Apart deactivationDiscardsSecondary noOtherDiscardsDuplicates := ⟨fun x h k => by simp_all⟩
theorem decompressesStoredEhc_or_decompressesStoredRohc : Apart decompressesStoredEhc decompressesStoredRohc := ⟨fun x h k => by simp_all⟩
theorem decompressesStoredEhc_or_decompressesStoredSidelink : Apart decompressesStoredEhc decompressesStoredSidelink := ⟨fun x h k => by simp_all⟩
theorem decompressesStoredRohc_or_decompressesStoredSidelink : Apart decompressesStoredRohc decompressesStoredSidelink := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_delayVolumeToDuplicates : Apart delayVolumeToBoth delayVolumeToDuplicates := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeToBoth_or_delayVolumeToPrimary : Apart delayVolumeToBoth delayVolumeToPrimary := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeToBoth_or_delayVolumeToPrimaryAlone : Apart delayVolumeToBoth delayVolumeToPrimaryAlone := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeToBoth_or_delayVolumeZeroBesideBoth : Apart delayVolumeToBoth delayVolumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_delayVolumeZeroToDeactivated : Apart delayVolumeToBoth delayVolumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeToBoth_or_delayVolumeZeroToOthers : Apart delayVolumeToBoth delayVolumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeToBoth_or_feedbackVolumeToSource : Apart delayVolumeToBoth feedbackVolumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeNotToTarget : Apart delayVolumeToBoth volumeNotToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeToBoth : Apart delayVolumeToBoth volumeToBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeToBothPaths : Apart delayVolumeToBoth volumeToBothPaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeToDuplicates : Apart delayVolumeToBoth volumeToDuplicates := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeToPrimary : Apart delayVolumeToBoth volumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeToPrimaryAlone : Apart delayVolumeToBoth volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeToSource : Apart delayVolumeToBoth volumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeToTarget : Apart delayVolumeToBoth volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeZeroBesideBoth : Apart delayVolumeToBoth volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeZeroBesidePaths : Apart delayVolumeToBoth volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeZeroToDeactivated : Apart delayVolumeToBoth volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToBoth_or_volumeZeroToOthers : Apart delayVolumeToBoth volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_delayVolumeToPrimary : Apart delayVolumeToDuplicates delayVolumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_delayVolumeToPrimaryAlone : Apart delayVolumeToDuplicates delayVolumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_delayVolumeZeroBesideBoth : Apart delayVolumeToDuplicates delayVolumeZeroBesideBoth := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeToDuplicates_or_delayVolumeZeroToDeactivated : Apart delayVolumeToDuplicates delayVolumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_delayVolumeZeroToOthers : Apart delayVolumeToDuplicates delayVolumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeToDuplicates_or_feedbackVolumeToSource : Apart delayVolumeToDuplicates feedbackVolumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeNotToTarget : Apart delayVolumeToDuplicates volumeNotToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeToBoth : Apart delayVolumeToDuplicates volumeToBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeToBothPaths : Apart delayVolumeToDuplicates volumeToBothPaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeToDuplicates : Apart delayVolumeToDuplicates volumeToDuplicates := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeToPrimary : Apart delayVolumeToDuplicates volumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeToPrimaryAlone : Apart delayVolumeToDuplicates volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeToSource : Apart delayVolumeToDuplicates volumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeToTarget : Apart delayVolumeToDuplicates volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeZeroBesideBoth : Apart delayVolumeToDuplicates volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeZeroBesidePaths : Apart delayVolumeToDuplicates volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeZeroToDeactivated : Apart delayVolumeToDuplicates volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToDuplicates_or_volumeZeroToOthers : Apart delayVolumeToDuplicates volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_delayVolumeZeroBesideBoth : Apart delayVolumeToPrimaryAlone delayVolumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_delayVolumeZeroToDeactivated : Apart delayVolumeToPrimaryAlone delayVolumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_delayVolumeZeroToOthers : Apart delayVolumeToPrimaryAlone delayVolumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_feedbackVolumeToSource : Apart delayVolumeToPrimaryAlone feedbackVolumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeNotToTarget : Apart delayVolumeToPrimaryAlone volumeNotToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeToBoth : Apart delayVolumeToPrimaryAlone volumeToBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeToBothPaths : Apart delayVolumeToPrimaryAlone volumeToBothPaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeToDuplicates : Apart delayVolumeToPrimaryAlone volumeToDuplicates := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeToPrimary : Apart delayVolumeToPrimaryAlone volumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeToPrimaryAlone : Apart delayVolumeToPrimaryAlone volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeToSource : Apart delayVolumeToPrimaryAlone volumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeToTarget : Apart delayVolumeToPrimaryAlone volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeZeroBesideBoth : Apart delayVolumeToPrimaryAlone volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeZeroBesidePaths : Apart delayVolumeToPrimaryAlone volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeZeroToDeactivated : Apart delayVolumeToPrimaryAlone volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimaryAlone_or_volumeZeroToOthers : Apart delayVolumeToPrimaryAlone volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_delayVolumeToPrimaryAlone : Apart delayVolumeToPrimary delayVolumeToPrimaryAlone := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeToPrimary_or_delayVolumeZeroBesideBoth : Apart delayVolumeToPrimary delayVolumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_delayVolumeZeroToDeactivated : Apart delayVolumeToPrimary delayVolumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_delayVolumeZeroToOthers : Apart delayVolumeToPrimary delayVolumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_feedbackVolumeToSource : Apart delayVolumeToPrimary feedbackVolumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeNotToTarget : Apart delayVolumeToPrimary volumeNotToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeToBoth : Apart delayVolumeToPrimary volumeToBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeToBothPaths : Apart delayVolumeToPrimary volumeToBothPaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeToDuplicates : Apart delayVolumeToPrimary volumeToDuplicates := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeToPrimary : Apart delayVolumeToPrimary volumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeToPrimaryAlone : Apart delayVolumeToPrimary volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeToSource : Apart delayVolumeToPrimary volumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeToTarget : Apart delayVolumeToPrimary volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeZeroBesideBoth : Apart delayVolumeToPrimary volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeZeroBesidePaths : Apart delayVolumeToPrimary volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeZeroToDeactivated : Apart delayVolumeToPrimary volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeToPrimary_or_volumeZeroToOthers : Apart delayVolumeToPrimary volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_delayVolumeZeroToDeactivated : Apart delayVolumeZeroBesideBoth delayVolumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeZeroBesideBoth_or_delayVolumeZeroToOthers : Apart delayVolumeZeroBesideBoth delayVolumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeZeroBesideBoth_or_feedbackVolumeToSource : Apart delayVolumeZeroBesideBoth feedbackVolumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeNotToTarget : Apart delayVolumeZeroBesideBoth volumeNotToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeToBoth : Apart delayVolumeZeroBesideBoth volumeToBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeToBothPaths : Apart delayVolumeZeroBesideBoth volumeToBothPaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeToDuplicates : Apart delayVolumeZeroBesideBoth volumeToDuplicates := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeToPrimary : Apart delayVolumeZeroBesideBoth volumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeToPrimaryAlone : Apart delayVolumeZeroBesideBoth volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeToSource : Apart delayVolumeZeroBesideBoth volumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeToTarget : Apart delayVolumeZeroBesideBoth volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeZeroBesideBoth : Apart delayVolumeZeroBesideBoth volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeZeroBesidePaths : Apart delayVolumeZeroBesideBoth volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeZeroToDeactivated : Apart delayVolumeZeroBesideBoth volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroBesideBoth_or_volumeZeroToOthers : Apart delayVolumeZeroBesideBoth volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_delayVolumeZeroToOthers : Apart delayVolumeZeroToDeactivated delayVolumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem delayVolumeZeroToDeactivated_or_feedbackVolumeToSource : Apart delayVolumeZeroToDeactivated feedbackVolumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeNotToTarget : Apart delayVolumeZeroToDeactivated volumeNotToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeToBoth : Apart delayVolumeZeroToDeactivated volumeToBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeToBothPaths : Apart delayVolumeZeroToDeactivated volumeToBothPaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeToDuplicates : Apart delayVolumeZeroToDeactivated volumeToDuplicates := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeToPrimary : Apart delayVolumeZeroToDeactivated volumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeToPrimaryAlone : Apart delayVolumeZeroToDeactivated volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeToSource : Apart delayVolumeZeroToDeactivated volumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeToTarget : Apart delayVolumeZeroToDeactivated volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeZeroBesideBoth : Apart delayVolumeZeroToDeactivated volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeZeroBesidePaths : Apart delayVolumeZeroToDeactivated volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeZeroToDeactivated : Apart delayVolumeZeroToDeactivated volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToDeactivated_or_volumeZeroToOthers : Apart delayVolumeZeroToDeactivated volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_feedbackVolumeToSource : Apart delayVolumeZeroToOthers feedbackVolumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeNotToTarget : Apart delayVolumeZeroToOthers volumeNotToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeToBoth : Apart delayVolumeZeroToOthers volumeToBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeToBothPaths : Apart delayVolumeZeroToOthers volumeToBothPaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeToDuplicates : Apart delayVolumeZeroToOthers volumeToDuplicates := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeToPrimary : Apart delayVolumeZeroToOthers volumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeToPrimaryAlone : Apart delayVolumeZeroToOthers volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeToSource : Apart delayVolumeZeroToOthers volumeToSource := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeToTarget : Apart delayVolumeZeroToOthers volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeZeroBesideBoth : Apart delayVolumeZeroToOthers volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeZeroBesidePaths : Apart delayVolumeZeroToOthers volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeZeroToDeactivated : Apart delayVolumeZeroToOthers volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem delayVolumeZeroToOthers_or_volumeZeroToOthers : Apart delayVolumeZeroToOthers volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
def deliveredIsNotSentAgain_with_discardedIsNotSent : Agree deliveredIsNotSentAgain discardedIsNotSent := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def deliveredIsNotSentAgain_with_recoverySendsSamePdu : Agree deliveredIsNotSentAgain recoverySendsSamePdu := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def deliveredIsNotSentAgain_with_resetIsNotSent : Agree deliveredIsNotSentAgain resetIsNotSent := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def deliveredIsNotSentAgain_with_resubmitsInOrder : Agree deliveredIsNotSentAgain resubmitsInOrder := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def deliveredIsNotSentAgain_with_resubmitsOnlyWhatIsDue : Agree deliveredIsNotSentAgain resubmitsOnlyWhatIsDue := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def deliveredIsNotSentAgain_with_resubmittedKeepsCount : Agree deliveredIsNotSentAgain resubmittedKeepsCount := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def deliversAtOnce_with_deliversInOrder : Agree deliversAtOnce deliversInOrder := ⟨{ outOfOrder := true, count := 0, deliv := 0, sdu := { sdu := some [1], handed := false, failed := false }, known := [(0, some { sdu := some [1], handed := false, failed := false }), (1, some { sdu := some [2], handed := true, failed := false })], delivered := [[1]], delivAfter := some 2 }, by decide +kernel⟩
def deliversAtOnce_with_updatesRxDeliv : Agree deliversAtOnce updatesRxDeliv := ⟨{ outOfOrder := true, count := 0, deliv := 0, sdu := { sdu := some [1], handed := false, failed := false }, known := [(0, some { sdu := some [1], handed := false, failed := false }), (1, some { sdu := some [2], handed := true, failed := false })], delivered := [[1]], delivAfter := some 2 }, by decide +kernel⟩
theorem deliversInOrder_or_deliversNothingEarly : Apart deliversInOrder deliversNothingEarly := ⟨fun x h k => by simp_all⟩
theorem deliversNothingEarly_or_updatesRxDeliv : Apart deliversNothingEarly updatesRxDeliv := ⟨fun x h k => by simp_all⟩
theorem discardTimersOnlyForDrbs_or_mayUseUdc : Apart discardTimersOnlyForDrbs mayUseUdc := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def discardTimersOnlyForDrbs_with_ehcCidLengths : Agree discardTimersOnlyForDrbs ehcCidLengths := ⟨{ bearer := .mrb, rohcSend := some { maxCid := 15, profiles := [1] }, ehcSend := true }, by decide +kernel⟩
def discardTimersOnlyForDrbs_with_indirectN3cLinks : Agree discardTimersOnlyForDrbs indirectN3cLinks := ⟨{ bearer := .mrb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true }, by decide +kernel⟩
def discardTimersOnlyForDrbs_with_indirectSrapLinks : Agree discardTimersOnlyForDrbs indirectSrapLinks := ⟨{ bearer := .mrb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true }, by decide +kernel⟩
def discardTimersOnlyForDrbs_with_mayUseEhc : Agree discardTimersOnlyForDrbs mayUseEhc := ⟨{ bearer := .mrb, rohcSend := some { maxCid := 15, profiles := [1] }, ehcSend := true }, by decide +kernel⟩
def discardTimersOnlyForDrbs_with_mayUseRohc : Agree discardTimersOnlyForDrbs mayUseRohc := ⟨{ bearer := .mrb, rohcSend := some { maxCid := 15, profiles := [1] }, ehcSend := true }, by decide +kernel⟩
def discardTimersOnlyForDrbs_with_n3cForAll : Agree discardTimersOnlyForDrbs n3cForAll := ⟨{ bearer := .mrb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }] }, by decide +kernel⟩
def discardTimersOnlyForDrbs_with_relayHasSrap : Agree discardTimersOnlyForDrbs relayHasSrap := ⟨{ bearer := .mrb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }] }, by decide +kernel⟩
def discardTimersOnlyForDrbs_with_splitBearerLinks : Agree discardTimersOnlyForDrbs splitBearerLinks := ⟨{ bearer := .srb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true }, by decide +kernel⟩
def discardedIsNotSent_with_recoverySendsSamePdu : Agree discardedIsNotSent recoverySendsSamePdu := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def discardedIsNotSent_with_resetIsNotSent : Agree discardedIsNotSent resetIsNotSent := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def discardedIsNotSent_with_resubmitsInOrder : Agree discardedIsNotSent resubmitsInOrder := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def discardedIsNotSent_with_resubmitsOnlyWhatIsDue : Agree discardedIsNotSent resubmitsOnlyWhatIsDue := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def discardedIsNotSent_with_resubmittedKeepsCount : Agree discardedIsNotSent resubmittedKeepsCount := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
theorem discardsExpired_or_discardsReported : Apart discardsExpired discardsReported := ⟨fun x h k => by simp_all⟩
theorem discardsExpired_or_discardsWhenAsked : Apart discardsExpired discardsWhenAsked := ⟨fun x h k => by simp_all⟩
theorem discardsExpired_or_keepsOtherSdus : Apart discardsExpired keepsOtherSdus := ⟨fun x h k => by simp_all⟩
def discardsExpired_with_discardsPduSet : Agree discardsExpired discardsPduSet := ⟨{ reason := some (.expired), setDiscard := true, ofSet := false, kept := false }, by decide +kernel⟩
theorem discardsInvalidValues_or_ignoresReservedBits : Apart discardsInvalidValues ignoresReservedBits := ⟨fun x h k => by simp_all⟩
def discardsInvalidValues_with_discardsReservedValues : Agree discardsInvalidValues discardsReservedValues := ⟨{ reserved := true, short := true, session := false, bits := false, judged := false, discarded := true, acts := false }, by decide +kernel⟩
theorem discardsOldOrKnown_or_storesTheOthers : Apart discardsOldOrKnown storesTheOthers := ⟨fun x h k => by grind⟩
theorem discardsOldOrKnown_or_updatesRxNext : Apart discardsOldOrKnown updatesRxNext := ⟨fun x h k => by grind⟩
def discardsOldOrKnown_with_failureDiscards : Agree discardsOldOrKnown failureDiscards := ⟨{ count := 1, deliv := 2, next := 3, known := false, fails := true, discarded := some true, delivers := false, indicated := some true, nextAfter := none }, by decide +kernel⟩
def discardsOldOrKnown_with_failureIsIndicated : Agree discardsOldOrKnown failureIsIndicated := ⟨{ count := 1, deliv := 2, next := 3, known := false, fails := true, discarded := some true, delivers := false, indicated := some true, nextAfter := none }, by decide +kernel⟩
theorem discardsPduSet_or_discardsReported : Apart discardsPduSet discardsReported := ⟨fun x h k => by simp_all⟩
theorem discardsPduSet_or_discardsWhenAsked : Apart discardsPduSet discardsWhenAsked := ⟨fun x h k => by simp_all⟩
theorem discardsPduSet_or_keepsOtherSdus : Apart discardsPduSet keepsOtherSdus := ⟨fun x h k => by simp_all⟩
theorem discardsReported_or_discardsWhenAsked : Apart discardsReported discardsWhenAsked := ⟨fun x h k => by simp_all⟩
theorem discardsReported_or_keepsOtherSdus : Apart discardsReported keepsOtherSdus := ⟨fun x h k => by simp_all⟩
theorem discardsReservedValues_or_ignoresReservedBits : Apart discardsReservedValues ignoresReservedBits := ⟨fun x h k => by simp_all⟩
theorem discardsWhenAsked_or_keepsOtherSdus : Apart discardsWhenAsked keepsOtherSdus := ⟨fun x h k => by simp_all⟩
theorem drbActivated_or_drbDeactivated : Apart drbActivated drbDeactivated := ⟨fun x h k => by simp_all⟩
theorem drbActivated_or_duplicationUnchanged : Apart drbActivated duplicationUnchanged := ⟨fun x h k => by simp_all⟩
theorem drbActivated_or_linksActivated : Apart drbActivated linksActivated := ⟨fun x h k => by simp_all⟩
theorem drbActivated_or_srbDuplicates : Apart drbActivated srbDuplicates := ⟨fun x h k => by simp_all⟩
def drbActivated_with_linksDeactivated : Agree drbActivated linksDeactivated := ⟨{ srb := false, established := false, asked := some true, forLinks := some false, links := [], primary := 0, before := true, active := [], after_ := true, activeAfter := [] }, by decide +kernel⟩
theorem drbDeactivated_or_duplicationUnchanged : Apart drbDeactivated duplicationUnchanged := ⟨fun x h k => by simp_all⟩
theorem drbDeactivated_or_linksActivated : Apart drbDeactivated linksActivated := ⟨fun x h k => by simp_all⟩
theorem drbDeactivated_or_srbDuplicates : Apart drbDeactivated srbDuplicates := ⟨fun x h k => by simp_all⟩
def drbDeactivated_with_linksDeactivated : Agree drbDeactivated linksDeactivated := ⟨{ srb := false, established := false, asked := some false, forLinks := some false, links := [], primary := 0, before := true, active := [], after_ := false, activeAfter := [] }, by decide +kernel⟩
theorem duplicates_or_multiPathControlToPrimary : Apart duplicates multiPathControlToPrimary := ⟨fun x h k => by simp_all⟩
theorem duplicates_or_multiPathDuplicates : Apart duplicates multiPathDuplicates := ⟨fun x h k => by simp_all⟩
theorem duplicates_or_multiPathPrimary : Apart duplicates multiPathPrimary := ⟨fun x h k => by simp_all⟩
theorem duplicates_or_multiPathSplits : Apart duplicates multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem duplicates_or_sidelinkControlToOne : Apart duplicates sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem duplicates_or_sidelinkDuplicates : Apart duplicates sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem duplicates_or_splits : Apart duplicates splits := ⟨fun x h k => by simp_all⟩
theorem duplicates_or_toPrimary : Apart duplicates toPrimary := ⟨fun x h k => by simp_all⟩
theorem duplicates_or_toTheOnlyOne : Apart duplicates toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem duplicationLinks_or_indirectN3cLinks : Apart duplicationLinks indirectN3cLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem duplicationLinks_or_indirectSrapLinks : Apart duplicationLinks indirectSrapLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem duplicationLinks_or_n3cForAll : Apart duplicationLinks n3cForAll := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem duplicationLinks_or_otherLinks : Apart duplicationLinks otherLinks := ⟨fun x h k => by simp_all⟩
theorem duplicationLinks_or_relayHasSrap : Apart duplicationLinks relayHasSrap := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem duplicationLinks_or_splitBearerLinks : Apart duplicationLinks splitBearerLinks := ⟨fun x h k => by simp_all⟩
theorem duplicationLinks_or_umMrbLinks : Apart duplicationLinks umMrbLinks := ⟨fun x h k => by simp_all⟩
def duplicationLinks_with_ehcCidLengths : Agree duplicationLinks ehcCidLengths := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], duplication := true, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def duplicationLinks_with_mayUseEhc : Agree duplicationLinks mayUseEhc := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], duplication := true, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def duplicationLinks_with_mayUseRohc : Agree duplicationLinks mayUseRohc := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], duplication := true, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def duplicationLinks_with_mayUseUdc : Agree duplicationLinks mayUseUdc := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], duplication := true, discardTimer := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
theorem duplicationUnchanged_or_linksActivated : Apart duplicationUnchanged linksActivated := ⟨fun x h k => by simp_all⟩
theorem duplicationUnchanged_or_linksDeactivated : Apart duplicationUnchanged linksDeactivated := ⟨fun x h k => by simp_all⟩
theorem duplicationUnchanged_or_srbDuplicates : Apart duplicationUnchanged srbDuplicates := ⟨fun x h k => by simp_all⟩
theorem ehcCidLengths_or_ehcOnlyForData : Apart ehcCidLengths ehcOnlyForData := ⟨fun x h k => by grind [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem ehcCidLengths_or_rohcOnlyForData : Apart ehcCidLengths rohcOnlyForData := ⟨fun x h k => by grind [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem ehcCidLengths_or_shortSnForSrbs : Apart ehcCidLengths shortSnForSrbs := ⟨fun x h k => by grind [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def ehcCidLengths_with_indirectN3cLinks : Agree ehcCidLengths indirectN3cLinks := ⟨{ bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def ehcCidLengths_with_indirectSrapLinks : Agree ehcCidLengths indirectSrapLinks := ⟨{ bearer := .drb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def ehcCidLengths_with_mayUseRohc : Agree ehcCidLengths mayUseRohc := ⟨{ bearer := .drb, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] }, ehcSend := true }, by decide +kernel⟩
def ehcCidLengths_with_mayUseUdc : Agree ehcCidLengths mayUseUdc := ⟨{ bearer := .drb, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] }, ehcSend := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
def ehcCidLengths_with_n3cForAll : Agree ehcCidLengths n3cForAll := ⟨{ bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], discardTimer := true, ehcSend := true }, by decide +kernel⟩
def ehcCidLengths_with_relayHasSrap : Agree ehcCidLengths relayHasSrap := ⟨{ bearer := .drb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], discardTimer := true, ehcSend := true }, by decide +kernel⟩
def ehcCidLengths_with_splitBearerLinks : Agree ehcCidLengths splitBearerLinks := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def ehcCidLengths_with_udcOnlyForDrb : Agree ehcCidLengths udcOnlyForDrb := ⟨{ bearer := .mrb, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def ehcCidLengths_with_umMrbLinks : Agree ehcCidLengths umMrbLinks := ⟨{ bearer := .mrb, am := false, links := [{ kind := .umReceiving, target := false }], discardTimer := true, ehcSend := true }, by decide +kernel⟩
theorem ehcCidWithinMax_or_rohcCidWithinMax : Apart ehcCidWithinMax rohcCidWithinMax := ⟨fun x h k => by simp_all⟩
theorem ehcCidWithinMax_or_rohcReservesCid : Apart ehcCidWithinMax rohcReservesCid := ⟨fun x h k => by simp_all⟩
def ehcCidWithinMax_with_ehcReservesCid : Agree ehcCidWithinMax ehcReservesCid := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
def ehcCidWithinMax_with_largeCidsFollowsMaxCid : Agree ehcCidWithinMax largeCidsFollowsMaxCid := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
def ehcCidWithinMax_with_noRohcSegmentation : Agree ehcCidWithinMax noRohcSegmentation := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
def ehcCidWithinMax_with_usesAllowedProfiles : Agree ehcCidWithinMax usesAllowedProfiles := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
def ehcCompresses_with_udcCompresses : Agree ehcCompresses udcCompresses := ⟨{ sending := true, sidelink := false, rohc := true, ehc := true, udc := true, sdapControl := false, carriesIp := true, type := some (.ip), steps := [.rohc, .ehc, .udc] }, by decide +kernel⟩
def ehcDecompresses_with_rohcDecompresses : Agree ehcDecompresses rohcDecompresses := ⟨{ sending := false, sidelink := false, rohc := true, ehc := true, udc := true, sdapControl := false, carriesIp := true, type := some (.ip), steps := [.udc, .ehc, .rohc] }, by decide +kernel⟩
theorem ehcFeedbackDelivered_or_feedbackOnlyIfReceived : Apart ehcFeedbackDelivered feedbackOnlyIfReceived := ⟨fun x h k => by simp_all⟩
theorem ehcFeedbackDelivered_or_rohcFeedbackDelivered : Apart ehcFeedbackDelivered rohcFeedbackDelivered := ⟨fun x h k => by simp_all⟩
theorem ehcFeedbackDelivered_or_udcFeedbackDelivered : Apart ehcFeedbackDelivered udcFeedbackDelivered := ⟨fun x h k => by simp_all⟩
theorem ehcFeedbackFormat_or_gapReportFormat : Apart ehcFeedbackFormat gapReportFormat := ⟨fun x h k => by simp_all⟩
theorem ehcFeedbackFormat_or_rohcFeedbackFormat : Apart ehcFeedbackFormat rohcFeedbackFormat := ⟨fun x h k => by simp_all⟩
theorem ehcFeedbackFormat_or_statusFormat : Apart ehcFeedbackFormat statusFormat := ⟨fun x h k => by simp_all⟩
theorem ehcFeedbackFormat_or_udcFeedbackFormat : Apart ehcFeedbackFormat udcFeedbackFormat := ⟨fun x h k => by simp_all⟩
theorem ehcFeedbackSubmitted_or_rohcFeedbackSubmitted : Apart ehcFeedbackSubmitted rohcFeedbackSubmitted := ⟨fun x h k => by simp_all⟩
theorem ehcOnlyForData_or_mayUseEhc : Apart ehcOnlyForData mayUseEhc := ⟨fun x h k => by simp_all⟩
theorem ehcOnlyForData_or_mayUseUdc : Apart ehcOnlyForData mayUseUdc := ⟨fun x h k => by simp_all⟩
theorem ehcOnlyForData_or_umMrbLinks : Apart ehcOnlyForData umMrbLinks := ⟨fun x h k => by simp_all⟩
def ehcOnlyForData_with_indirectN3cLinks : Agree ehcOnlyForData indirectN3cLinks := ⟨{ bearer := .srb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true }, by decide +kernel⟩
def ehcOnlyForData_with_indirectSrapLinks : Agree ehcOnlyForData indirectSrapLinks := ⟨{ bearer := .srb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true }, by decide +kernel⟩
def ehcOnlyForData_with_mayUseRohc : Agree ehcOnlyForData mayUseRohc := ⟨{ bearer := .slDrb, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def ehcOnlyForData_with_n3cForAll : Agree ehcOnlyForData n3cForAll := ⟨{ bearer := .srb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }] }, by decide +kernel⟩
def ehcOnlyForData_with_relayHasSrap : Agree ehcOnlyForData relayHasSrap := ⟨{ bearer := .srb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }] }, by decide +kernel⟩
def ehcOnlyForData_with_splitBearerLinks : Agree ehcOnlyForData splitBearerLinks := ⟨{ bearer := .srb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true }, by decide +kernel⟩
theorem ehcOnlyWhereItIs_or_nonIpBypassesRohc : Apart ehcOnlyWhereItIs nonIpBypassesRohc := ⟨fun x h k => by simp_all⟩
theorem ehcReservesCid_or_rohcCidWithinMax : Apart ehcReservesCid rohcCidWithinMax := ⟨fun x h k => by simp_all⟩
theorem ehcReservesCid_or_rohcReservesCid : Apart ehcReservesCid rohcReservesCid := ⟨fun x h k => by simp_all⟩
def ehcReservesCid_with_largeCidsFollowsMaxCid : Agree ehcReservesCid largeCidsFollowsMaxCid := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
def ehcReservesCid_with_noRohcSegmentation : Agree ehcReservesCid noRohcSegmentation := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
def ehcReservesCid_with_usesAllowedProfiles : Agree ehcReservesCid usesAllowedProfiles := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
theorem errorResetsBuffer_or_noErrorNoReset : Apart errorResetsBuffer noErrorNoReset := ⟨fun x h k => by simp_all⟩
theorem establishesOnlyThen_or_releases : Apart establishesOnlyThen releases := ⟨fun x h k => by simp_all⟩
theorem establishes_or_establishesOnlyThen : Apart establishes establishesOnlyThen := ⟨fun x h k => by simp_all⟩
theorem establishes_or_releases : Apart establishes releases := ⟨fun x h k => by simp_all⟩
theorem expirySetsRxReord_or_expiryStartsOnlyThen : Apart expirySetsRxReord expiryStartsOnlyThen := ⟨fun x h k => by simp_all⟩
theorem expiryStartsAgain_or_expiryStartsOnlyThen : Apart expiryStartsAgain expiryStartsOnlyThen := ⟨fun x h k => by simp_all⟩
theorem failureDiscards_or_onlyFailureIsIndicated : Apart failureDiscards onlyFailureIsIndicated := ⟨fun x h k => by simp_all⟩
theorem failureDiscards_or_storesTheOthers : Apart failureDiscards storesTheOthers := ⟨fun x h k => by simp_all⟩
theorem failureDiscards_or_updatesRxNext : Apart failureDiscards updatesRxNext := ⟨fun x h k => by simp_all⟩
theorem failureIsIndicated_or_onlyFailureIsIndicated : Apart failureIsIndicated onlyFailureIsIndicated := ⟨fun x h k => by simp_all⟩
theorem failureIsIndicated_or_storesTheOthers : Apart failureIsIndicated storesTheOthers := ⟨fun x h k => by simp_all⟩
theorem failureIsIndicated_or_updatesRxNext : Apart failureIsIndicated updatesRxNext := ⟨fun x h k => by simp_all⟩
theorem feedbackOnlyIfReceived_or_rohcFeedbackDelivered : Apart feedbackOnlyIfReceived rohcFeedbackDelivered := ⟨fun x h k => by simp_all⟩
theorem feedbackOnlyIfReceived_or_udcFeedbackDelivered : Apart feedbackOnlyIfReceived udcFeedbackDelivered := ⟨fun x h k => by simp_all⟩
theorem feedbackVolumeToSource_or_volumeNotToTarget : Apart feedbackVolumeToSource volumeNotToTarget := ⟨fun x h k => by simp_all⟩
theorem feedbackVolumeToSource_or_volumeToBoth : Apart feedbackVolumeToSource volumeToBoth := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem feedbackVolumeToSource_or_volumeToBothPaths : Apart feedbackVolumeToSource volumeToBothPaths := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem feedbackVolumeToSource_or_volumeToDuplicates : Apart feedbackVolumeToSource volumeToDuplicates := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem feedbackVolumeToSource_or_volumeToPrimary : Apart feedbackVolumeToSource volumeToPrimary := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem feedbackVolumeToSource_or_volumeToPrimaryAlone : Apart feedbackVolumeToSource volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem feedbackVolumeToSource_or_volumeToSource : Apart feedbackVolumeToSource volumeToSource := ⟨fun x h k => by simp_all⟩
theorem feedbackVolumeToSource_or_volumeToTarget : Apart feedbackVolumeToSource volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem feedbackVolumeToSource_or_volumeZeroBesideBoth : Apart feedbackVolumeToSource volumeZeroBesideBoth := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem feedbackVolumeToSource_or_volumeZeroBesidePaths : Apart feedbackVolumeToSource volumeZeroBesidePaths := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem feedbackVolumeToSource_or_volumeZeroToDeactivated : Apart feedbackVolumeToSource volumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem feedbackVolumeToSource_or_volumeZeroToOthers : Apart feedbackVolumeToSource volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem firstThresholdHasControlPdus_or_volumeHasControlPdus : Apart firstThresholdHasControlPdus volumeHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem firstThresholdHasControlPdus_or_volumeHasNothingElse : Apart firstThresholdHasControlPdus volumeHasNothingElse := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem firstThresholdHasControlPdus_or_volumeHasRetransmissions : Apart firstThresholdHasControlPdus volumeHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem firstThresholdHasControlPdus_or_volumeHasUnsent : Apart firstThresholdHasControlPdus volumeHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem firstThresholdHasRetransmissions_or_volumeHasControlPdus : Apart firstThresholdHasRetransmissions volumeHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem firstThresholdHasRetransmissions_or_volumeHasNothingElse : Apart firstThresholdHasRetransmissions volumeHasNothingElse := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem firstThresholdHasRetransmissions_or_volumeHasRetransmissions : Apart firstThresholdHasRetransmissions volumeHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem firstThresholdHasRetransmissions_or_volumeHasUnsent : Apart firstThresholdHasRetransmissions volumeHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem fullHeaderUntilFeedback_or_zeroCidIsUncompressed : Apart fullHeaderUntilFeedback zeroCidIsUncompressed := ⟨fun x h k => by simp_all⟩
theorem gapDeliversOnlyThen_or_gapUpdatesRxDeliv : Apart gapDeliversOnlyThen gapUpdatesRxDeliv := ⟨fun x h k => by simp_all⟩
def gapDeliversOnlyThen_with_gapUpdatesRxNext : Agree gapDeliversOnlyThen gapUpdatesRxNext := ⟨{ fdc := 7, bitmap := [], deliv := 3, next := 5, known := [], considered := some [7], delivered := [], nextAfter := some 8, delivAfter := none }, by decide +kernel⟩
theorem gapDelivers_or_gapDeliversOnlyThen : Apart gapDelivers gapDeliversOnlyThen := ⟨fun x h k => by simp_all⟩
theorem gapReportFormat_or_rohcFeedbackFormat : Apart gapReportFormat rohcFeedbackFormat := ⟨fun x h k => by simp_all⟩
theorem gapReportFormat_or_statusFormat : Apart gapReportFormat statusFormat := ⟨fun x h k => by simp_all⟩
theorem gapReportFormat_or_udcFeedbackFormat : Apart gapReportFormat udcFeedbackFormat := ⟨fun x h k => by simp_all⟩
theorem hfnAfter_or_hfnBefore : Apart hfnAfter hfnBefore := ⟨fun x h k => by grind⟩
theorem hfnAfter_or_hfnSame : Apart hfnAfter hfnSame := ⟨fun x h k => by simp_all⟩
theorem hfnBefore_or_hfnSame : Apart hfnBefore hfnSame := ⟨fun x h k => by simp_all⟩
theorem indicatesCriticalOnlyThen_or_indicatesReporting : Apart indicatesCriticalOnlyThen indicatesReporting := ⟨fun x h k => by simp_all⟩
theorem indicatesCriticalOnlyThen_or_indicatesReportingOnlyThen : Apart indicatesCriticalOnlyThen indicatesReportingOnlyThen := ⟨fun x h k => by simp_all⟩
theorem indicatesCritical_or_indicatesCriticalOnlyThen : Apart indicatesCritical indicatesCriticalOnlyThen := ⟨fun x h k => by simp_all⟩
theorem indicatesCritical_or_indicatesReporting : Apart indicatesCritical indicatesReporting := ⟨fun x h k => by simp_all⟩
theorem indicatesCritical_or_indicatesReportingOnlyThen : Apart indicatesCritical indicatesReportingOnlyThen := ⟨fun x h k => by simp_all⟩
theorem indicatesDiscard_or_indicatesDiscardOnlyThen : Apart indicatesDiscard indicatesDiscardOnlyThen := ⟨fun x h k => by simp_all⟩
theorem indicatesReporting_or_indicatesReportingOnlyThen : Apart indicatesReporting indicatesReportingOnlyThen := ⟨fun x h k => by simp_all⟩
theorem indirectN3cLinks_or_indirectSrapLinks : Apart indirectN3cLinks indirectSrapLinks := ⟨fun x h k => by simp_all⟩
theorem indirectN3cLinks_or_otherLinks : Apart indirectN3cLinks otherLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem indirectN3cLinks_or_relayHasSrap : Apart indirectN3cLinks relayHasSrap := ⟨fun x h k => by simp_all⟩
theorem indirectN3cLinks_or_splitBearerLinks : Apart indirectN3cLinks splitBearerLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem indirectN3cLinks_or_umMrbLinks : Apart indirectN3cLinks umMrbLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def indirectN3cLinks_with_mayUseEhc : Agree indirectN3cLinks mayUseEhc := ⟨{ bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def indirectN3cLinks_with_mayUseRohc : Agree indirectN3cLinks mayUseRohc := ⟨{ bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def indirectN3cLinks_with_mayUseUdc : Agree indirectN3cLinks mayUseUdc := ⟨{ bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true, discardTimer := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
def indirectN3cLinks_with_rohcOnlyForData : Agree indirectN3cLinks rohcOnlyForData := ⟨{ bearer := .srb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true }, by decide +kernel⟩
def indirectN3cLinks_with_shortSnForSrbs : Agree indirectN3cLinks shortSnForSrbs := ⟨{ bearer := .srb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true }, by decide +kernel⟩
def indirectN3cLinks_with_udcOnlyForDrb : Agree indirectN3cLinks udcOnlyForDrb := ⟨{ bearer := .mrb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], split := true }, by decide +kernel⟩
theorem indirectSrapLinks_or_n3cForAll : Apart indirectSrapLinks n3cForAll := ⟨fun x h k => by simp_all⟩
theorem indirectSrapLinks_or_otherLinks : Apart indirectSrapLinks otherLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem indirectSrapLinks_or_splitBearerLinks : Apart indirectSrapLinks splitBearerLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem indirectSrapLinks_or_umMrbLinks : Apart indirectSrapLinks umMrbLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def indirectSrapLinks_with_mayUseEhc : Agree indirectSrapLinks mayUseEhc := ⟨{ bearer := .drb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def indirectSrapLinks_with_mayUseRohc : Agree indirectSrapLinks mayUseRohc := ⟨{ bearer := .drb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def indirectSrapLinks_with_mayUseUdc : Agree indirectSrapLinks mayUseUdc := ⟨{ bearer := .drb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true, discardTimer := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
def indirectSrapLinks_with_rohcOnlyForData : Agree indirectSrapLinks rohcOnlyForData := ⟨{ bearer := .srb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true }, by decide +kernel⟩
def indirectSrapLinks_with_shortSnForSrbs : Agree indirectSrapLinks shortSnForSrbs := ⟨{ bearer := .srb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true }, by decide +kernel⟩
def indirectSrapLinks_with_udcOnlyForDrb : Agree indirectSrapLinks udcOnlyForDrb := ⟨{ bearer := .mrb, relay := .multiPathSl, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], split := true }, by decide +kernel⟩
theorem integrityApplied_or_notAppliedWhenInactive : Apart integrityApplied notAppliedWhenInactive := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem integrityApplied_or_securityCommandNotCiphered : Apart integrityApplied securityCommandNotCiphered := ⟨fun x h k => by simp_all⟩
theorem integrityApplied_or_sidelinkSrb0NotCiphered : Apart integrityApplied sidelinkSrb0NotCiphered := ⟨fun x h k => by simp_all⟩
theorem integrityApplied_or_sidelinkSrb0NotProtected : Apart integrityApplied sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem integrityApplied_or_someBearersNotCiphered : Apart integrityApplied someBearersNotCiphered := ⟨fun x h k => by simp_all⟩
theorem integrityApplied_or_someBearersNotProtected : Apart integrityApplied someBearersNotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem integrityApplied_or_uuCipheringKeys : Apart integrityApplied uuCipheringKeys := ⟨fun x h k => by simp_all⟩
theorem keepsReordering_or_setsRxReord : Apart keepsReordering setsRxReord := ⟨fun x h k => by grind [ReorderingStep.was, ReorderingStep.starts]⟩
theorem keepsReordering_or_startsReordering : Apart keepsReordering startsReordering := ⟨fun x h k => by grind [ReorderingStep.was, ReorderingStep.starts]⟩
theorem keepsReordering_or_stopsReordering : Apart keepsReordering stopsReordering := ⟨fun x h k => by grind⟩
def largeCidsFollowsMaxCid_with_noRohcSegmentation : Agree largeCidsFollowsMaxCid noRohcSegmentation := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
def largeCidsFollowsMaxCid_with_rohcCidWithinMax : Agree largeCidsFollowsMaxCid rohcCidWithinMax := ⟨{ profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 3, cid := some 3 }, by decide +kernel⟩
def largeCidsFollowsMaxCid_with_rohcReservesCid : Agree largeCidsFollowsMaxCid rohcReservesCid := ⟨{ ehc := false, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := none }, by decide +kernel⟩
def largeCidsFollowsMaxCid_with_usesAllowedProfiles : Agree largeCidsFollowsMaxCid usesAllowedProfiles := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
theorem laterThresholdsHaveNeither_or_volumeHasControlPdus : Apart laterThresholdsHaveNeither volumeHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem laterThresholdsHaveNeither_or_volumeHasNothingElse : Apart laterThresholdsHaveNeither volumeHasNothingElse := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem laterThresholdsHaveNeither_or_volumeHasRetransmissions : Apart laterThresholdsHaveNeither volumeHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem laterThresholdsHaveNeither_or_volumeHasUnsent : Apart laterThresholdsHaveNeither volumeHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem linksActivated_or_linksDeactivated : Apart linksActivated linksDeactivated := ⟨fun x h k => by simp_all⟩
theorem linksActivated_or_srbDuplicates : Apart linksActivated srbDuplicates := ⟨fun x h k => by simp_all⟩
theorem linksDeactivated_or_srbDuplicates : Apart linksDeactivated srbDuplicates := ⟨fun x h k => by simp_all⟩
theorem longDrbFormat_or_longSidelinkFormat : Apart longDrbFormat longSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem longDrbFormat_or_macPaddedWithZeros : Apart longDrbFormat macPaddedWithZeros := ⟨fun x h k => by simp_all⟩
theorem longDrbFormat_or_plainSidelinkFormat : Apart longDrbFormat plainSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem longDrbFormat_or_shortDrbFormat : Apart longDrbFormat shortDrbFormat := ⟨fun x h k => by simp_all⟩
theorem longDrbFormat_or_shortSidelinkFormat : Apart longDrbFormat shortSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem longDrbFormat_or_sidelinkSrbFormat : Apart longDrbFormat sidelinkSrbFormat := ⟨fun x h k => by simp_all⟩
theorem longDrbFormat_or_srbAlwaysHasMac : Apart longDrbFormat srbAlwaysHasMac := ⟨fun x h k => by simp_all⟩
theorem longDrbFormat_or_srbFormat : Apart longDrbFormat srbFormat := ⟨fun x h k => by simp_all⟩
def longDrbFormat_with_macWhenConfigured : Agree longDrbFormat macWhenConfigured := ⟨{ format := .drbLong, length := 7, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := true, integrity := true, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := false }, by decide +kernel⟩
def longDrbFormat_with_sduTypeIsRight : Agree longDrbFormat sduTypeIsRight := ⟨{ format := .drbLong, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := true }, by decide +kernel⟩
def longDrbFormat_with_unprotectedHasNoSession : Agree longDrbFormat unprotectedHasNoSession := ⟨{ format := .drbLong, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem longSidelinkFormat_or_macPaddedWithZeros : Apart longSidelinkFormat macPaddedWithZeros := ⟨fun x h k => by simp_all⟩
theorem longSidelinkFormat_or_plainSidelinkFormat : Apart longSidelinkFormat plainSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem longSidelinkFormat_or_shortDrbFormat : Apart longSidelinkFormat shortDrbFormat := ⟨fun x h k => by simp_all⟩
theorem longSidelinkFormat_or_shortSidelinkFormat : Apart longSidelinkFormat shortSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem longSidelinkFormat_or_sidelinkSrbFormat : Apart longSidelinkFormat sidelinkSrbFormat := ⟨fun x h k => by simp_all⟩
theorem longSidelinkFormat_or_srbAlwaysHasMac : Apart longSidelinkFormat srbAlwaysHasMac := ⟨fun x h k => by simp_all⟩
theorem longSidelinkFormat_or_srbFormat : Apart longSidelinkFormat srbFormat := ⟨fun x h k => by simp_all⟩
def longSidelinkFormat_with_macWhenConfigured : Agree longSidelinkFormat macWhenConfigured := ⟨{ format := .sidelinkDrbLong, length := 7, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := true, integrity := true, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := false }, by decide +kernel⟩
def longSidelinkFormat_with_sduTypeIsRight : Agree longSidelinkFormat sduTypeIsRight := ⟨{ format := .sidelinkDrbLong, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := true }, by decide +kernel⟩
def longSidelinkFormat_with_unprotectedHasNoSession : Agree longSidelinkFormat unprotectedHasNoSession := ⟨{ format := .sidelinkDrbLong, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem macPaddedWithZeros_or_macWhenConfigured : Apart macPaddedWithZeros macWhenConfigured := ⟨fun x h k => by simp_all⟩
theorem macPaddedWithZeros_or_noMacOtherwise : Apart macPaddedWithZeros noMacOtherwise := ⟨fun x h k => by simp_all⟩
theorem macPaddedWithZeros_or_plainSidelinkFormat : Apart macPaddedWithZeros plainSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem macPaddedWithZeros_or_shortDrbFormat : Apart macPaddedWithZeros shortDrbFormat := ⟨fun x h k => by simp_all⟩
theorem macPaddedWithZeros_or_shortSidelinkFormat : Apart macPaddedWithZeros shortSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem macPaddedWithZeros_or_sidelinkSrbFormat : Apart macPaddedWithZeros sidelinkSrbFormat := ⟨fun x h k => by simp_all⟩
def macPaddedWithZeros_with_sduTypeIsRight : Agree macPaddedWithZeros sduTypeIsRight := ⟨{ format := .srb, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := true }, by decide +kernel⟩
def macPaddedWithZeros_with_unprotectedHasNoSession : Agree macPaddedWithZeros unprotectedHasNoSession := ⟨{ format := .srb, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem macWhenConfigured_or_noMacOtherwise : Apart macWhenConfigured noMacOtherwise := ⟨fun x h k => by simp_all⟩
theorem macWhenConfigured_or_srbAlwaysHasMac : Apart macWhenConfigured srbAlwaysHasMac := ⟨fun x h k => by simp_all⟩
theorem macWhenConfigured_or_srbFormat : Apart macWhenConfigured srbFormat := ⟨fun x h k => by simp_all⟩
def macWhenConfigured_with_plainSidelinkFormat : Agree macWhenConfigured plainSidelinkFormat := ⟨{ format := .sidelinkPlain, length := 7, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := true, integrity := true, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := false }, by decide +kernel⟩
def macWhenConfigured_with_shortDrbFormat : Agree macWhenConfigured shortDrbFormat := ⟨{ format := .drbShort, length := 7, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := true, integrity := true, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := false }, by decide +kernel⟩
def macWhenConfigured_with_sidelinkSrbFormat : Agree macWhenConfigured sidelinkSrbFormat := ⟨{ format := .sidelinkSrb, length := 7, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := true, integrity := true, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := false }, by decide +kernel⟩
def macWhenConfigured_with_unprotectedHasNoSession : Agree macWhenConfigured unprotectedHasNoSession := ⟨{ format := .drbShort, length := 7, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := true, integrity := true, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem mayUseEhc_or_rohcOnlyForData : Apart mayUseEhc rohcOnlyForData := ⟨fun x h k => by grind [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem mayUseEhc_or_shortSnForSrbs : Apart mayUseEhc shortSnForSrbs := ⟨fun x h k => by grind [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def mayUseEhc_with_mayUseRohc : Agree mayUseEhc mayUseRohc := ⟨{ bearer := .drb, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] }, ehcSend := true }, by decide +kernel⟩
def mayUseEhc_with_mayUseUdc : Agree mayUseEhc mayUseUdc := ⟨{ bearer := .drb, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] }, ehcSend := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
def mayUseEhc_with_n3cForAll : Agree mayUseEhc n3cForAll := ⟨{ bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], discardTimer := true, ehcSend := true }, by decide +kernel⟩
def mayUseEhc_with_relayHasSrap : Agree mayUseEhc relayHasSrap := ⟨{ bearer := .drb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], discardTimer := true, ehcSend := true }, by decide +kernel⟩
def mayUseEhc_with_splitBearerLinks : Agree mayUseEhc splitBearerLinks := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def mayUseEhc_with_udcOnlyForDrb : Agree mayUseEhc udcOnlyForDrb := ⟨{ bearer := .mrb, discardTimer := true, ehcSend := true }, by decide +kernel⟩
def mayUseEhc_with_umMrbLinks : Agree mayUseEhc umMrbLinks := ⟨{ bearer := .mrb, am := false, links := [{ kind := .umReceiving, target := false }], discardTimer := true, ehcSend := true }, by decide +kernel⟩
theorem mayUseRohc_or_rohcOnlyForData : Apart mayUseRohc rohcOnlyForData := ⟨fun x h k => by simp_all⟩
def mayUseRohc_with_mayUseUdc : Agree mayUseRohc mayUseUdc := ⟨{ bearer := .drb, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] }, ehcSend := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
def mayUseRohc_with_n3cForAll : Agree mayUseRohc n3cForAll := ⟨{ bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def mayUseRohc_with_relayHasSrap : Agree mayUseRohc relayHasSrap := ⟨{ bearer := .drb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def mayUseRohc_with_shortSnForSrbs : Agree mayUseRohc shortSnForSrbs := ⟨{ bearer := .slDrb, scope := .groupcast, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def mayUseRohc_with_splitBearerLinks : Agree mayUseRohc splitBearerLinks := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def mayUseRohc_with_udcOnlyForDrb : Agree mayUseRohc udcOnlyForDrb := ⟨{ bearer := .mrb, discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
def mayUseRohc_with_umMrbLinks : Agree mayUseRohc umMrbLinks := ⟨{ bearer := .mrb, am := false, links := [{ kind := .umReceiving, target := false }], discardTimer := true, rohcSend := some { maxCid := 15, profiles := [1] } }, by decide +kernel⟩
theorem mayUseUdc_or_rohcOnlyForData : Apart mayUseUdc rohcOnlyForData := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem mayUseUdc_or_shortSnForSrbs : Apart mayUseUdc shortSnForSrbs := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem mayUseUdc_or_udcOnlyForDrb : Apart mayUseUdc udcOnlyForDrb := ⟨fun x h k => by simp_all⟩
theorem mayUseUdc_or_umMrbLinks : Apart mayUseUdc umMrbLinks := ⟨fun x h k => by simp_all⟩
def mayUseUdc_with_n3cForAll : Agree mayUseUdc n3cForAll := ⟨{ bearer := .drb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }], discardTimer := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
def mayUseUdc_with_relayHasSrap : Agree mayUseUdc relayHasSrap := ⟨{ bearer := .drb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }], discardTimer := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
def mayUseUdc_with_splitBearerLinks : Agree mayUseUdc splitBearerLinks := ⟨{ bearer := .drb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true, discardTimer := true, udc := some { bufferSize := 4, sipSdp := false, dictionary := none } }, by decide +kernel⟩
theorem multiPathControlToPrimary_or_multiPathDuplicates : Apart multiPathControlToPrimary multiPathDuplicates := ⟨fun x h k => by simp_all⟩
theorem multiPathControlToPrimary_or_multiPathPrimary : Apart multiPathControlToPrimary multiPathPrimary := ⟨fun x h k => by simp_all⟩
theorem multiPathControlToPrimary_or_multiPathSplits : Apart multiPathControlToPrimary multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem multiPathControlToPrimary_or_sidelinkControlToOne : Apart multiPathControlToPrimary sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem multiPathControlToPrimary_or_sidelinkDuplicates : Apart multiPathControlToPrimary sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem multiPathControlToPrimary_or_splits : Apart multiPathControlToPrimary splits := ⟨fun x h k => by simp_all⟩
theorem multiPathControlToPrimary_or_toPrimary : Apart multiPathControlToPrimary toPrimary := ⟨fun x h k => by simp_all⟩
theorem multiPathControlToPrimary_or_toTheOnlyOne : Apart multiPathControlToPrimary toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem multiPathDuplicates_or_multiPathPrimary : Apart multiPathDuplicates multiPathPrimary := ⟨fun x h k => by simp_all⟩
theorem multiPathDuplicates_or_multiPathSplits : Apart multiPathDuplicates multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem multiPathDuplicates_or_sidelinkControlToOne : Apart multiPathDuplicates sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem multiPathDuplicates_or_sidelinkDuplicates : Apart multiPathDuplicates sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem multiPathDuplicates_or_splits : Apart multiPathDuplicates splits := ⟨fun x h k => by simp_all⟩
theorem multiPathDuplicates_or_toPrimary : Apart multiPathDuplicates toPrimary := ⟨fun x h k => by simp_all⟩
theorem multiPathDuplicates_or_toTheOnlyOne : Apart multiPathDuplicates toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem multiPathPrimary_or_multiPathSplits : Apart multiPathPrimary multiPathSplits := ⟨fun x h k => by simp_all⟩
theorem multiPathPrimary_or_sidelinkControlToOne : Apart multiPathPrimary sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem multiPathPrimary_or_sidelinkDuplicates : Apart multiPathPrimary sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem multiPathPrimary_or_splits : Apart multiPathPrimary splits := ⟨fun x h k => by simp_all⟩
theorem multiPathPrimary_or_toPrimary : Apart multiPathPrimary toPrimary := ⟨fun x h k => by simp_all⟩
theorem multiPathPrimary_or_toTheOnlyOne : Apart multiPathPrimary toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem multiPathSplits_or_sidelinkControlToOne : Apart multiPathSplits sidelinkControlToOne := ⟨fun x h k => by simp_all⟩
theorem multiPathSplits_or_sidelinkDuplicates : Apart multiPathSplits sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem multiPathSplits_or_splits : Apart multiPathSplits splits := ⟨fun x h k => by simp_all⟩
theorem multiPathSplits_or_toPrimary : Apart multiPathSplits toPrimary := ⟨fun x h k => by simp_all⟩
theorem multiPathSplits_or_toTheOnlyOne : Apart multiPathSplits toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem n3cForAll_or_otherLinks : Apart n3cForAll otherLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem n3cForAll_or_relayHasSrap : Apart n3cForAll relayHasSrap := ⟨fun x h k => by simp_all⟩
theorem n3cForAll_or_splitBearerLinks : Apart n3cForAll splitBearerLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem n3cForAll_or_umMrbLinks : Apart n3cForAll umMrbLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def n3cForAll_with_rohcOnlyForData : Agree n3cForAll rohcOnlyForData := ⟨{ bearer := .srb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }] }, by decide +kernel⟩
def n3cForAll_with_shortSnForSrbs : Agree n3cForAll shortSnForSrbs := ⟨{ bearer := .srb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }] }, by decide +kernel⟩
def n3cForAll_with_udcOnlyForDrb : Agree n3cForAll udcOnlyForDrb := ⟨{ bearer := .mrb, relay := .multiPathN3c, links := [{ kind := .am, target := false }, { kind := .n3c, target := false }] }, by decide +kernel⟩
theorem newPduHasNextSn_or_recoverySendsSamePdu : Apart newPduHasNextSn recoverySendsSamePdu := ⟨fun x h k => by simp_all⟩
theorem newPduHasNextSn_or_resubmitsOnlyWhatIsDue : Apart newPduHasNextSn resubmitsOnlyWhatIsDue := ⟨fun x h k => by simp_all⟩
theorem newPduHasNextSn_or_resubmittedKeepsCount : Apart newPduHasNextSn resubmittedKeepsCount := ⟨fun x h k => by simp_all⟩
def newPduHasNextSn_with_resubmitsInOrder : Agree newPduHasNextSn resubmitsInOrder := ⟨{ sn := 3, low := 3, high := 3, due := [3, 4] }, by decide +kernel⟩
theorem noMacOtherwise_or_srbAlwaysHasMac : Apart noMacOtherwise srbAlwaysHasMac := ⟨fun x h k => by simp_all⟩
theorem noMacOtherwise_or_srbFormat : Apart noMacOtherwise srbFormat := ⟨fun x h k => by simp_all⟩
def noRohcSegmentation_with_rohcCidWithinMax : Agree noRohcSegmentation rohcCidWithinMax := ⟨{ profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 3, cid := some 3 }, by decide +kernel⟩
def noRohcSegmentation_with_rohcReservesCid : Agree noRohcSegmentation rohcReservesCid := ⟨{ ehc := false, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := none }, by decide +kernel⟩
def noRohcSegmentation_with_usesAllowedProfiles : Agree noRohcSegmentation usesAllowedProfiles := ⟨{ ehc := true, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := some 2 }, by decide +kernel⟩
theorem notAppliedWhenInactive_or_protectsHeaderAndData : Apart notAppliedWhenInactive protectsHeaderAndData := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_sidelinkBearerInput : Apart notAppliedWhenInactive sidelinkBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_sidelinkDirection : Apart notAppliedWhenInactive sidelinkDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_sidelinkKeys : Apart notAppliedWhenInactive sidelinkKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_u2uBearerInput : Apart notAppliedWhenInactive u2uBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_usesConfiguredAlgorithm : Apart notAppliedWhenInactive usesConfiguredAlgorithm := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_usesCount : Apart notAppliedWhenInactive usesCount := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_uuBearerInput : Apart notAppliedWhenInactive uuBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_uuCipheringKeys : Apart notAppliedWhenInactive uuCipheringKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_uuDirection : Apart notAppliedWhenInactive uuDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem notAppliedWhenInactive_or_uuIntegrityKeys : Apart notAppliedWhenInactive uuIntegrityKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
def notAppliedWhenInactive_with_securityCommandNotCiphered : Agree notAppliedWhenInactive securityCommandNotCiphered := ⟨{ config := { bearer := .slDrb }, step := .ciphering, sending := true, configured := none, active := true, control := false, command := true, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
def notAppliedWhenInactive_with_sidelinkSrb0NotCiphered : Agree notAppliedWhenInactive sidelinkSrb0NotCiphered := ⟨{ config := { bearer := .slSrb0 }, step := .ciphering, sending := true, configured := none, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
def notAppliedWhenInactive_with_sidelinkSrb0NotProtected : Agree notAppliedWhenInactive sidelinkSrb0NotProtected := ⟨{ config := { bearer := .slSrb0 }, step := .integrity, control := false, command := false, configured := none, use := none }, by decide +kernel⟩
def notAppliedWhenInactive_with_someBearersNotCiphered : Agree notAppliedWhenInactive someBearersNotCiphered := ⟨{ config := { bearer := .mrb }, step := .ciphering, sending := true, configured := none, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
def notAppliedWhenInactive_with_someBearersNotProtected : Agree notAppliedWhenInactive someBearersNotProtected := ⟨{ config := { bearer := .mrb }, step := .integrity, sending := true, configured := none, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 4, rekeyed := false, use := none }, by decide +kernel⟩
theorem oneEhcInstance_or_oneRohcCompressor : Apart oneEhcInstance oneRohcCompressor := ⟨fun x h k => by simp_all⟩
theorem oneEhcInstance_or_oneRohcDecompressor : Apart oneEhcInstance oneRohcDecompressor := ⟨fun x h k => by simp_all⟩
theorem oneEhcInstance_or_twoRohcDecompressors : Apart oneEhcInstance twoRohcDecompressors := ⟨fun x h k => by simp_all⟩
theorem oneRohcCompressor_or_oneRohcDecompressor : Apart oneRohcCompressor oneRohcDecompressor := ⟨fun x h k => by simp_all⟩
theorem oneRohcCompressor_or_twoRohcDecompressors : Apart oneRohcCompressor twoRohcDecompressors := ⟨fun x h k => by simp_all⟩
theorem oneRohcDecompressor_or_twoRohcDecompressors : Apart oneRohcDecompressor twoRohcDecompressors := ⟨fun x h k => by simp_all⟩
theorem onlyUplinkChannel_or_sameChannelParameters : Apart onlyUplinkChannel sameChannelParameters := ⟨fun x h k => by simp_all⟩
theorem otherLinks_or_relayHasSrap : Apart otherLinks relayHasSrap := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem otherLinks_or_splitBearerLinks : Apart otherLinks splitBearerLinks := ⟨fun x h k => by simp_all⟩
theorem otherLinks_or_umMrbLinks : Apart otherLinks umMrbLinks := ⟨fun x h k => by simp_all⟩
theorem otherwiseKeepsStored_or_reestablishDelivers : Apart otherwiseKeepsStored reestablishDelivers := ⟨fun x h k => by simp_all⟩
theorem otherwiseKeepsStored_or_releaseDelivers : Apart otherwiseKeepsStored releaseDelivers := ⟨fun x h k => by simp_all⟩
theorem otherwiseKeepsStored_or_suspendDelivers : Apart otherwiseKeepsStored suspendDelivers := ⟨fun x h k => by simp_all⟩
def otherwiseKeepsStored_with_resetStopsReordering : Agree otherwiseKeepsStored resetStopsReordering := ⟨{ occasion := .reestablishment, bearer := .srb, am := true, running := true, stored := [{ sdu := some [7], handed := false, failed := false }], delivered := some [], timer := some { was := true, stopped := true, started := false } }, by decide +kernel⟩
theorem plainSidelinkFormat_or_shortDrbFormat : Apart plainSidelinkFormat shortDrbFormat := ⟨fun x h k => by simp_all⟩
theorem plainSidelinkFormat_or_shortSidelinkFormat : Apart plainSidelinkFormat shortSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem plainSidelinkFormat_or_sidelinkSrbFormat : Apart plainSidelinkFormat sidelinkSrbFormat := ⟨fun x h k => by simp_all⟩
theorem plainSidelinkFormat_or_srbAlwaysHasMac : Apart plainSidelinkFormat srbAlwaysHasMac := ⟨fun x h k => by simp_all⟩
theorem plainSidelinkFormat_or_srbFormat : Apart plainSidelinkFormat srbFormat := ⟨fun x h k => by simp_all⟩
def plainSidelinkFormat_with_sduTypeIsRight : Agree plainSidelinkFormat sduTypeIsRight := ⟨{ format := .sidelinkPlain, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := true }, by decide +kernel⟩
def plainSidelinkFormat_with_unprotectedHasNoSession : Agree plainSidelinkFormat unprotectedHasNoSession := ⟨{ format := .sidelinkPlain, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem pollingTimeIndicated_or_pollingTimeOnlyThen : Apart pollingTimeIndicated pollingTimeOnlyThen := ⟨fun x h k => by simp_all [RemainingTimeTold.met, RemainingTimeTold.below]⟩
theorem pollingTimeIndicated_or_retransmissionTimeIndicated : Apart pollingTimeIndicated retransmissionTimeIndicated := ⟨fun x h k => by simp_all⟩
theorem pollingTimeIndicated_or_retransmissionTimeOnlyThen : Apart pollingTimeIndicated retransmissionTimeOnlyThen := ⟨fun x h k => by simp_all⟩
theorem pollingTimeOnlyThen_or_retransmissionTimeIndicated : Apart pollingTimeOnlyThen retransmissionTimeIndicated := ⟨fun x h k => by simp_all⟩
theorem pollingTimeOnlyThen_or_retransmissionTimeOnlyThen : Apart pollingTimeOnlyThen retransmissionTimeOnlyThen := ⟨fun x h k => by simp_all⟩
theorem protectsHeaderAndData_or_securityCommandNotCiphered : Apart protectsHeaderAndData securityCommandNotCiphered := ⟨fun x h k => by simp_all⟩
theorem protectsHeaderAndData_or_sidelinkSrb0NotCiphered : Apart protectsHeaderAndData sidelinkSrb0NotCiphered := ⟨fun x h k => by simp_all⟩
theorem protectsHeaderAndData_or_sidelinkSrb0NotProtected : Apart protectsHeaderAndData sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem protectsHeaderAndData_or_someBearersNotCiphered : Apart protectsHeaderAndData someBearersNotCiphered := ⟨fun x h k => by simp_all⟩
theorem protectsHeaderAndData_or_someBearersNotProtected : Apart protectsHeaderAndData someBearersNotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem protectsHeaderAndData_or_uuCipheringKeys : Apart protectsHeaderAndData uuCipheringKeys := ⟨fun x h k => by simp_all⟩
def reconfigurationKeepsTimers_with_reconfigurationKeepsVariables : Agree reconfigurationKeepsTimers reconfigurationKeepsVariables := ⟨{ value := some (3, 3), timer := some { was := true, stopped := false, started := false } }, by decide +kernel⟩
theorem reconfiguredIdle_or_reconfiguredRestarts : Apart reconfiguredIdle reconfiguredRestarts := ⟨fun x h k => by simp_all⟩
theorem reconfiguredIdle_or_reconfiguredSetsRxReord : Apart reconfiguredIdle reconfiguredSetsRxReord := ⟨fun x h k => by simp_all⟩
theorem recoverySendsAgain_or_reestablishmentSendsAgain : Apart recoverySendsAgain reestablishmentSendsAgain := ⟨fun x h k => by simp_all⟩
theorem recoverySendsAgain_or_switchingSendsAgain : Apart recoverySendsAgain switchingSendsAgain := ⟨fun x h k => by simp_all⟩
theorem recoverySendsSamePdu_or_resubmitsBeforeNew : Apart recoverySendsSamePdu resubmitsBeforeNew := ⟨fun x h k => by simp_all⟩
theorem recoverySendsSamePdu_or_waitingGoInOrder : Apart recoverySendsSamePdu waitingGoInOrder := ⟨fun x h k => by simp_all⟩
def recoverySendsSamePdu_with_resetIsNotSent : Agree recoverySendsSamePdu resetIsNotSent := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
theorem reestablishContinuesEhcReceive_or_reestablishContinuesRohcReceive : Apart reestablishContinuesEhcReceive reestablishContinuesRohcReceive := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesEhcReceive_or_reestablishResetsEhcReceive : Apart reestablishContinuesEhcReceive reestablishResetsEhcReceive := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesEhcReceive_or_reestablishResetsRohcReceive : Apart reestablishContinuesEhcReceive reestablishResetsRohcReceive := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesEhcSend_or_reestablishContinuesRohcSend : Apart reestablishContinuesEhcSend reestablishContinuesRohcSend := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesEhcSend_or_reestablishContinuesUdc : Apart reestablishContinuesEhcSend reestablishContinuesUdc := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesEhcSend_or_reestablishResetsEhcSend : Apart reestablishContinuesEhcSend reestablishResetsEhcSend := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesEhcSend_or_reestablishResetsRohcSend : Apart reestablishContinuesEhcSend reestablishResetsRohcSend := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesEhcSend_or_reestablishResetsUdc : Apart reestablishContinuesEhcSend reestablishResetsUdc := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesRohcReceive_or_reestablishResetsEhcReceive : Apart reestablishContinuesRohcReceive reestablishResetsEhcReceive := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesRohcReceive_or_reestablishResetsRohcReceive : Apart reestablishContinuesRohcReceive reestablishResetsRohcReceive := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesRohcSend_or_reestablishContinuesUdc : Apart reestablishContinuesRohcSend reestablishContinuesUdc := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesRohcSend_or_reestablishResetsEhcSend : Apart reestablishContinuesRohcSend reestablishResetsEhcSend := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesRohcSend_or_reestablishResetsRohcSend : Apart reestablishContinuesRohcSend reestablishResetsRohcSend := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesRohcSend_or_reestablishResetsUdc : Apart reestablishContinuesRohcSend reestablishResetsUdc := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesUdc_or_reestablishResetsEhcSend : Apart reestablishContinuesUdc reestablishResetsEhcSend := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesUdc_or_reestablishResetsRohcSend : Apart reestablishContinuesUdc reestablishResetsRohcSend := ⟨fun x h k => by simp_all⟩
theorem reestablishContinuesUdc_or_reestablishResetsUdc : Apart reestablishContinuesUdc reestablishResetsUdc := ⟨fun x h k => by simp_all⟩
theorem reestablishDelivers_or_reestablishKeepsReordering : Apart reestablishDelivers reestablishKeepsReordering := ⟨fun x h k => by simp_all [ReceptionReset.empties, BearerKind.isSrb]⟩
theorem reestablishDelivers_or_releaseDelivers : Apart reestablishDelivers releaseDelivers := ⟨fun x h k => by simp_all⟩
theorem reestablishDelivers_or_suspendDelivers : Apart reestablishDelivers suspendDelivers := ⟨fun x h k => by simp_all⟩
theorem reestablishKeepsReceive_or_reestablishResetsReceive : Apart reestablishKeepsReceive reestablishResetsReceive := ⟨fun x h k => by grind [PdcpConfig.amDrb, PdcpConfig.umDrb, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem reestablishKeepsReceive_or_suspendKeepsMrb : Apart reestablishKeepsReceive suspendKeepsMrb := ⟨fun x h k => by simp_all⟩
theorem reestablishKeepsReceive_or_suspendResetsReceive : Apart reestablishKeepsReceive suspendResetsReceive := ⟨fun x h k => by simp_all⟩
theorem reestablishKeepsReordering_or_releaseDelivers : Apart reestablishKeepsReordering releaseDelivers := ⟨fun x h k => by simp_all⟩
theorem reestablishKeepsReordering_or_resetStopsReordering : Apart reestablishKeepsReordering resetStopsReordering := ⟨fun x h k => by simp_all⟩
theorem reestablishKeepsReordering_or_suspendDelivers : Apart reestablishKeepsReordering suspendDelivers := ⟨fun x h k => by simp_all⟩
theorem reestablishKeepsTxNext_or_reestablishResetsTxNext : Apart reestablishKeepsTxNext reestablishResetsTxNext := ⟨fun x h k => by simp_all⟩
theorem reestablishKeepsTxNext_or_suspendResetsTxNext : Apart reestablishKeepsTxNext suspendResetsTxNext := ⟨fun x h k => by simp_all⟩
theorem reestablishResetsEhcReceive_or_reestablishResetsRohcReceive : Apart reestablishResetsEhcReceive reestablishResetsRohcReceive := ⟨fun x h k => by simp_all⟩
theorem reestablishResetsEhcSend_or_reestablishResetsRohcSend : Apart reestablishResetsEhcSend reestablishResetsRohcSend := ⟨fun x h k => by simp_all⟩
theorem reestablishResetsEhcSend_or_reestablishResetsUdc : Apart reestablishResetsEhcSend reestablishResetsUdc := ⟨fun x h k => by simp_all⟩
theorem reestablishResetsReceive_or_suspendKeepsMrb : Apart reestablishResetsReceive suspendKeepsMrb := ⟨fun x h k => by simp_all⟩
theorem reestablishResetsReceive_or_suspendResetsReceive : Apart reestablishResetsReceive suspendResetsReceive := ⟨fun x h k => by simp_all⟩
theorem reestablishResetsRohcSend_or_reestablishResetsUdc : Apart reestablishResetsRohcSend reestablishResetsUdc := ⟨fun x h k => by simp_all⟩
theorem reestablishResetsTxNext_or_suspendResetsTxNext : Apart reestablishResetsTxNext suspendResetsTxNext := ⟨fun x h k => by simp_all⟩
theorem reestablishmentSendsAgain_or_switchingSendsAgain : Apart reestablishmentSendsAgain switchingSendsAgain := ⟨fun x h k => by simp_all⟩
theorem relayHasSrap_or_splitBearerLinks : Apart relayHasSrap splitBearerLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
theorem relayHasSrap_or_umMrbLinks : Apart relayHasSrap umMrbLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def relayHasSrap_with_rohcOnlyForData : Agree relayHasSrap rohcOnlyForData := ⟨{ bearer := .srb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }] }, by decide +kernel⟩
def relayHasSrap_with_shortSnForSrbs : Agree relayHasSrap shortSnForSrbs := ⟨{ bearer := .srb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }] }, by decide +kernel⟩
def relayHasSrap_with_udcOnlyForDrb : Agree relayHasSrap udcOnlyForDrb := ⟨{ bearer := .mrb, relay := .u2n, links := [{ kind := .am, target := false }, { kind := .srap, target := false }] }, by decide +kernel⟩
theorem releaseDelivers_or_resetStopsReordering : Apart releaseDelivers resetStopsReordering := ⟨fun x h k => by simp_all⟩
theorem releaseDelivers_or_suspendDelivers : Apart releaseDelivers suspendDelivers := ⟨fun x h k => by simp_all⟩
theorem releaseForgetsAll_or_srbForgetsAll : Apart releaseForgetsAll srbForgetsAll := ⟨fun x h k => by simp_all⟩
theorem releaseForgetsAll_or_suspendForgetsPdus : Apart releaseForgetsAll suspendForgetsPdus := ⟨fun x h k => by simp_all⟩
def resetIsNotSent_with_resubmitsInOrder : Agree resetIsNotSent resubmitsInOrder := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def resetIsNotSent_with_resubmitsOnlyWhatIsDue : Agree resetIsNotSent resubmitsOnlyWhatIsDue := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
def resetIsNotSent_with_resubmittedKeepsCount : Agree resetIsNotSent resubmittedKeepsCount := ⟨{ snBits := 12, sn := 5, sdu := true, origin := .again, dropped := none, lost := [.expired, .reported, .confirmed, .asked, .reset], low := 5, high := 5, due := [5], why := .recovery, extraLink := false, sameAsBefore := true, passedBy := 0 }, by decide +kernel⟩
theorem restoresFromContext_or_takesFullHeader : Apart restoresFromContext takesFullHeader := ⟨fun x h k => by simp_all⟩
theorem resubmitsBeforeNew_or_resubmitsInOrder : Apart resubmitsBeforeNew resubmitsInOrder := ⟨fun x h k => by simp_all⟩
theorem resubmitsBeforeNew_or_resubmitsOnlyWhatIsDue : Apart resubmitsBeforeNew resubmitsOnlyWhatIsDue := ⟨fun x h k => by simp_all⟩
theorem resubmitsBeforeNew_or_resubmittedKeepsCount : Apart resubmitsBeforeNew resubmittedKeepsCount := ⟨fun x h k => by simp_all⟩
def resubmitsInOrder_with_waitingGoInOrder : Agree resubmitsInOrder waitingGoInOrder := ⟨{ sn := 3, low := 3, high := 3, due := [3, 4] }, by decide +kernel⟩
theorem resubmitsOnlyWhatIsDue_or_waitingGoInOrder : Apart resubmitsOnlyWhatIsDue waitingGoInOrder := ⟨fun x h k => by simp_all⟩
theorem resubmittedKeepsCount_or_waitingGoInOrder : Apart resubmittedKeepsCount waitingGoInOrder := ⟨fun x h k => by simp_all⟩
theorem retransmissionTimeIndicated_or_retransmissionTimeOnlyThen : Apart retransmissionTimeIndicated retransmissionTimeOnlyThen := ⟨fun x h k => by simp_all [RemainingTimeTold.met, RemainingTimeTold.below]⟩
def rohcCidWithinMax_with_rohcReservesCid : Agree rohcCidWithinMax rohcReservesCid := ⟨{ profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 3, cid := some 3 }, by decide +kernel⟩
def rohcCidWithinMax_with_usesAllowedProfiles : Agree rohcCidWithinMax usesAllowedProfiles := ⟨{ profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 3, cid := some 3 }, by decide +kernel⟩
def rohcCompresses_with_udcCompresses : Agree rohcCompresses udcCompresses := ⟨{ sending := true, sidelink := false, rohc := true, ehc := true, udc := true, sdapControl := false, carriesIp := true, type := some (.ip), steps := [.rohc, .ehc, .udc] }, by decide +kernel⟩
theorem rohcFeedbackDelivered_or_udcFeedbackDelivered : Apart rohcFeedbackDelivered udcFeedbackDelivered := ⟨fun x h k => by simp_all⟩
theorem rohcFeedbackFormat_or_statusFormat : Apart rohcFeedbackFormat statusFormat := ⟨fun x h k => by simp_all⟩
theorem rohcFeedbackFormat_or_udcFeedbackFormat : Apart rohcFeedbackFormat udcFeedbackFormat := ⟨fun x h k => by simp_all⟩
theorem rohcOnlyForData_or_umMrbLinks : Apart rohcOnlyForData umMrbLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def rohcOnlyForData_with_splitBearerLinks : Agree rohcOnlyForData splitBearerLinks := ⟨{ bearer := .srb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true }, by decide +kernel⟩
def rohcReservesCid_with_usesAllowedProfiles : Agree rohcReservesCid usesAllowedProfiles := ⟨{ ehc := false, maxCid := some 15, profiles := [1], large := some false, profile := some 1, segments := some false, contexts := some 2, cid := none }, by decide +kernel⟩
theorem rxDelivAsConfigured_or_rxDelivFromFirstPdu : Apart rxDelivAsConfigured rxDelivFromFirstPdu := ⟨fun x h k => by simp_all⟩
theorem rxDelivAsConfigured_or_rxDelivFromZero : Apart rxDelivAsConfigured rxDelivFromZero := ⟨fun x h k => by simp_all⟩
theorem rxDelivAsConfigured_or_rxNextFromFirstPdu : Apart rxDelivAsConfigured rxNextFromFirstPdu := ⟨fun x h k => by simp_all⟩
theorem rxDelivAsConfigured_or_rxNextFromZero : Apart rxDelivAsConfigured rxNextFromZero := ⟨fun x h k => by simp_all⟩
theorem rxDelivFromFirstPdu_or_rxDelivFromZero : Apart rxDelivFromFirstPdu rxDelivFromZero := ⟨fun x h k => by simp_all [InitialCount.continued, PdcpConfig.startsFromFirst, PdcpConfig.mrbFromFirst, PdcpConfig.sidelinkFromFirst, BearerKind.isSrb, BearerKind.isSidelink]⟩
theorem rxDelivFromFirstPdu_or_rxNextFromFirstPdu : Apart rxDelivFromFirstPdu rxNextFromFirstPdu := ⟨fun x h k => by simp_all⟩
theorem rxDelivFromFirstPdu_or_rxNextFromZero : Apart rxDelivFromFirstPdu rxNextFromZero := ⟨fun x h k => by simp_all⟩
theorem rxDelivFromZero_or_rxNextFromFirstPdu : Apart rxDelivFromZero rxNextFromFirstPdu := ⟨fun x h k => by simp_all⟩
theorem rxDelivFromZero_or_rxNextFromZero : Apart rxDelivFromZero rxNextFromZero := ⟨fun x h k => by simp_all⟩
theorem rxDelivFromZero_or_txNextFromZero : Apart rxDelivFromZero txNextFromZero := ⟨fun x h k => by simp_all⟩
theorem rxNextFromFirstPdu_or_rxNextFromZero : Apart rxNextFromFirstPdu rxNextFromZero := ⟨fun x h k => by simp_all⟩
theorem rxNextFromZero_or_txNextFromZero : Apart rxNextFromZero txNextFromZero := ⟨fun x h k => by simp_all⟩
def sduTypeIsRight_with_shortDrbFormat : Agree sduTypeIsRight shortDrbFormat := ⟨{ format := .drbShort, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := true }, by decide +kernel⟩
def sduTypeIsRight_with_sidelinkSrbFormat : Agree sduTypeIsRight sidelinkSrbFormat := ⟨{ format := .sidelinkSrb, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := true }, by decide +kernel⟩
def sduTypeIsRight_with_srbAlwaysHasMac : Agree sduTypeIsRight srbAlwaysHasMac := ⟨{ format := .srb, length := 7, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := true, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := true }, by decide +kernel⟩
def sduTypeIsRight_with_srbFormat : Agree sduTypeIsRight srbFormat := ⟨{ format := .srb, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := false, sidelinkDrb := true }, by decide +kernel⟩
theorem securityCommandNotCiphered_or_sidelinkBearerInput : Apart securityCommandNotCiphered sidelinkBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem securityCommandNotCiphered_or_sidelinkDirection : Apart securityCommandNotCiphered sidelinkDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem securityCommandNotCiphered_or_sidelinkKeys : Apart securityCommandNotCiphered sidelinkKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem securityCommandNotCiphered_or_sidelinkSrb0NotProtected : Apart securityCommandNotCiphered sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem securityCommandNotCiphered_or_someBearersNotProtected : Apart securityCommandNotCiphered someBearersNotProtected := ⟨fun x h k => by simp_all⟩
theorem securityCommandNotCiphered_or_u2uBearerInput : Apart securityCommandNotCiphered u2uBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem securityCommandNotCiphered_or_usesConfiguredAlgorithm : Apart securityCommandNotCiphered usesConfiguredAlgorithm := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem securityCommandNotCiphered_or_usesCount : Apart securityCommandNotCiphered usesCount := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem securityCommandNotCiphered_or_uuBearerInput : Apart securityCommandNotCiphered uuBearerInput := ⟨fun x h k => by simp_all⟩
theorem securityCommandNotCiphered_or_uuCipheringKeys : Apart securityCommandNotCiphered uuCipheringKeys := ⟨fun x h k => by simp_all⟩
theorem securityCommandNotCiphered_or_uuDirection : Apart securityCommandNotCiphered uuDirection := ⟨fun x h k => by simp_all⟩
theorem securityCommandNotCiphered_or_uuIntegrityKeys : Apart securityCommandNotCiphered uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
def securityCommandNotCiphered_with_sidelinkSrb0NotCiphered : Agree securityCommandNotCiphered sidelinkSrb0NotCiphered := ⟨{ config := { bearer := .slSrb0 }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := true, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
def securityCommandNotCiphered_with_someBearersNotCiphered : Agree securityCommandNotCiphered someBearersNotCiphered := ⟨{ config := { bearer := .slSrb4 }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := true, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := none }, by decide +kernel⟩
theorem setsRxReord_or_startsReorderingOnlyThen : Apart setsRxReord startsReorderingOnlyThen := ⟨fun x h k => by simp_all⟩
theorem shortDrbFormat_or_shortSidelinkFormat : Apart shortDrbFormat shortSidelinkFormat := ⟨fun x h k => by simp_all⟩
theorem shortDrbFormat_or_sidelinkSrbFormat : Apart shortDrbFormat sidelinkSrbFormat := ⟨fun x h k => by simp_all⟩
theorem shortDrbFormat_or_srbAlwaysHasMac : Apart shortDrbFormat srbAlwaysHasMac := ⟨fun x h k => by simp_all⟩
theorem shortDrbFormat_or_srbFormat : Apart shortDrbFormat srbFormat := ⟨fun x h k => by simp_all⟩
def shortDrbFormat_with_unprotectedHasNoSession : Agree shortDrbFormat unprotectedHasNoSession := ⟨{ format := .drbShort, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem shortSidelinkFormat_or_sidelinkSrbFormat : Apart shortSidelinkFormat sidelinkSrbFormat := ⟨fun x h k => by simp_all⟩
theorem shortSidelinkFormat_or_srbAlwaysHasMac : Apart shortSidelinkFormat srbAlwaysHasMac := ⟨fun x h k => by simp_all⟩
theorem shortSidelinkFormat_or_srbFormat : Apart shortSidelinkFormat srbFormat := ⟨fun x h k => by simp_all⟩
theorem shortSnForSrbs_or_umMrbLinks : Apart shortSnForSrbs umMrbLinks := ⟨fun x h k => by simp_all [PdcpConfig.direct, PdcpConfig.multiPathSplit, BearerKind.isSrb, BearerKind.isSidelink, BearerKind.isDrb]⟩
def shortSnForSrbs_with_splitBearerLinks : Agree shortSnForSrbs splitBearerLinks := ⟨{ bearer := .srb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true }, by decide +kernel⟩
theorem sidelinkBearerInput_or_sidelinkSrb0NotCiphered : Apart sidelinkBearerInput sidelinkSrb0NotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkBearerInput_or_sidelinkSrb0NotProtected : Apart sidelinkBearerInput sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkBearerInput_or_someBearersNotCiphered : Apart sidelinkBearerInput someBearersNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkBearerInput_or_someBearersNotProtected : Apart sidelinkBearerInput someBearersNotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkBearerInput_or_u2uBearerInput : Apart sidelinkBearerInput u2uBearerInput := ⟨fun x h k => by simp_all⟩
theorem sidelinkBearerInput_or_uuBearerInput : Apart sidelinkBearerInput uuBearerInput := ⟨fun x h k => by simp_all⟩
theorem sidelinkBearerInput_or_uuCipheringKeys : Apart sidelinkBearerInput uuCipheringKeys := ⟨fun x h k => by simp_all⟩
theorem sidelinkBearerInput_or_uuDirection : Apart sidelinkBearerInput uuDirection := ⟨fun x h k => by simp_all⟩
theorem sidelinkBearerInput_or_uuIntegrityKeys : Apart sidelinkBearerInput uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
theorem sidelinkControlToOne_or_sidelinkDuplicates : Apart sidelinkControlToOne sidelinkDuplicates := ⟨fun x h k => by simp_all⟩
theorem sidelinkControlToOne_or_splits : Apart sidelinkControlToOne splits := ⟨fun x h k => by simp_all⟩
theorem sidelinkControlToOne_or_toPrimary : Apart sidelinkControlToOne toPrimary := ⟨fun x h k => by simp_all⟩
theorem sidelinkControlToOne_or_toTheOnlyOne : Apart sidelinkControlToOne toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem sidelinkDirection_or_sidelinkSrb0NotCiphered : Apart sidelinkDirection sidelinkSrb0NotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkDirection_or_sidelinkSrb0NotProtected : Apart sidelinkDirection sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkDirection_or_someBearersNotCiphered : Apart sidelinkDirection someBearersNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkDirection_or_someBearersNotProtected : Apart sidelinkDirection someBearersNotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkDirection_or_uuBearerInput : Apart sidelinkDirection uuBearerInput := ⟨fun x h k => by simp_all⟩
theorem sidelinkDirection_or_uuCipheringKeys : Apart sidelinkDirection uuCipheringKeys := ⟨fun x h k => by simp_all⟩
theorem sidelinkDirection_or_uuDirection : Apart sidelinkDirection uuDirection := ⟨fun x h k => by simp_all⟩
theorem sidelinkDirection_or_uuIntegrityKeys : Apart sidelinkDirection uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
def sidelinkDirection_with_u2uBearerInput : Agree sidelinkDirection u2uBearerInput := ⟨{ config := { bearer := .slSrb1, relay := .u2u }, step := .ciphering, sending := true, configured := some { algorithm := 1, key := 1 }, active := true, control := false, command := false, sn := 5, count := some 5, length := 12, header := 2, sdap := 0, mac := 0, rekeyed := false, use := some { algorithm := { algorithm := 1, key := 1 }, name := .nrpek, count := 5, bearer := 1, direction := 0, first := 2, stop := 12 } }, by decide +kernel⟩
theorem sidelinkDuplicates_or_splits : Apart sidelinkDuplicates splits := ⟨fun x h k => by simp_all⟩
theorem sidelinkDuplicates_or_toPrimary : Apart sidelinkDuplicates toPrimary := ⟨fun x h k => by simp_all⟩
theorem sidelinkDuplicates_or_toTheOnlyOne : Apart sidelinkDuplicates toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem sidelinkKeys_or_sidelinkSrb0NotCiphered : Apart sidelinkKeys sidelinkSrb0NotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkKeys_or_sidelinkSrb0NotProtected : Apart sidelinkKeys sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkKeys_or_someBearersNotCiphered : Apart sidelinkKeys someBearersNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkKeys_or_someBearersNotProtected : Apart sidelinkKeys someBearersNotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkKeys_or_uuBearerInput : Apart sidelinkKeys uuBearerInput := ⟨fun x h k => by simp_all⟩
theorem sidelinkKeys_or_uuCipheringKeys : Apart sidelinkKeys uuCipheringKeys := ⟨fun x h k => by simp_all⟩
theorem sidelinkKeys_or_uuDirection : Apart sidelinkKeys uuDirection := ⟨fun x h k => by simp_all⟩
theorem sidelinkKeys_or_uuIntegrityKeys : Apart sidelinkKeys uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
theorem sidelinkSrb0NotCiphered_or_sidelinkSrb0NotProtected : Apart sidelinkSrb0NotCiphered sidelinkSrb0NotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotCiphered_or_someBearersNotCiphered : Apart sidelinkSrb0NotCiphered someBearersNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkSrb0NotCiphered_or_someBearersNotProtected : Apart sidelinkSrb0NotCiphered someBearersNotProtected := ⟨fun x h k => by simp_all⟩
theorem sidelinkSrb0NotCiphered_or_u2uBearerInput : Apart sidelinkSrb0NotCiphered u2uBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkSrb0NotCiphered_or_usesConfiguredAlgorithm : Apart sidelinkSrb0NotCiphered usesConfiguredAlgorithm := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkSrb0NotCiphered_or_usesCount : Apart sidelinkSrb0NotCiphered usesCount := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkSrb0NotCiphered_or_uuBearerInput : Apart sidelinkSrb0NotCiphered uuBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkSrb0NotCiphered_or_uuCipheringKeys : Apart sidelinkSrb0NotCiphered uuCipheringKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkSrb0NotCiphered_or_uuDirection : Apart sidelinkSrb0NotCiphered uuDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem sidelinkSrb0NotCiphered_or_uuIntegrityKeys : Apart sidelinkSrb0NotCiphered uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
theorem sidelinkSrb0NotProtected_or_someBearersNotCiphered : Apart sidelinkSrb0NotProtected someBearersNotCiphered := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotProtected_or_someBearersNotProtected : Apart sidelinkSrb0NotProtected someBearersNotProtected := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotProtected_or_u2uBearerInput : Apart sidelinkSrb0NotProtected u2uBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotProtected_or_usesConfiguredAlgorithm : Apart sidelinkSrb0NotProtected usesConfiguredAlgorithm := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotProtected_or_usesCount : Apart sidelinkSrb0NotProtected usesCount := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotProtected_or_uuBearerInput : Apart sidelinkSrb0NotProtected uuBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotProtected_or_uuCipheringKeys : Apart sidelinkSrb0NotProtected uuCipheringKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotProtected_or_uuDirection : Apart sidelinkSrb0NotProtected uuDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrb0NotProtected_or_uuIntegrityKeys : Apart sidelinkSrb0NotProtected uuIntegrityKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.isDrb]⟩
theorem sidelinkSrbFormat_or_srbAlwaysHasMac : Apart sidelinkSrbFormat srbAlwaysHasMac := ⟨fun x h k => by simp_all⟩
theorem sidelinkSrbFormat_or_srbFormat : Apart sidelinkSrbFormat srbFormat := ⟨fun x h k => by simp_all⟩
def sidelinkSrbFormat_with_unprotectedHasNoSession : Agree sidelinkSrbFormat unprotectedHasNoSession := ⟨{ format := .sidelinkSrb, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem sidelinkTriggersStatus_or_statusOnlyWhenTriggered : Apart sidelinkTriggersStatus statusOnlyWhenTriggered := ⟨fun x h k => by simp_all [StatusTrigger.asked]⟩
theorem sidelinkTriggersStatus_or_umDrbTriggersStatus : Apart sidelinkTriggersStatus umDrbTriggersStatus := ⟨fun x h k => by simp_all⟩
theorem someBearersNotCiphered_or_someBearersNotProtected : Apart someBearersNotCiphered someBearersNotProtected := ⟨fun x h k => by simp_all⟩
theorem someBearersNotCiphered_or_u2uBearerInput : Apart someBearersNotCiphered u2uBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotCiphered_or_usesConfiguredAlgorithm : Apart someBearersNotCiphered usesConfiguredAlgorithm := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotCiphered_or_usesCount : Apart someBearersNotCiphered usesCount := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotCiphered_or_uuBearerInput : Apart someBearersNotCiphered uuBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotCiphered_or_uuCipheringKeys : Apart someBearersNotCiphered uuCipheringKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotCiphered_or_uuDirection : Apart someBearersNotCiphered uuDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotCiphered_or_uuIntegrityKeys : Apart someBearersNotCiphered uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
theorem someBearersNotProtected_or_u2uBearerInput : Apart someBearersNotProtected u2uBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotProtected_or_usesConfiguredAlgorithm : Apart someBearersNotProtected usesConfiguredAlgorithm := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotProtected_or_usesCount : Apart someBearersNotProtected usesCount := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotProtected_or_uuBearerInput : Apart someBearersNotProtected uuBearerInput := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotProtected_or_uuCipheringKeys : Apart someBearersNotProtected uuCipheringKeys := ⟨fun x h k => by simp_all⟩
theorem someBearersNotProtected_or_uuDirection : Apart someBearersNotProtected uuDirection := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem someBearersNotProtected_or_uuIntegrityKeys : Apart someBearersNotProtected uuIntegrityKeys := ⟨fun x h k => by simp_all [SecurityApplied.never, SecurityApplied.applied, SecurityApplied.needed, PdcpConfig.plainSidelink, BearerKind.isSidelink, BearerKind.isSrb, BearerKind.sidelinkNumber]⟩
theorem splitBearerLinks_or_umMrbLinks : Apart splitBearerLinks umMrbLinks := ⟨fun x h k => by simp_all⟩
def splitBearerLinks_with_udcOnlyForDrb : Agree splitBearerLinks udcOnlyForDrb := ⟨{ bearer := .srb, links := [{ kind := .am, target := false }, { kind := .am, target := false }], split := true }, by decide +kernel⟩
theorem splits_or_toPrimary : Apart splits toPrimary := ⟨fun x h k => by simp_all⟩
theorem splits_or_toTheOnlyOne : Apart splits toTheOnlyOne := ⟨fun x h k => by simp_all⟩
def srbAlwaysHasMac_with_unprotectedHasNoSession : Agree srbAlwaysHasMac unprotectedHasNoSession := ⟨{ format := .srb, length := 7, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := true, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem srbForgetsAll_or_suspendForgetsPdus : Apart srbForgetsAll suspendForgetsPdus := ⟨fun x h k => by simp_all⟩
def srbFormat_with_unprotectedHasNoSession : Agree srbFormat unprotectedHasNoSession := ⟨{ format := .srb, length := 3, header := { dc := some 1, type := none, reserved := 0, sn := 5, session := none, length := 2 }, mac := false, integrity := false, last := [0, 0, 0, 0], sduLength := some 1, type := none, unprotected := true, sidelinkDrb := false }, by decide +kernel⟩
theorem startsDiscardTimer_or_startsLowImportanceTimer : Apart startsDiscardTimer startsLowImportanceTimer := ⟨fun x h k => by simp_all⟩
theorem startsDiscardTimer_or_startsNoDiscardTimer : Apart startsDiscardTimer startsNoDiscardTimer := ⟨fun x h k => by simp_all⟩
theorem startsLowImportanceTimer_or_startsNoDiscardTimer : Apart startsLowImportanceTimer startsNoDiscardTimer := ⟨fun x h k => by simp_all⟩
def startsReorderingOnlyThen_with_stopsReordering : Agree startsReorderingOnlyThen stopsReordering := ⟨{ deliv := 2, next := 2, reord := 2, timer := some { was := true, stopped := true, started := false }, reordAfter := none }, by decide +kernel⟩
theorem startsReordering_or_startsReorderingOnlyThen : Apart startsReordering startsReorderingOnlyThen := ⟨fun x h k => by simp_all⟩
theorem statusFormat_or_udcFeedbackFormat : Apart statusFormat udcFeedbackFormat := ⟨fun x h k => by simp_all⟩
theorem statusOnlyWhenTriggered_or_umDrbTriggersStatus : Apart statusOnlyWhenTriggered umDrbTriggersStatus := ⟨fun x h k => by simp_all [StatusTrigger.asked]⟩
theorem suspendKeepsMrb_or_suspendResetsReceive : Apart suspendKeepsMrb suspendResetsReceive := ⟨fun x h k => by simp_all⟩
theorem thresholdHasNoOther_or_volumeHasControlPdus : Apart thresholdHasNoOther volumeHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem thresholdHasNoOther_or_volumeHasNothingElse : Apart thresholdHasNoOther volumeHasNothingElse := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem thresholdHasNoOther_or_volumeHasRetransmissions : Apart thresholdHasNoOther volumeHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem thresholdHasNoOther_or_volumeHasUnsent : Apart thresholdHasNoOther volumeHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem thresholdHasUnsent_or_volumeHasControlPdus : Apart thresholdHasUnsent volumeHasControlPdus := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem thresholdHasUnsent_or_volumeHasNothingElse : Apart thresholdHasUnsent volumeHasNothingElse := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem thresholdHasUnsent_or_volumeHasRetransmissions : Apart thresholdHasUnsent volumeHasRetransmissions := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem thresholdHasUnsent_or_volumeHasUnsent : Apart thresholdHasUnsent volumeHasUnsent := ⟨fun x h k => by simp_all [VolumeCount.threshold]⟩
theorem toPrimary_or_toTheOnlyOne : Apart toPrimary toTheOnlyOne := ⟨fun x h k => by simp_all⟩
theorem triggersGapOnlyThen_or_triggersGapReport : Apart triggersGapOnlyThen triggersGapReport := ⟨fun x h k => by simp_all⟩
theorem u2uBearerInput_or_uuBearerInput : Apart u2uBearerInput uuBearerInput := ⟨fun x h k => by simp_all⟩
theorem u2uBearerInput_or_uuCipheringKeys : Apart u2uBearerInput uuCipheringKeys := ⟨fun x h k => by simp_all⟩
theorem u2uBearerInput_or_uuDirection : Apart u2uBearerInput uuDirection := ⟨fun x h k => by simp_all⟩
theorem u2uBearerInput_or_uuIntegrityKeys : Apart u2uBearerInput uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
theorem udcChecksumIsRight_or_udcUncompressedPacket : Apart udcChecksumIsRight udcUncompressedPacket := ⟨fun x h k => by simp_all⟩
theorem udcRemovesFlushBytes_or_udcUncompressedPacket : Apart udcRemovesFlushBytes udcUncompressedPacket := ⟨fun x h k => by simp_all⟩
theorem udcSaysNoReset_or_udcSaysReset : Apart udcSaysNoReset udcSaysReset := ⟨fun x h k => by simp_all⟩
theorem udcSaysNoReset_or_udcUncompressedPacket : Apart udcSaysNoReset udcUncompressedPacket := ⟨fun x h k => by simp_all⟩
theorem udcSaysReset_or_udcUncompressedPacket : Apart udcSaysReset udcUncompressedPacket := ⟨fun x h k => by simp_all⟩
theorem udcStaticHuffman_or_udcUncompressedPacket : Apart udcStaticHuffman udcUncompressedPacket := ⟨fun x h k => by simp_all⟩
theorem uuCipheringKeys_or_uuIntegrityKeys : Apart uuCipheringKeys uuIntegrityKeys := ⟨fun x h k => by simp_all⟩
theorem volumeNotToTarget_or_volumeToBoth : Apart volumeNotToTarget volumeToBoth := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeNotToTarget_or_volumeToBothPaths : Apart volumeNotToTarget volumeToBothPaths := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeNotToTarget_or_volumeToDuplicates : Apart volumeNotToTarget volumeToDuplicates := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeNotToTarget_or_volumeToPrimary : Apart volumeNotToTarget volumeToPrimary := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeNotToTarget_or_volumeToPrimaryAlone : Apart volumeNotToTarget volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem volumeNotToTarget_or_volumeToSource : Apart volumeNotToTarget volumeToSource := ⟨fun x h k => by simp_all⟩
theorem volumeNotToTarget_or_volumeToTarget : Apart volumeNotToTarget volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem volumeNotToTarget_or_volumeZeroBesideBoth : Apart volumeNotToTarget volumeZeroBesideBoth := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeNotToTarget_or_volumeZeroBesidePaths : Apart volumeNotToTarget volumeZeroBesidePaths := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeNotToTarget_or_volumeZeroToDeactivated : Apart volumeNotToTarget volumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeNotToTarget_or_volumeZeroToOthers : Apart volumeNotToTarget volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem volumeToBothPaths_or_volumeToDuplicates : Apart volumeToBothPaths volumeToDuplicates := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBothPaths_or_volumeToPrimary : Apart volumeToBothPaths volumeToPrimary := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBothPaths_or_volumeToPrimaryAlone : Apart volumeToBothPaths volumeToPrimaryAlone := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBothPaths_or_volumeToSource : Apart volumeToBothPaths volumeToSource := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBothPaths_or_volumeToTarget : Apart volumeToBothPaths volumeToTarget := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBothPaths_or_volumeZeroBesideBoth : Apart volumeToBothPaths volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem volumeToBothPaths_or_volumeZeroBesidePaths : Apart volumeToBothPaths volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem volumeToBothPaths_or_volumeZeroToDeactivated : Apart volumeToBothPaths volumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBothPaths_or_volumeZeroToOthers : Apart volumeToBothPaths volumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBoth_or_volumeToBothPaths : Apart volumeToBoth volumeToBothPaths := ⟨fun x h k => by simp_all⟩
theorem volumeToBoth_or_volumeToDuplicates : Apart volumeToBoth volumeToDuplicates := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBoth_or_volumeToPrimary : Apart volumeToBoth volumeToPrimary := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBoth_or_volumeToPrimaryAlone : Apart volumeToBoth volumeToPrimaryAlone := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBoth_or_volumeToSource : Apart volumeToBoth volumeToSource := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBoth_or_volumeToTarget : Apart volumeToBoth volumeToTarget := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBoth_or_volumeZeroBesideBoth : Apart volumeToBoth volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem volumeToBoth_or_volumeZeroBesidePaths : Apart volumeToBoth volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem volumeToBoth_or_volumeZeroToDeactivated : Apart volumeToBoth volumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToBoth_or_volumeZeroToOthers : Apart volumeToBoth volumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToDuplicates_or_volumeToPrimary : Apart volumeToDuplicates volumeToPrimary := ⟨fun x h k => by simp_all⟩
theorem volumeToDuplicates_or_volumeToPrimaryAlone : Apart volumeToDuplicates volumeToPrimaryAlone := ⟨fun x h k => by simp_all⟩
theorem volumeToDuplicates_or_volumeToSource : Apart volumeToDuplicates volumeToSource := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToDuplicates_or_volumeToTarget : Apart volumeToDuplicates volumeToTarget := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToDuplicates_or_volumeZeroBesideBoth : Apart volumeToDuplicates volumeZeroBesideBoth := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToDuplicates_or_volumeZeroBesidePaths : Apart volumeToDuplicates volumeZeroBesidePaths := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToDuplicates_or_volumeZeroToDeactivated : Apart volumeToDuplicates volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem volumeToDuplicates_or_volumeZeroToOthers : Apart volumeToDuplicates volumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToPrimaryAlone_or_volumeToSource : Apart volumeToPrimaryAlone volumeToSource := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimaryAlone_or_volumeToTarget : Apart volumeToPrimaryAlone volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimaryAlone_or_volumeZeroBesideBoth : Apart volumeToPrimaryAlone volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimaryAlone_or_volumeZeroBesidePaths : Apart volumeToPrimaryAlone volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimaryAlone_or_volumeZeroToDeactivated : Apart volumeToPrimaryAlone volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimaryAlone_or_volumeZeroToOthers : Apart volumeToPrimaryAlone volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimary_or_volumeToPrimaryAlone : Apart volumeToPrimary volumeToPrimaryAlone := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToPrimary_or_volumeToSource : Apart volumeToPrimary volumeToSource := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToPrimary_or_volumeToTarget : Apart volumeToPrimary volumeToTarget := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToPrimary_or_volumeZeroBesideBoth : Apart volumeToPrimary volumeZeroBesideBoth := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimary_or_volumeZeroBesidePaths : Apart volumeToPrimary volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimary_or_volumeZeroToDeactivated : Apart volumeToPrimary volumeZeroToDeactivated := ⟨fun x h k => by simp_all⟩
theorem volumeToPrimary_or_volumeZeroToOthers : Apart volumeToPrimary volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem volumeToSource_or_volumeToTarget : Apart volumeToSource volumeToTarget := ⟨fun x h k => by simp_all⟩
theorem volumeToSource_or_volumeZeroBesideBoth : Apart volumeToSource volumeZeroBesideBoth := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToSource_or_volumeZeroBesidePaths : Apart volumeToSource volumeZeroBesidePaths := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToSource_or_volumeZeroToDeactivated : Apart volumeToSource volumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToSource_or_volumeZeroToOthers : Apart volumeToSource volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem volumeToTarget_or_volumeZeroBesideBoth : Apart volumeToTarget volumeZeroBesideBoth := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToTarget_or_volumeZeroBesidePaths : Apart volumeToTarget volumeZeroBesidePaths := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToTarget_or_volumeZeroToDeactivated : Apart volumeToTarget volumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeToTarget_or_volumeZeroToOthers : Apart volumeToTarget volumeZeroToOthers := ⟨fun x h k => by simp_all⟩
theorem volumeZeroBesideBoth_or_volumeZeroBesidePaths : Apart volumeZeroBesideBoth volumeZeroBesidePaths := ⟨fun x h k => by simp_all⟩
theorem volumeZeroBesideBoth_or_volumeZeroToDeactivated : Apart volumeZeroBesideBoth volumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeZeroBesideBoth_or_volumeZeroToOthers : Apart volumeZeroBesideBoth volumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeZeroBesidePaths_or_volumeZeroToDeactivated : Apart volumeZeroBesidePaths volumeZeroToDeactivated := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeZeroBesidePaths_or_volumeZeroToOthers : Apart volumeZeroBesidePaths volumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem volumeZeroToDeactivated_or_volumeZeroToOthers : Apart volumeZeroToDeactivated volumeZeroToOthers := ⟨fun x h k => by simp_all [VolumeTold.much, VolumeTold.little]⟩
theorem allLinksDeactivated_or_linksOffKeepsDrbOff : Apart allLinksDeactivated linksOffKeepsDrbOff := ⟨fun x h k => by simp_all⟩
theorem drbActivated_or_linksOffKeepsDrbOff : Apart drbActivated linksOffKeepsDrbOff := ⟨fun x h k => by simp_all⟩
theorem drbDeactivated_or_linksOffKeepsDrbOff : Apart drbDeactivated linksOffKeepsDrbOff := ⟨fun x h k => by simp_all⟩
theorem duplicationUnchanged_or_linksOffKeepsDrbOff : Apart duplicationUnchanged linksOffKeepsDrbOff := ⟨fun x h k => by simp_all⟩
theorem linksActivated_or_linksOffKeepsDrbOff : Apart linksActivated linksOffKeepsDrbOff := ⟨fun x h k => by simp_all⟩
theorem linksOffKeepsDrbOff_or_srbDuplicates : Apart linksOffKeepsDrbOff srbDuplicates := ⟨fun x h k => by simp_all⟩

end FiveG.NrPdcp
