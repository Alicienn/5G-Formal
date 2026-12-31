import FiveG.NrPdcp.Compression

/-! The subjects of NR PDCP (38.323), each with a course of events where all its rules are at work. -/
namespace FiveG.NrPdcp
open FiveG.NrRlc (Octets)

/-- Ciphering and integrity protection with two algorithms and keys. -/
def bothFunctions : SecuritySet := ⟨some ⟨1, 1⟩, some ⟨2, 2⟩⟩
/-- What goes into the two algorithms for a user plane PDU of the RB 1: `n` octets, of which the last four are the MAC-I, with a header of two octets. -/
def upCiphering (count direction n : Nat) (sdap : Nat := 0) : PdcpAct := .protects .ciphering (some ⟨⟨1, 1⟩, .upEnc, count, 0, direction, 2 + sdap, n⟩)
def upIntegrity (count direction n : Nat) : PdcpAct := .protects .integrity (some ⟨⟨2, 2⟩, .upInt, count, 0, direction, 0, n - 4⟩)
def twoAm : List LowerLink := [{ kind := .am }, { kind := .am }]
def aDrb : PdcpConfig := { bearer := .drb }
def anSrb : PdcpConfig := { bearer := .srb, channel := .dcch }
/-- A PDU of a DRB with an SN of 12 bits. -/
def drbPdu (sn : Nat) (data : Octets) (mac : Octets := []) : Octets := dataPdu aDrb 12 sn data mac
def srbPdu (sn : Nat) (data : Octets) : Octets := dataPdu anSrb 12 sn data

/-- A protected DRB: SDUs with each kind of discard timer, one of them behind an SDAP header, and an SRB without integrity protection. -/
def sendingScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with security := bothFunctions, discardTimer := true, lowImportanceTimer := true, sdapSend := true, sdapReceive := true }, .exists_ true, .initially .txNext 0, .initially .rxNext 0, .initially .rxDeliv 0,
    .maintains CountVariable.all, .maintainsTimers PdcpTimer.all, .serves 1 1,
    .sduFromAbove 1 [0x81, 2, 3] {}, .timerOf 1 (some .discard), .associates 1 0, .has .txNext 1, .submits 0 (drbPdu 0 [0x81, 2, 3] [9, 9, 9, 9]), .carries 1, .processes [.integrity, .ciphering], upCiphering 0 0 9 1, upIntegrity 0 0 9, .computesMacI [9, 9, 9, 9],
    .lowImportanceDiscard true, .sduFromAbove 2 [0x81, 5] { pduSet := some 1, lowImportance := true }, .timerOf 2 (some .discardLowImportance), .restartsTimerOf 1 false, .submits 0 (drbPdu 1 [0x81, 5] [9, 9, 9, 8]), .has .txNext 2,
    .sduFromAbove 3 [0x05] { sdapControl := true }, .timerOf 3 (some .discard), .submits 0 (drbPdu 2 [0x05] [9, 9, 9, 7]), upCiphering 2 0 7 1, .settled]
  ++ story 101 "UE SRB1" [.configured anSrb, .initially .txNext 0, .sduFromAbove 1 [1, 2] {}, .timerOf 1 none, .submits 0 (srbPdu 0 [1, 2]), .protects .integrity none, .settled]
  ++ story 201 "UE DRB2" [.configured { aDrb with sendBits := 18, receiveBits := 18 }, .sduFromAbove 1 [1, 2] {}, .submits 0 (dataPdu aDrb 18 0 [1, 2]), .settled]

def sendingSubject : Subject where
  title := "NR PDCP: sending"
  members := [⟨sendingOrder.watch⟩, ⟨rohcOnlyWhereItIs.watch⟩, ⟨ehcOnlyWhereItIs.watch⟩, ⟨udcOnlyWhereItIs.watch⟩, ⟨srbFormat.watch⟩, ⟨shortDrbFormat.watch⟩,
    ⟨longDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨srbAlwaysHasMac.watch⟩, ⟨macPaddedWithZeros.watch⟩, ⟨macWhenConfigured.watch⟩, ⟨noMacOtherwise.watch⟩,
    ⟨dcSaysData.watch⟩, ⟨cipheringApplied.watch⟩, ⟨integrityApplied.watch⟩, ⟨notAppliedWhenInactive.watch⟩, ⟨usesConfiguredAlgorithm.watch⟩, ⟨usesCount.watch⟩,
    ⟨uuBearerInput.watch⟩, ⟨uuDirection.watch⟩, ⟨uuCipheringKeys.watch⟩, ⟨uuIntegrityKeys.watch⟩, ⟨ciphersData.watch⟩, ⟨protectsHeaderAndData.watch⟩,
    ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨rohcOnlyForData.watch⟩, ⟨ehcOnlyForData.watch⟩, ⟨udcOnlyForDrb.watch⟩, ⟨discardTimersOnlyForDrbs.watch⟩,
    ⟨snLengths.watch⟩, ⟨shortSnForSrbs.watch⟩, ⟨oneBearerEach.watch⟩, ⟨oneEntityEach.watch⟩, ⟨maintainsTxNext.watch⟩, ⟨maintainsReceiveVariables.watch⟩,
    ⟨maintainsDiscardTimers.watch⟩, ⟨maintainsReordering.watch⟩, ⟨variableIn32Bits.watch⟩, ⟨txNextFromZero.watch⟩, ⟨rxNextFromZero.watch⟩, ⟨rxDelivFromZero.watch⟩,
    ⟨establishes.watch⟩, ⟨sduSize.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨plainDataIsSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmitsBeforeNew.watch⟩,
    ⟨waitingGoInOrder.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨incrementsTxNext.watch⟩, ⟨startsLowImportanceTimer.watch⟩, ⟨startsDiscardTimer.watch⟩, ⟨startsNoDiscardTimer.watch⟩,
    ⟨timerNotRestarted.watch⟩, ⟨toTheOnlyOne.watch⟩,
    ⟨macIsCalculated.watch⟩]
  scenario := sendingScenario
  together := Or.inr (by decide +kernel)

/-- A discard timer expires for one SDU, then for a PDU Set; upper layers ask for a discard on an SRB; a PDCP status report confirms SDUs. -/
def discardScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with discardTimer := true, gapReport := true }, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .sduFromAbove 2 [2] {}, .associates 2 1, .sduFromAbove 3 [3] {}, .associates 3 2, .sduFromAbove 4 [4] {}, .associates 4 3,
    .discardExpires 1, .keepsSdu 1 false, .keepsSdu 2 true, .tells 0 (.discard 1) true, .triggers .gapReport false,
    .discardExpires 2, .keepsSdu 2 false, .tells 0 (.discard 2) false, .triggers .gapReport true, .submits 0 (gapReport 1 []), .submits 0 (drbPdu 2 [3]), .submits 0 (drbPdu 3 [4]), .settled]
  ++ story 101 "UE DRB2" [.configured { aDrb with discardTimer := true, pduSetDiscard := true, gapReport := true }, .sduFromAbove 1 [1] { pduSet := some 7 }, .associates 1 0, .sduFromAbove 2 [2] { pduSet := some 7 }, .associates 2 1,
    .sduFromAbove 3 [3] {}, .associates 3 2, .discardExpires 1, .keepsSdu 1 false, .keepsSdu 2 false, .keepsSdu 3 true, .triggers .gapReport true, .submits 0 (gapReport 0 [true]),
    .sduFromAbove 4 [4] { pduSet := some 7 }, .keepsSdu 4 false, .submits 0 (drbPdu 2 [3]), .settled]
  ++ story 201 "UE SRB1" [.configured anSrb, .sduFromAbove 1 [1] {}, .sduFromAbove 2 [2] {}, .discardAsked, .keepsSdu 1 false, .keepsInAll 0, .sduFromAbove 3 [3] {}, .submits 0 (srbPdu 0 [3]), .settled]
  ++ story 301 "UE DRB3" [.configured aDrb, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .sduFromAbove 2 [2] {}, .submits 0 (drbPdu 1 [2]), .sduFromAbove 3 [3] {}, .submits 0 (drbPdu 2 [3]),
    .receives 0 (statusReport 1 [true]), .considersDelivered [1, 3], .keepsSdu 1 false, .keepsSdu 2 true, .keepsSdu 3 false, .tells 0 (.discard 3) true, .sduFromAbove 4 [4] {}, .submits 0 (drbPdu 3 [4]), .settled]

def discardSubject : Subject where
  title := "NR PDCP: SDU discard and SN gap report"
  members := [⟨srbFormat.watch⟩, ⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨srbAlwaysHasMac.watch⟩, ⟨macPaddedWithZeros.watch⟩, ⟨noMacOtherwise.watch⟩,
    ⟨gapReportFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩, ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨rohcOnlyForData.watch⟩,
    ⟨ehcOnlyForData.watch⟩, ⟨udcOnlyForDrb.watch⟩, ⟨discardTimersOnlyForDrbs.watch⟩, ⟨snLengths.watch⟩, ⟨shortSnForSrbs.watch⟩, ⟨sduSize.watch⟩,
    ⟨controlPduSize.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨reportedAreDelivered.watch⟩, ⟨othersAreNotDelivered.watch⟩, ⟨triggersGapReport.watch⟩, ⟨triggersGapOnlyThen.watch⟩,
    ⟨gapReportOnlyIfConfigured.watch⟩, ⟨fdcIsSmallest.watch⟩, ⟨discardBitmapLength.watch⟩, ⟨discardBitmapSaysDiscarded.watch⟩, ⟨discardBitmapSaysOthers.watch⟩, ⟨gapReportIsSubmitted.watch⟩,
    ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨waitingGoInOrder.watch⟩, ⟨discardedIsNotSent.watch⟩, ⟨deliveredIsNotSentAgain.watch⟩,
    ⟨askedDiscardIsNotSent.watch⟩, ⟨resetIsNotSent.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨associatesTxNext.watch⟩, ⟨discardsExpired.watch⟩, ⟨discardsPduSet.watch⟩,
    ⟨discardsReported.watch⟩, ⟨discardsWhenAsked.watch⟩, ⟨keepsOtherSdus.watch⟩, ⟨requestLeavesNothing.watch⟩, ⟨indicatesDiscard.watch⟩, ⟨indicatesDiscardOnlyThen.watch⟩,
    ⟨toTheOnlyOne.watch⟩]
  scenario := discardScenario
  together := Or.inr (by decide +kernel)

/-- SDUs come in order, out of order, twice, too old and corrupted; t-Reordering stops, restarts, expires and is reconfigured. Then a jump of the SN across the reordering window, and delivery out of order. -/
def receivingScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with security := bothFunctions }, .receives 0 (drbPdu 0 [1] [9, 9, 9, 9]), .determines 0, .computesXMac [9, 9, 9, 9], .verified true, .processes [.ciphering, .integrity], upCiphering 0 1 7, upIntegrity 0 1 7, .stores, .indicatesFailure false, .delivers [1], .has .rxNext 1, .has .rxDeliv 1, .runs false,
    .receives 0 (drbPdu 2 [3] [9, 9, 9, 9]), .verified true, .has .rxNext 3, .has .rxReord 3, .starts, .has .rxDeliv 1,
    .receives 0 (drbPdu 4 [5] [9, 9, 9, 9]), .has .rxNext 5, .runs true, .has .rxReord 3,
    .receives 0 (drbPdu 2 [3] [9, 9, 9, 9]), .discards, .receives 0 (drbPdu 0 [1] [9, 9, 9, 9]), .discards, .runs true,
    .receives 0 (drbPdu 1 [2] [9, 9, 9, 8]), .computesXMac [9, 9, 9, 9], .verified false, .indicatesFailure true, .discards, .has .rxNext 5,
    .receives 0 (drbPdu 1 [2] [9, 9, 9, 9]), .delivers [2], .delivers [3], .has .rxDeliv 3, .stops, .starts, .has .rxReord 5,
    .receives 0 (drbPdu 7 [8] [9, 9, 9, 9]), .has .rxNext 8, .reorderingExpires, .delivers [5], .has .rxDeliv 5, .has .rxReord 8, .starts,
    .reorderingChanged, .has .rxReord 8, .stops, .starts, .reorderingExpires, .delivers [8], .has .rxDeliv 8, .runs false, .reorderingChanged, .runs false]
  ++ story 201 "UE DRB2" [.configured { aDrb with continuation := none }, .has .rxNext 4095, .has .rxDeliv 4095, .receives 0 (drbPdu 3 [1]), .determines 4099, .starts, .has .rxReord 4100, .receives 0 (drbPdu 4095 [2]), .determines 4095, .delivers [2], .has .rxDeliv 4096, .runs true,
    .receives 0 (drbPdu 0 [3]), .delivers [3], .receives 0 (drbPdu 4094 [2]), .determines 4094, .discards]
  ++ story 301 "UE DRB3" [.configured { aDrb with outOfOrder := true }, .receives 0 (drbPdu 1 [2]), .delivers [2], .starts, .receives 0 (drbPdu 0 [1]), .delivers [1], .has .rxDeliv 2, .stops]

def receivingSubject : Subject where
  title := "NR PDCP: receiving"
  members := [⟨receivingOrder.watch⟩, ⟨rohcOnlyWhereItIs.watch⟩, ⟨ehcOnlyWhereItIs.watch⟩, ⟨udcOnlyWhereItIs.watch⟩, ⟨cipheringApplied.watch⟩, ⟨integrityApplied.watch⟩,
    ⟨usesConfiguredAlgorithm.watch⟩, ⟨usesCount.watch⟩, ⟨uuBearerInput.watch⟩, ⟨uuDirection.watch⟩, ⟨uuCipheringKeys.watch⟩, ⟨uuIntegrityKeys.watch⟩,
    ⟨ciphersData.watch⟩, ⟨protectsHeaderAndData.watch⟩, ⟨verificationComparesMac.watch⟩, ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨snLengths.watch⟩,
    ⟨variableIn32Bits.watch⟩, ⟨sduSize.watch⟩, ⟨hfnAfter.watch⟩, ⟨hfnBefore.watch⟩, ⟨hfnSame.watch⟩, ⟨failureIsIndicated.watch⟩,
    ⟨onlyFailureIsIndicated.watch⟩, ⟨failureDiscards.watch⟩, ⟨discardsOldOrKnown.watch⟩, ⟨storesTheOthers.watch⟩, ⟨updatesRxNext.watch⟩, ⟨deliversInOrder.watch⟩,
    ⟨deliversNothingEarly.watch⟩, ⟨deliversAtOnce.watch⟩, ⟨updatesRxDeliv.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨stopsReordering.watch⟩, ⟨keepsReordering.watch⟩,
    ⟨startsReordering.watch⟩, ⟨startsReorderingOnlyThen.watch⟩, ⟨setsRxReord.watch⟩, ⟨timerLeftAlone.watch⟩, ⟨expiryDelivers.watch⟩, ⟨expiryUpdatesRxDeliv.watch⟩,
    ⟨expiryStartsAgain.watch⟩, ⟨expiryStartsOnlyThen.watch⟩, ⟨expirySetsRxReord.watch⟩, ⟨reconfiguredSetsRxReord.watch⟩, ⟨reconfiguredRestarts.watch⟩, ⟨reconfiguredIdle.watch⟩,
    ⟨receiveVariablesKept.watch⟩]
  scenario := receivingScenario
  together := Or.inr (by decide +kernel)

/-- SDUs are missing, and a report says that they are discarded. -/
def gapReceptionScenario : List Event :=
  story 1 "gNB DRB1" [.configured { aDrb with atUe := false }, .receives 0 (drbPdu 0 [1]), .delivers [1], .receives 0 (drbPdu 3 [4]), .starts, .has .rxReord 4,
    .receives 0 (gapReport 2 []), .considersDiscarded [2], .has .rxDeliv 1, .runs true,
    .receives 0 (gapReport 1 [false, false, true]), .considersDiscarded [1, 4], .delivers [4], .has .rxDeliv 5, .has .rxNext 5, .stops,
    .receives 0 (gapReport 5 [false, true]), .considersDiscarded [5, 7], .has .rxNext 8, .has .rxDeliv 6, .has .rxReord 8, .starts, .receives 0 (drbPdu 6 [7]), .delivers [7], .has .rxDeliv 8, .stops]

def gapReceptionSubject : Subject where
  title := "NR PDCP: receiving a PDCP SN gap report"
  members := [⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨snLengths.watch⟩, ⟨variableIn32Bits.watch⟩, ⟨sduSize.watch⟩, ⟨storesTheOthers.watch⟩,
    ⟨deliversInOrder.watch⟩, ⟨deliversNothingEarly.watch⟩, ⟨updatesRxDeliv.watch⟩, ⟨stopsReordering.watch⟩, ⟨keepsReordering.watch⟩, ⟨startsReordering.watch⟩,
    ⟨startsReorderingOnlyThen.watch⟩, ⟨setsRxReord.watch⟩, ⟨considersDiscarded.watch⟩, ⟨gapUpdatesRxNext.watch⟩, ⟨gapDelivers.watch⟩, ⟨gapDeliversOnlyThen.watch⟩,
    ⟨gapUpdatesRxDeliv.watch⟩, ⟨receiveVariablesKept.watch⟩]
  scenario := gapReceptionScenario
  together := Or.inr (by decide +kernel)

/-- Three SDUs were submitted, the first confirmed; one more got its COUNT and was not submitted. The entity is re-established and sends its status report, the SDUs from the first not confirmed, then a new one. -/
def amReestablishmentScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with statusReport := true, rohcSend := some {}, rohcReceive := some {}, ehcReceive := false, security := bothFunctions }, .largeCids false, .segmentsRohc false, .usesProfile 1, .usesCid 3, .contexts .rohcSend 3,
    .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [31] [9, 9, 9, 9]), .carries 1, .processes [.rohc, .integrity, .ciphering], .sduFromAbove 2 [2] {}, .submits 0 (drbPdu 1 [32] [9, 9, 9, 9]), .carries 2,
    .sduFromAbove 3 [3] {}, .submits 0 (drbPdu 2 [33] [9, 9, 9, 9]), .carries 3, .confirmed 0 1, .confirmed 0 3,
    .receives 0 (drbPdu 0 [41] [9, 9, 9, 9]), .decompressesTo [5], .processes [.ciphering, .integrity, .rohc], .delivers [5], .receives 0 (drbPdu 2 [42] [9, 9, 9, 9]), .processes [.ciphering, .integrity], .decompressesTo [6], .starts, .sduFromAbove 4 [4] {}, .associates 4 3,
    .reestablishmentAsked { aDrb with statusReport := true, rohcSend := some {}, rohcReceive := some {}, security := ⟨some ⟨1, 3⟩, some ⟨2, 4⟩⟩ },
    .resets .rohcSend true, .resets .rohcReceive true, .rohcIn true .ir true, .rohcIn false .nc true, .decompressesStored .rohcReceive true, .initially .txNext 4, .initially .rxNext 3, .initially .rxDeliv 1, .runs true, .triggers .status true,
    .submits 0 (statusReport 1 [true]), .submits 0 (drbPdu 1 [32] [8, 8, 8, 8]), .carries 2, .protects .ciphering (some ⟨⟨1, 3⟩, .upEnc, 1, 0, 0, 2, 7⟩), .processes [.rohc, .integrity, .ciphering],
    .submits 0 (drbPdu 2 [33] [8, 8, 8, 8]), .carries 3, .submits 0 (drbPdu 3 [34] [8, 8, 8, 8]), .carries 4, .sduFromAbove 5 [5] {}, .submits 0 (drbPdu 4 [35] [8, 8, 8, 8]), .carries 5, .settled]
  ++ story 101 "UE DRB2" [.configured { aDrb with ehcSend := true, ehcReceive := true, udc := none, continueRohc := true }, .reestablishmentAsked { aDrb with ehcSend := true, ehcReceive := true },
    .resets .ehcSend true, .resets .ehcReceive true, .decompressesStored .ehcReceive true, .settled,
    .reestablishmentAsked { aDrb with ehcSend := true, ehcReceive := true, rohcSend := some {}, rohcReceive := some {}, continueRohc := true, continueEhcSend := true, continueEhcReceive := true },
    .resets .rohcSend false, .resets .rohcReceive false, .resets .ehcSend false, .resets .ehcReceive false, .settled]

def amReestablishmentSubject : Subject where
  title := "NR PDCP: re-establishment of an AM DRB"
  members := [⟨sendingOrder.watch⟩, ⟨receivingOrder.watch⟩, ⟨rohcCompresses.watch⟩, ⟨rohcDecompresses.watch⟩, ⟨ehcOnlyWhereItIs.watch⟩, ⟨udcOnlyWhereItIs.watch⟩,
    ⟨profilesSupported.watch⟩, ⟨sameChannelParameters.watch⟩, ⟨largeCidsFollowsMaxCid.watch⟩, ⟨usesAllowedProfiles.watch⟩, ⟨noRohcSegmentation.watch⟩, ⟨rohcReservesCid.watch⟩,
    ⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨macWhenConfigured.watch⟩, ⟨dcSaysData.watch⟩, ⟨statusFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩,
    ⟨controlReservedBitsZero.watch⟩, ⟨cipheringApplied.watch⟩, ⟨usesConfiguredAlgorithm.watch⟩, ⟨usesCount.watch⟩, ⟨uuBearerInput.watch⟩, ⟨uuDirection.watch⟩,
    ⟨uuCipheringKeys.watch⟩, ⟨ciphersData.watch⟩, ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨mayUseRohc.watch⟩, ⟨mayUseEhc.watch⟩,
    ⟨snLengths.watch⟩, ⟨variableIn32Bits.watch⟩, ⟨reestablishKeepsTxNext.watch⟩, ⟨reestablishKeepsReceive.watch⟩, ⟨otherwiseKeepsStored.watch⟩, ⟨reestablishKeepsReordering.watch⟩,
    ⟨reestablishResetsRohcSend.watch⟩, ⟨reestablishContinuesRohcSend.watch⟩, ⟨reestablishResetsEhcSend.watch⟩, ⟨reestablishContinuesEhcSend.watch⟩, ⟨reestablishResetsRohcReceive.watch⟩, ⟨reestablishContinuesRohcReceive.watch⟩,
    ⟨reestablishResetsEhcReceive.watch⟩, ⟨reestablishContinuesEhcReceive.watch⟩, ⟨compressorStartsInIr.watch⟩, ⟨decompressorStartsInNc.watch⟩, ⟨decompressesStoredRohc.watch⟩, ⟨decompressesStoredEhc.watch⟩,
    ⟨sduSize.watch⟩, ⟨controlPduSize.watch⟩, ⟨storesTheOthers.watch⟩, ⟨deliversInOrder.watch⟩, ⟨deliversNothingEarly.watch⟩, ⟨deliversOnlyWithReason.watch⟩,
    ⟨startsReordering.watch⟩, ⟨amDrbTriggersStatus.watch⟩, ⟨statusComesFirst.watch⟩, ⟨statusIsSubmitted.watch⟩, ⟨fmcIsRxDeliv.watch⟩, ⟨bitmapReachesLastReceived.watch⟩,
    ⟨bitmapSaysReceived.watch⟩, ⟨bitmapSaysMissing.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmittedKeepsCount.watch⟩, ⟨resubmitsInOrder.watch⟩,
    ⟨resubmitsBeforeNew.watch⟩, ⟨resubmitsOnlyWhatIsDue.watch⟩, ⟨waitingGoInOrder.watch⟩, ⟨confirmedIsNotSentAgain.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨reestablishmentSendsAgain.watch⟩,
    ⟨toTheOnlyOne.watch⟩,
    ⟨rohcCidWithinMax.watch⟩]
  scenario := amReestablishmentScenario
  together := Or.inr (by decide +kernel)

/-- A UM DRB with an SDU not yet submitted and a gap, then an SRB, are re-established; an AM DRB is suspended and resumed; both are released. -/
def resetScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with am := false, links := [{ kind := .umTransmitting }, { kind := .umReceiving }] }, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .sduFromAbove 2 [2] {}, .associates 2 1, .sduFromAbove 3 [3] {},
    .receives 1 (drbPdu 1 [7]), .starts, .receives 1 (drbPdu 3 [8]), .runs true,
    .reestablishmentAsked { aDrb with am := false, links := [{ kind := .umTransmitting }, { kind := .umReceiving }] }, .initially .txNext 0, .initially .rxNext 0, .initially .rxDeliv 0, .stops, .delivers [7], .delivers [8], .restartsTimerOf 2 false,
    .submits 0 (drbPdu 0 [2]), .submits 0 (drbPdu 1 [3]), .settled]
  ++ story 101 "UE SRB1" [.configured anSrb, .sduFromAbove 1 [1] {}, .submits 0 (srbPdu 0 [1]), .sduFromAbove 2 [2] {}, .receives 0 (srbPdu 1 [7]), .starts, .reestablishmentAsked anSrb, .initially .txNext 0, .initially .rxNext 0, .initially .rxDeliv 0, .keepsInAll 0, .storesInAll 0, .stops,
    .sduFromAbove 3 [3] {}, .submits 0 (srbPdu 0 [3]), .settled, .releaseAsked, .keepsInAll 0, .exists_ false, .remaining 3 1, .exists_ false]
  ++ story 201 "UE DRB2" [.configured aDrb, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .sduFromAbove 2 [2] {}, .submits 0 (drbPdu 1 [2]), .confirmed 0 1, .receives 0 (drbPdu 1 [7]), .starts,
    .suspendAsked, .keepsPdus 0, .initially .txNext 0, .initially .rxNext 0, .initially .rxDeliv 0, .stops, .delivers [7], .reestablishmentAsked aDrb, .initially .txNext 0, .submits 0 (drbPdu 0 [2]), .sduFromAbove 3 [3] {}, .submits 0 (drbPdu 1 [3]), .settled,
    .receives 0 (drbPdu 1 [9]), .releaseAsked, .delivers [9], .keepsInAll 0, .exists_ false]
  ++ story 301 "UE SRB2" [.configured { anSrb with continuation := some ⟨5, 7, 6, 7⟩ }, .initially .txNext 5, .initially .rxNext 7, .initially .rxDeliv 6, .initially .rxReord 7, .sduFromAbove 1 [1] {}, .submits 0 (srbPdu 5 [1])]

def resetSubject : Subject where
  title := "NR PDCP: re-establishment of SRBs and UM DRBs, suspend and release"
  members := [⟨srbFormat.watch⟩, ⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨srbAlwaysHasMac.watch⟩, ⟨macPaddedWithZeros.watch⟩, ⟨noMacOtherwise.watch⟩,
    ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨rohcOnlyForData.watch⟩, ⟨ehcOnlyForData.watch⟩, ⟨udcOnlyForDrb.watch⟩, ⟨discardTimersOnlyForDrbs.watch⟩,
    ⟨snLengths.watch⟩, ⟨shortSnForSrbs.watch⟩, ⟨variableIn32Bits.watch⟩, ⟨continuedVariables.watch⟩, ⟨establishesOnlyThen.watch⟩, ⟨releases.watch⟩,
    ⟨srbForgetsAll.watch⟩, ⟨releaseForgetsAll.watch⟩, ⟨suspendForgetsPdus.watch⟩, ⟨reestablishResetsTxNext.watch⟩, ⟨reestablishKeepsTxNext.watch⟩, ⟨reestablishResetsReceive.watch⟩,
    ⟨suspendResetsTxNext.watch⟩, ⟨suspendResetsReceive.watch⟩, ⟨reestablishDelivers.watch⟩, ⟨suspendDelivers.watch⟩, ⟨releaseDelivers.watch⟩, ⟨otherwiseKeepsStored.watch⟩,
    ⟨resetStopsReordering.watch⟩, ⟨sduSize.watch⟩, ⟨storesTheOthers.watch⟩, ⟨deliversNothingEarly.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨keepsReordering.watch⟩,
    ⟨startsReordering.watch⟩, ⟨startsReorderingOnlyThen.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨waitingGoInOrder.watch⟩,
    ⟨confirmedIsNotSentAgain.watch⟩, ⟨resetIsNotSent.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨associatesTxNext.watch⟩, ⟨timerNotRestarted.watch⟩, ⟨toTheOnlyOne.watch⟩,
    ⟨srbForgetsReceived.watch⟩]
  scenario := resetScenario
  together := Or.inr (by decide +kernel)

/-- An AM RLC entity is re-established: the PDUs that it did not confirm are submitted again as they were, after the status report. -/
def recoveryScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with statusReport := true }, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .sduFromAbove 2 [2] {}, .submits 0 (drbPdu 1 [2]), .sduFromAbove 3 [3] {}, .submits 0 (drbPdu 2 [3]), .confirmed 0 1, .confirmed 0 2, .triggers .status false,
    .sduFromAbove 4 [4] {}, .submits 0 (drbPdu 3 [4]), .recoveryAsked [0], .triggers .status true, .submits 0 (statusReport 0 []), .submits 0 (drbPdu 2 [3]), .submits 0 (drbPdu 3 [4]), .settled]
  ++ story 101 "UE MRB1" [.configured { bearer := .mrb, scope := .groupcast, channel := .dtch, statusReport := true }, .recoveryAsked [0], .triggers .status true, .submits 0 (statusReport 0 []), .settled]

def recoverySubject : Subject where
  title := "NR PDCP: data recovery"
  members := [⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨noMacOtherwise.watch⟩, ⟨statusFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩,
    ⟨pdcpChannels.watch⟩, ⟨amMrbLinks.watch⟩, ⟨otherLinks.watch⟩, ⟨udcOnlyForDrb.watch⟩, ⟨discardTimersOnlyForDrbs.watch⟩, ⟨snLengths.watch⟩,
    ⟨sduSize.watch⟩, ⟨controlPduSize.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨amDrbTriggersStatus.watch⟩, ⟨amMrbTriggersStatus.watch⟩, ⟨statusOnlyWhenTriggered.watch⟩,
    ⟨statusComesFirst.watch⟩, ⟨statusIsSubmitted.watch⟩, ⟨fmcIsRxDeliv.watch⟩, ⟨bitmapOnlyWhenMissing.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩,
    ⟨resubmittedKeepsCount.watch⟩, ⟨resubmitsInOrder.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨resubmitsOnlyWhatIsDue.watch⟩, ⟨recoverySendsSamePdu.watch⟩, ⟨waitingGoInOrder.watch⟩,
    ⟨confirmedIsNotSentAgain.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨recoverySendsAgain.watch⟩, ⟨toTheOnlyOne.watch⟩]
  scenario := recoveryScenario
  together := Or.inr (by decide +kernel)

/-- DAPS is configured for an AM DRB; upper layers request uplink data switching; DAPS is released. Each cell has its ROHC and its keys. -/
def dapsScenario : List Event :=
  let cells : List LowerLink := [{ kind := .am }, { kind := .am, target := true }]; let one : PdcpConfig := { aDrb with rohcSend := some {}, rohcReceive := some {}, security := bothFunctions, statusReport := true }
  let two : PdcpConfig := { one with daps := true, links := cells, targetSecurity := ⟨some ⟨1, 3⟩, some ⟨2, 4⟩⟩, targetRohcSend := some {}, targetRohcReceive := some {} }
  story 1 "UE DRB1" [.configured one, .hasSets 1 1 1, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [31] [9, 9, 9, 9]), .carries 1, .receives 0 (drbPdu 1 [41] [9, 9, 9, 9]), .decompressesTo [6], .starts, .has .rxReord 2,
    .reconfigured two, .hasSets 2 2 2, .hasInstances .rohcSend 1, .hasInstances .rohcReceive 2, .has .txNext 1, .has .rxNext 2, .runs true,
    .sduFromAbove 2 [2] {}, .submits 0 (drbPdu 1 [32] [9, 9, 9, 9]), .carries 2, .usesTargetRohc false, upCiphering 1 0 7,
    .receives 1 (drbPdu 0 [42] [9, 9, 9, 9]), .usesTargetRohc true, .decompressesTo [5], .protects .ciphering (some ⟨⟨1, 3⟩, .upEnc, 0, 0, 1, 2, 7⟩), .delivers [5], .delivers [6], .has .rxDeliv 2, .stops,
    .counts .bufferStatus [] [] 0, .tellsVolume .bufferStatus 0 .entire, .tellsVolume .bufferStatus 1 .zero, .confirmed 0 1, .feedbackMade .rohcFeedback false [3],
    .switchAsked, .triggers .status true, .tellsVolume .bufferStatus 0 .onlySourceFeedback, .tellsVolume .bufferStatus 1 .exceptSourceFeedback, .submits 1 (statusReport 2 []), .submits 0 (feedbackPdu .rohcFeedback [3]),
    .submits 1 (drbPdu 1 [32] [8, 8, 8, 8]), .carries 2, .usesTargetRohc true, .sduFromAbove 3 [3] {}, .submits 1 (drbPdu 2 [33] [8, 8, 8, 8]), .carries 3, .settled,
    .receives 1 (drbPdu 3 [43] [8, 8, 8, 8]), .decompressesTo [7], .starts,
    .reconfigured { one with security := ⟨some ⟨1, 3⟩, some ⟨2, 4⟩⟩, dapsSourceRelease := true }, .hasSets 1 1 1, .runs true, .triggers .status true, .submits 0 (statusReport 2 [true]), .settled]
  ++ story 101 "UE DRB2" [.configured { aDrb with am := false, statusReport := true, daps := true, links := [{ kind := .umTransmitting }, { kind := .umTransmitting, target := true }] }, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .sduFromAbove 2 [2] {}, .associates 2 1,
    .switchAsked, .triggers .status true, .submits 1 (statusReport 0 []), .submits 1 (drbPdu 1 [2]), .settled]
  ++ story 201 "gNB DRB3" [.configured { two with atUe := false, bearer := .drb }, .rohcIn true .ir true, .usesTargetRohc true]

def dapsSubject : Subject where
  title := "NR PDCP: DAPS bearers"
  members := [⟨compressesForCell.watch⟩, ⟨decompressesForCell.watch⟩, ⟨profilesSupported.watch⟩, ⟨sameChannelParameters.watch⟩, ⟨rohcFeedbackSubmitted.watch⟩,
    ⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨macWhenConfigured.watch⟩, ⟨noMacOtherwise.watch⟩, ⟨dcSaysData.watch⟩, ⟨statusFormat.watch⟩,
    ⟨rohcFeedbackFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩, ⟨cipheringApplied.watch⟩, ⟨usesConfiguredAlgorithm.watch⟩, ⟨usesCount.watch⟩,
    ⟨uuBearerInput.watch⟩, ⟨uuDirection.watch⟩, ⟨uuCipheringKeys.watch⟩, ⟨ciphersData.watch⟩, ⟨pdcpChannels.watch⟩, ⟨dapsLinks.watch⟩,
    ⟨otherLinks.watch⟩, ⟨mayUseRohc.watch⟩, ⟨snLengths.watch⟩, ⟨dapsHasTwoSets.watch⟩, ⟨dapsConfigurationAdds.watch⟩, ⟨dapsReleaseRemoves.watch⟩,
    ⟨oneRohcCompressor.watch⟩, ⟨twoRohcDecompressors.watch⟩, ⟨variableIn32Bits.watch⟩, ⟨sduSize.watch⟩,
    ⟨controlPduSize.watch⟩, ⟨hfnSame.watch⟩, ⟨storesTheOthers.watch⟩, ⟨deliversInOrder.watch⟩, ⟨deliversNothingEarly.watch⟩, ⟨updatesRxDeliv.watch⟩,
    ⟨deliversOnlyWithReason.watch⟩, ⟨stopsReordering.watch⟩, ⟨startsReordering.watch⟩, ⟨startsReorderingOnlyThen.watch⟩, ⟨setsRxReord.watch⟩, ⟨receiveVariablesKept.watch⟩,
    ⟨amDrbTriggersStatus.watch⟩, ⟨umDrbTriggersStatus.watch⟩, ⟨statusComesFirst.watch⟩, ⟨statusIsSubmitted.watch⟩, ⟨fmcIsRxDeliv.watch⟩, ⟨bitmapOnlyWhenMissing.watch⟩,
    ⟨bitmapReachesLastReceived.watch⟩, ⟨bitmapSaysReceived.watch⟩, ⟨bitmapSaysMissing.watch⟩, ⟨volumeHasUnsent.watch⟩, ⟨volumeHasRetransmissions.watch⟩, ⟨volumeHasControlPdus.watch⟩,
    ⟨volumeHasNothingElse.watch⟩, ⟨volumeToSource.watch⟩, ⟨volumeNotToTarget.watch⟩, ⟨volumeToTarget.watch⟩, ⟨feedbackVolumeToSource.watch⟩, ⟨carriesGivenSdu.watch⟩,
    ⟨newPduHasNextSn.watch⟩, ⟨resubmittedKeepsCount.watch⟩, ⟨resubmitsInOrder.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨resubmitsOnlyWhatIsDue.watch⟩, ⟨waitingGoInOrder.watch⟩,
    ⟨sendsEverySdu.watch⟩, ⟨switchingSendsAgain.watch⟩, ⟨associatesTxNext.watch⟩, ⟨incrementsTxNext.watch⟩, ⟨toTheOnlyOne.watch⟩, ⟨dapsSource.watch⟩,
    ⟨dapsTarget.watch⟩, ⟨dapsSourceControl.watch⟩, ⟨dapsTargetControl.watch⟩,
    ⟨compressorFollowsSwitching.watch⟩, ⟨feedbackHasItsType.watch⟩]
  scenario := dapsScenario
  together := Or.inr (by decide +kernel)

/-- A split DRB with little data, then with as much as ul-DataSplitThreshold, over three RLC entities. -/
def splitScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with split := true, links := twoAm, splitSecondary := some 1, splitThreshold := some 100 }, .sduFromAbove 1 [1] {}, .pendingInAll 99, .tellsVolume .bufferStatus 0 .entire, .tellsVolume .bufferStatus 1 .zero, .tellsVolume .delayStatus 0 .entire, .tellsVolume .delayStatus 1 .zero,
    .submits 0 (drbPdu 0 [1]), .pendingInAll 99, .sduFromAbove 2 [2] {}, .pendingInAll 100, .tellsVolume .bufferStatus 0 .entire, .tellsVolume .bufferStatus 1 .entire, .tellsVolume .delayStatus 0 .entire, .tellsVolume .delayStatus 1 .entire, .submits 1 (drbPdu 1 [2]), .pendingInAll 100, .settled]
  ++ story 101 "UE DRB2" [.configured { aDrb with duplication := true, links := [{ kind := .am }, { kind := .am }, { kind := .am }], splitSecondary := some 2, splitThreshold := some 100 }, .sduFromAbove 1 [1] {}, .pendingInAll 200,
    .tellsVolume .bufferStatus 1 .zero, .tellsVolume (.delayStatusThreshold 1) 1 .zero, .submits 2 (drbPdu 0 [1]), .pendingInAll 200, .settled]

def splitSubject : Subject where
  title := "NR PDCP: split bearers"
  members := [⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨noMacOtherwise.watch⟩, ⟨pdcpChannels.watch⟩, ⟨splitBearerLinks.watch⟩, ⟨duplicationLinks.watch⟩,
    ⟨snLengths.watch⟩, ⟨sduSize.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨volumeToBoth.watch⟩, ⟨volumeZeroBesideBoth.watch⟩, ⟨volumeToPrimaryAlone.watch⟩,
    ⟨volumeZeroToOthers.watch⟩, ⟨delayVolumeToBoth.watch⟩, ⟨delayVolumeZeroBesideBoth.watch⟩, ⟨delayVolumeToPrimaryAlone.watch⟩, ⟨delayVolumeZeroToOthers.watch⟩, ⟨carriesGivenSdu.watch⟩,
    ⟨newPduHasNextSn.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨waitingGoInOrder.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨splits.watch⟩, ⟨toPrimary.watch⟩]
  scenario := splitScenario
  together := Or.inr (by decide +kernel)

/-- Duplication is active for an SRB; for a DRB, it is activated and deactivated for the bearer and for RLC entities; for another, RRC gives its state in a reconfiguration. -/
def duplicationScenario : List Event :=
  story 1 "UE SRB1" [.configured { anSrb with duplication := true, links := twoAm }, .duplicates true [1], .sduFromAbove 1 [1] {}, .submits 0 (srbPdu 0 [1]), .submits 1 (srbPdu 0 [1]), .confirmed 0 1, .tells 1 (.discard 1) true, .tells 0 (.discard 1) false, .settled]
  ++ story 101 "UE DRB1" [.configured { aDrb with duplication := true, statusReport := true, links := [{ kind := .am }, { kind := .am }, { kind := .am }] }, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .duplicates false [],
    .duplicationForLinks true [1], .duplicates true [1], .tellsVolume .bufferStatus 0 .entire, .tellsVolume .bufferStatus 1 .exceptControl, .tellsVolume .bufferStatus 2 .zero, .tellsVolume .delayStatus 0 .entire, .tellsVolume .delayStatus 1 .exceptControl, .tellsVolume .delayStatus 2 .zero,
    .sduFromAbove 2 [2] {}, .submits 0 (drbPdu 1 [2]), .submits 1 (drbPdu 1 [2]), .confirmed 1 2, .tells 0 (.discard 2) true,
    .duplicationForLinks true [2], .duplicates true [1, 2], .duplicationForLinks false [1], .duplicates true [2], .tells 1 .discardDuplicates true, .tells 2 .discardDuplicates false, .duplicationForLinks false [2], .duplicates false [], .tells 2 .discardDuplicates true,
    .duplicationForBearer true, .duplicates true [1, 2], .recoveryAsked [], .submits 0 (statusReport 0 []), .duplicationForBearer false, .duplicates false [], .tells 1 .discardDuplicates true, .tells 0 .discardDuplicates false, .duplicationForLinks false [1], .duplicates false [], .settled]
  ++ story 201 "UE DRB2" [.configured { aDrb with duplication := true, links := twoAm }, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .reconfigured { aDrb with duplication := true, links := twoAm, duplicationState := [1] }, .sduFromAbove 2 [2] {}, .submits 0 (drbPdu 1 [2]), .submits 1 (drbPdu 1 [2]),
    .duplicationForBearer false, .reconfigured { aDrb with duplication := true, links := twoAm, duplicationState := [1], outOfOrder := true }, .sduFromAbove 3 [3] {}, .submits 0 (drbPdu 2 [3]), .settled]

def duplicationSubject : Subject where
  title := "NR PDCP: PDCP duplication"
  members := [⟨srbFormat.watch⟩, ⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨srbAlwaysHasMac.watch⟩, ⟨macPaddedWithZeros.watch⟩, ⟨noMacOtherwise.watch⟩,
    ⟨statusFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩, ⟨pdcpChannels.watch⟩, ⟨duplicationLinks.watch⟩, ⟨rohcOnlyForData.watch⟩,
    ⟨ehcOnlyForData.watch⟩, ⟨udcOnlyForDrb.watch⟩, ⟨discardTimersOnlyForDrbs.watch⟩, ⟨snLengths.watch⟩, ⟨shortSnForSrbs.watch⟩, ⟨sduSize.watch⟩,
    ⟨controlPduSize.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨amDrbTriggersStatus.watch⟩, ⟨statusComesFirst.watch⟩, ⟨statusIsSubmitted.watch⟩, ⟨fmcIsRxDeliv.watch⟩,
    ⟨bitmapOnlyWhenMissing.watch⟩, ⟨volumeToPrimary.watch⟩, ⟨volumeToDuplicates.watch⟩, ⟨volumeZeroToDeactivated.watch⟩, ⟨delayVolumeToPrimary.watch⟩, ⟨delayVolumeToDuplicates.watch⟩,
    ⟨delayVolumeZeroToDeactivated.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmittedKeepsCount.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨waitingGoInOrder.watch⟩,
    ⟨sendsEverySdu.watch⟩, ⟨recoverySendsAgain.watch⟩, ⟨duplicates.watch⟩, ⟨controlToPrimary.watch⟩, ⟨toPrimary.watch⟩, ⟨srbDuplicates.watch⟩,
    ⟨drbActivated.watch⟩, ⟨linksActivated.watch⟩, ⟨drbDeactivated.watch⟩, ⟨linksDeactivated.watch⟩, ⟨allLinksDeactivated.watch⟩, ⟨linksOffKeepsDrbOff.watch⟩, ⟨duplicationUnchanged.watch⟩,
    ⟨confirmedDiscardsDuplicates.watch⟩, ⟨confirmerNotTold.watch⟩, ⟨deactivationDiscardsOthers.watch⟩, ⟨deactivatedLinksDiscard.watch⟩, ⟨noOtherDiscardsDuplicates.watch⟩]
  scenario := duplicationScenario
  together := Or.inr (by decide +kernel)

/-- Multi-path split bearers with an SL indirect path and with the N3C, one whose primary path is the indirect one, with and without duplication; a bearer through a U2N relay. -/
def multiPathScenario : List Event :=
  let sl : PdcpConfig := { aDrb with split := true, relay := .multiPathSl, links := [{ kind := .am }, { kind := .srap }], splitThreshold := some 100, statusReport := true, duplication := true }
  story 1 "UE DRB1" [.configured sl, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .pendingInAll 1, .sduFromAbove 2 [2] {}, .pendingInAll 100, .tellsVolume .bufferStatus 0 .entire, .tellsVolume .bufferStatus 1 .entire, .submits 1 (drbPdu 1 [2]), .pendingInAll 100,
    .duplicationForBearer true, .duplicates true [1], .sduFromAbove 3 [3] {}, .submits 0 (drbPdu 2 [3]), .submits 1 (drbPdu 2 [3]), .confirmed 0 3, .tells 1 (.discard 3) false, .recoveryAsked [], .submits 0 (statusReport 0 []), .settled]
  ++ story 101 "UE DRB2" [.configured { sl with relay := .multiPathN3c, links := [{ kind := .am }, { kind := .n3c }, { kind := .am }], primary := 1, splitSecondary := some 0 }, .pendingInAll 100, .tellsVolume .bufferStatus 2 .zero, .sduFromAbove 1 [1] {}, .submits 1 (drbPdu 0 [1]), .pendingInAll 5,
    .duplicationForBearer true, .duplicates true [0, 2], .duplicationForBearer false, .duplicates false [], .tells 0 .discardDuplicates true, .tells 2 .discardDuplicates true, .tells 1 .discardDuplicates false, .settled]
  ++ story 201 "UE DRB3" [.configured { aDrb with relay := .u2n, links := [{ kind := .srap }] }, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .settled]

def multiPathSubject : Subject where
  title := "NR PDCP: multi-path and relay"
  members := [⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨noMacOtherwise.watch⟩, ⟨statusFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩,
    ⟨pdcpChannels.watch⟩, ⟨indirectSrapLinks.watch⟩, ⟨indirectN3cLinks.watch⟩, ⟨relayHasSrap.watch⟩, ⟨n3cForAll.watch⟩, ⟨snLengths.watch⟩,
    ⟨sduSize.watch⟩, ⟨controlPduSize.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨amDrbTriggersStatus.watch⟩, ⟨statusComesFirst.watch⟩, ⟨statusIsSubmitted.watch⟩,
    ⟨fmcIsRxDeliv.watch⟩, ⟨bitmapOnlyWhenMissing.watch⟩, ⟨volumeToBothPaths.watch⟩, ⟨volumeZeroBesidePaths.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩,
    ⟨resubmittedKeepsCount.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨waitingGoInOrder.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨recoverySendsAgain.watch⟩, ⟨toTheOnlyOne.watch⟩,
    ⟨multiPathDuplicates.watch⟩, ⟨multiPathControlToPrimary.watch⟩, ⟨multiPathSplits.watch⟩, ⟨multiPathPrimary.watch⟩, ⟨drbActivated.watch⟩, ⟨drbDeactivated.watch⟩,
    ⟨confirmerNotTold.watch⟩, ⟨deactivationDiscardsSecondary.watch⟩, ⟨noOtherDiscardsDuplicates.watch⟩]
  scenario := multiPathScenario
  together := Or.inr (by decide +kernel)

/-- A PC5 unicast link: a sidelink DRB over two RLC entities, with ROHC for IP only, the signalling that carries the Direct Security Mode Command, an SRB0, and a DRB through a U2U relay. -/
def sidelinkUnicastScenario : List Event :=
  let drb : PdcpConfig := { bearer := .slDrb, channel := .stch, identity := 36, links := twoAm, security := bothFunctions, rohcSend := some {}, rohcReceive := some {} }
  let srb : PdcpConfig := { bearer := .slSrb1, channel := .scch, identity := 1, security := bothFunctions, sentSecurityCommand := true }
  story 1 "UE SL-DRB" [.configured drb, .exists_ true, .sessionIs 77, .sduFromAbove 1 [1] {}, .submits 0 (dataPdu drb 12 0 [31] [9, 9, 9, 9] .ip 77), .carries 1, .processes [.rohc, .integrity, .ciphering], .protects .ciphering (some ⟨⟨1, 1⟩, .nrpek, 0, 4, 0, 4, 9⟩), .protects .integrity (some ⟨⟨2, 2⟩, .nrpik, 0, 4, 0, 0, 5⟩),
    .submits 1 (dataPdu drb 12 0 [31] [9, 9, 9, 9] .ip 77), .confirmed 0 1, .tells 1 (.discard 1) true, .sduFromAbove 2 [2] { type := .ethernet, carriesIp := false }, .submits 0 (dataPdu drb 12 1 [2] [9, 9, 9, 9] .ethernet 77), .carries 2, .processes [.integrity, .ciphering], .submits 1 (dataPdu drb 12 1 [2] [9, 9, 9, 9] .ethernet 77), .carries 2,
    .receives 0 (dataPdu drb 12 0 [41] [9, 9, 9, 9] .ip 78), .processes [.ciphering, .integrity, .rohc], .decompressesTo [5], .delivers [5], .receives 0 (dataPdu drb 12 1 [6] [9, 9, 9, 9] .arp 78), .processes [.ciphering, .integrity], .decompressesTo [6], .delivers [6],
    .receives 0 (dataPdu drb 12 2 [6] [9, 9, 9, 9] .arp 5), .sessionUnknown, .discards, .receives 0 (dataPdu drb 12 3 [6] [9, 9, 9, 9] .ip 78), .decompressesTo [8],
    .reestablishmentAsked drb, .decompressesStored .rohcReceive true, .triggers .status true, .submits 1 (statusReport 2 [true]), .submits 0 (dataPdu drb 12 1 [2] [9, 9, 9, 9] .ethernet 77), .carries 2, .submits 1 (dataPdu drb 12 1 [2] [9, 9, 9, 9] .ethernet 77), .settled]
  ++ story 101 "UE SL-SRB1" [.configured srb, .sessionIs 77, .sduFromAbove 1 [1] { securityCommand := true }, .submits 0 (dataPdu srb 12 0 [1] [9, 9, 9, 9] .ip 77), .protects .ciphering none, .protects .integrity (some ⟨⟨2, 2⟩, .nrpik, 0, 1, 1, 0, 5⟩), .settled,
    .receives 0 (dataPdu srb 12 0 [2] [9, 9, 9, 9] .ip 77), .protects .integrity (some ⟨⟨2, 2⟩, .nrpik, 0, 1, 0, 0, 5⟩), .delivers [2], .saysMessageType]
  ++ story 201 "UE SL-SRB0" [.configured { bearer := .slSrb0, channel := .scch }, .receives 0 (dataPdu { bearer := .slSrb0 } 12 0 [1]), .exists_ true, .protects .ciphering none, .protects .integrity none, .delivers [1]]
  ++ story 301 "UE SL-DRB2" [.configured { bearer := .slDrb, channel := .stch, relay := .u2u, pc5Index := 35, links := [{ kind := .srap }], sendBits := 18, receiveBits := 18, security := ⟨none, some ⟨2, 2⟩⟩ }, .sduFromAbove 1 [1] {},
    .submits 0 (dataPdu { bearer := .slDrb } 18 0 [1] [9, 9, 9, 9] .ip 77), .protects .integrity (some ⟨⟨2, 2⟩, .nrpik, 0, 3, 0, 0, 6⟩), .settled]
  ++ story 401 "UE SL-DRB3" [.configured { bearer := .slDrb, channel := .stch, unprotected := true }, .sduFromAbove 1 [1] {}, .submits 0 (dataPdu { bearer := .slDrb } 12 0 [1]), .settled]

def sidelinkUnicastSubject : Subject where
  title := "NR PDCP: sidelink unicast"
  members := [⟨sendingOrder.watch⟩, ⟨receivingOrder.watch⟩, ⟨rohcCompresses.watch⟩, ⟨rohcDecompresses.watch⟩, ⟨rohcOnlyWhereItIs.watch⟩, ⟨ehcOnlyWhereItIs.watch⟩,
    ⟨udcOnlyWhereItIs.watch⟩, ⟨profilesSupported.watch⟩, ⟨sidelinkSrbFormat.watch⟩, ⟨shortSidelinkFormat.watch⟩, ⟨longSidelinkFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩,
    ⟨sduTypeIsRight.watch⟩, ⟨unprotectedHasNoSession.watch⟩, ⟨macWhenConfigured.watch⟩, ⟨noMacOtherwise.watch⟩, ⟨dcSaysData.watch⟩, ⟨statusFormat.watch⟩,
    ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩, ⟨discardsInvalidValues.watch⟩, ⟨cipheringApplied.watch⟩, ⟨integrityApplied.watch⟩, ⟨sidelinkSrb0NotCiphered.watch⟩,
    ⟨securityCommandNotCiphered.watch⟩, ⟨notAppliedWhenInactive.watch⟩, ⟨usesConfiguredAlgorithm.watch⟩, ⟨usesCount.watch⟩, ⟨sidelinkBearerInput.watch⟩, ⟨u2uBearerInput.watch⟩,
    ⟨sidelinkDirection.watch⟩, ⟨sidelinkKeys.watch⟩, ⟨ciphersData.watch⟩, ⟨protectsHeaderAndData.watch⟩, ⟨pdcpChannels.watch⟩, ⟨relayHasSrap.watch⟩,
    ⟨rohcOnlyForData.watch⟩, ⟨ehcOnlyForData.watch⟩, ⟨udcOnlyForDrb.watch⟩, ⟨mayUseRohc.watch⟩, ⟨discardTimersOnlyForDrbs.watch⟩, ⟨snLengths.watch⟩,
    ⟨shortSnForSrbs.watch⟩, ⟨establishes.watch⟩, ⟨otherwiseKeepsStored.watch⟩, ⟨decompressesStoredSidelink.watch⟩, ⟨sduSize.watch⟩, ⟨controlPduSize.watch⟩,
    ⟨hfnSame.watch⟩, ⟨storesTheOthers.watch⟩, ⟨deliversInOrder.watch⟩, ⟨deliversNothingEarly.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨mayTellMessageType.watch⟩,
    ⟨sidelinkTriggersStatus.watch⟩, ⟨statusComesFirst.watch⟩, ⟨statusIsSubmitted.watch⟩, ⟨fmcIsRxDeliv.watch⟩, ⟨bitmapReachesLastReceived.watch⟩, ⟨bitmapSaysReceived.watch⟩,
    ⟨bitmapSaysMissing.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmittedKeepsCount.watch⟩, ⟨resubmitsInOrder.watch⟩, ⟨resubmitsBeforeNew.watch⟩,
    ⟨resubmitsOnlyWhatIsDue.watch⟩, ⟨waitingGoInOrder.watch⟩, ⟨confirmedIsNotSentAgain.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨reestablishmentSendsAgain.watch⟩, ⟨toTheOnlyOne.watch⟩,
    ⟨sidelinkDuplicates.watch⟩, ⟨sidelinkControlToOne.watch⟩, ⟨confirmedDiscardsDuplicates.watch⟩,
    ⟨protectedHasSession.watch⟩, ⟨sidelinkSrb0NotProtected.watch⟩]
  scenario := sidelinkUnicastScenario
  together := Or.inr (by decide +kernel)

/-- The first PDU establishes the receiving entity and gives the initial values of its variables. -/
def sidelinkGroupcastScenario : List Event :=
  let c : PdcpConfig := { bearer := .slDrb, channel := .stch, scope := .broadcast, am := false, links := [{ kind := .umReceiving }] }; let d : PdcpConfig := { bearer := .slSrb4, channel := .scch, am := false, links := [{ kind := .umTransmitting }] }
  story 1 "UE SL-DRB" [.configured c, .remaining 1 1, .receives 0 (dataPdu c 12 7 [1]), .exists_ true, .initially .rxNext 8200, .initially .rxDeliv 7175, .starts, .has .rxReord 8200, .receives 0 (dataPdu c 12 8 [2]), .has .rxNext 8201, .runs true,
    .reorderingExpires, .delivers [1], .delivers [2], .has .rxDeliv 8201, .runs false]
  ++ story 101 "UE SL-SRB4" [.configured d, .sduFromAbove 1 [1] {}, .submits 0 (dataPdu d 12 0 [1]), .protects .ciphering none, .protects .integrity none, .settled]

def sidelinkGroupcastSubject : Subject where
  title := "NR PDCP: sidelink groupcast and broadcast, discovery"
  members := [⟨plainSidelinkFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨noMacOtherwise.watch⟩, ⟨someBearersNotCiphered.watch⟩, ⟨someBearersNotProtected.watch⟩, ⟨notAppliedWhenInactive.watch⟩,
    ⟨pdcpChannels.watch⟩, ⟨rohcOnlyForData.watch⟩, ⟨ehcOnlyForData.watch⟩, ⟨udcOnlyForDrb.watch⟩, ⟨discardTimersOnlyForDrbs.watch⟩, ⟨snLengths.watch⟩,
    ⟨shortSnForSrbs.watch⟩, ⟨variableIn32Bits.watch⟩, ⟨rxNextFromFirstPdu.watch⟩, ⟨rxDelivFromFirstPdu.watch⟩, ⟨establishes.watch⟩,
    ⟨sduSize.watch⟩, ⟨storesTheOthers.watch⟩, ⟨updatesRxNext.watch⟩, ⟨deliversNothingEarly.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨keepsReordering.watch⟩,
    ⟨startsReordering.watch⟩, ⟨startsReorderingOnlyThen.watch⟩, ⟨setsRxReord.watch⟩, ⟨expiryDelivers.watch⟩, ⟨expiryUpdatesRxDeliv.watch⟩, ⟨expiryStartsOnlyThen.watch⟩,
    ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨waitingGoInOrder.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨toTheOnlyOne.watch⟩]
  scenario := sidelinkGroupcastScenario
  together := Or.inr (by decide +kernel)

/-- A broadcast MRB starts from its first PDU; a multicast MRB starts from initialRX-DELIV, is suspended and re-established. -/
def mrbScenario : List Event :=
  let b : PdcpConfig := { bearer := .mrb, am := false, channel := .mtch, scope := .broadcast, links := [{ kind := .umReceivingMtch }] }; let m : PdcpConfig := { bearer := .mrb, scope := .groupcast, initialDeliv := some 5, links := [{ kind := .umReceivingMtch }, { kind := .am }] }
  story 1 "UE MRB1" [.configured b, .receives 0 (drbPdu 0 [1]), .initially .rxNext 4097, .initially .rxDeliv 3072, .protects .ciphering none, .protects .integrity none, .starts, .suspendAsked, .delivers [1], .stops, .initially .rxNext 4097]
  ++ story 101 "UE MRB2" [.configured m, .initially .rxNext 0, .initially .rxDeliv 5, .receives 1 (drbPdu 5 [1]), .delivers [1], .receives 1 (drbPdu 7 [3]), .starts, .reestablishmentAsked { m with initialDeliv := none }, .initially .rxNext 8, .initially .rxDeliv 6, .runs true,
    .reestablishmentAsked m, .initially .rxDeliv 5]

def mrbSubject : Subject where
  title := "NR PDCP: multicast and broadcast bearers"
  members := [⟨someBearersNotCiphered.watch⟩, ⟨someBearersNotProtected.watch⟩, ⟨notAppliedWhenInactive.watch⟩, ⟨pdcpChannels.watch⟩, ⟨umMrbLinks.watch⟩, ⟨amMrbLinks.watch⟩,
    ⟨udcOnlyForDrb.watch⟩, ⟨discardTimersOnlyForDrbs.watch⟩, ⟨snLengths.watch⟩, ⟨variableIn32Bits.watch⟩, ⟨rxNextFromZero.watch⟩, ⟨rxNextFromFirstPdu.watch⟩,
    ⟨rxDelivFromFirstPdu.watch⟩, ⟨rxDelivAsConfigured.watch⟩, ⟨reestablishResetsReceive.watch⟩, ⟨reestablishKeepsReceive.watch⟩, ⟨suspendKeepsMrb.watch⟩, ⟨suspendDelivers.watch⟩,
    ⟨otherwiseKeepsStored.watch⟩, ⟨resetStopsReordering.watch⟩, ⟨reestablishKeepsReordering.watch⟩, ⟨sduSize.watch⟩, ⟨storesTheOthers.watch⟩, ⟨deliversInOrder.watch⟩,
    ⟨deliversNothingEarly.watch⟩, ⟨startsReordering.watch⟩]
  scenario := mrbScenario
  together := Or.inr (by decide +kernel)

/-- EHC in both directions of a DRB: full headers until the feedback comes, then compressed headers; a non-IP packet that bypasses ROHC. -/
def ehcScenario : List Event :=
  let h : Octets := [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0x81, 0, 0, 5, 9, 9]; let c : PdcpConfig := { aDrb with ehcSend := true, ehcReceive := true, ehcMaxCid := some 3, sdapSend := true }
  let both : PdcpConfig := { aDrb with ehcSend := true, ehcReceive := true, ehcMaxCid := some 3, rohcSend := some {}, rohcReceive := some {} }
  story 1 "UE DRB1" [.configured c, .hasInstances .ehcSend 1, .hasInstances .ehcReceive 1, .sduFromAbove 1 (0x81 :: h ++ [7]) {}, .submits 0 (drbPdu 0 (0x81 :: 3 :: h ++ [7])), .carries 1, .processes [.ehc, .ciphering], .contexts .ehcSend 1,
    .receives 0 (feedbackPdu .ehcFeedback [3]), .givesFeedback .ehcFeedback [3] true, .sduFromAbove 2 (0x81 :: h ++ [8]) {}, .submits 0 (drbPdu 1 [0x81, 0x83, 8]), .carries 2, .newFlow .ehcSend .uncompressed,
    .sduFromAbove 3 (0x81 :: 5 :: h ++ [8]) {}, .submits 0 (drbPdu 2 (0x81 :: 0 :: 5 :: h ++ [8])), .carries 3,
    .receives 0 (drbPdu 0 (2 :: h ++ [7])), .processes [.ciphering, .ehc], .contexts .ehcReceive 1, .delivers (h ++ [7]), .submits 0 (feedbackPdu .ehcFeedback [2]), .receives 0 (drbPdu 1 [0x82, 8]), .delivers (h ++ [8]), .settled,
    .feedbackMade .ehcFeedback false [2], .submits 0 (feedbackPdu .ehcFeedback [2]), .settled]
  ++ story 101 "UE DRB2" [.configured both, .newFlow .rohcSend .reusesCid, .sduFromAbove 1 (h ++ [7]) { type := .ethernet, carriesIp := false }, .submits 0 (drbPdu 0 (3 :: h ++ [7])), .carries 1, .processes [.ehc, .ciphering],
    .receives 0 (drbPdu 0 (0 :: h ++ [7])), .carriesNoIp, .processes [.ciphering, .ehc], .decompressesTo (h ++ [7]), .delivers (h ++ [7]), .givesFeedback .rohcFeedback [1] false,
    .sduFromAbove 2 (h ++ [6, 5]) { type := .ethernet }, .submits 0 (drbPdu 1 (3 :: h ++ [31, 5])), .carries 2, .rohcHeader [31], .processes [.rohc, .ehc, .ciphering], .receives 0 (feedbackPdu .ehcFeedback [3]), .sduFromAbove 3 (h ++ [6, 4]) { type := .ethernet }, .submits 0 (drbPdu 2 [0x83, 32, 4]), .carries 3, .rohcHeader [32], .settled]

def ehcSubject : Subject where
  title := "NR PDCP: Ethernet header compression"
  members := [⟨sendingOrder.watch⟩, ⟨receivingOrder.watch⟩, ⟨rohcOnlyWhereItIs.watch⟩, ⟨nonIpBypassesRohc.watch⟩, ⟨ehcCompresses.watch⟩, ⟨ehcDecompresses.watch⟩,
    ⟨udcOnlyWhereItIs.watch⟩, ⟨profilesSupported.watch⟩, ⟨sameChannelParameters.watch⟩, ⟨ehcReservesCid.watch⟩, ⟨ehcCidWithinMax.watch⟩, 
    ⟨ehcFeedbackSubmitted.watch⟩, ⟨fullHeaderAnswered.watch⟩, ⟨ehcFeedbackForContext.watch⟩, ⟨ehcFeedbackDelivered.watch⟩, ⟨feedbackOnlyIfReceived.watch⟩,
    ⟨fullHeaderPacket.watch⟩, ⟨compressedHeaderPacket.watch⟩, ⟨fullHeaderUntilFeedback.watch⟩, ⟨compressedAfterFeedback.watch⟩, ⟨zeroCidIsUncompressed.watch⟩, ⟨restoresFromContext.watch⟩,
    ⟨takesFullHeader.watch⟩, ⟨contextForEachFullHeader.watch⟩, ⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨noMacOtherwise.watch⟩, ⟨dcSaysData.watch⟩,
    ⟨ehcFeedbackFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩, ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨mayUseRohc.watch⟩,
    ⟨mayUseEhc.watch⟩, ⟨snLengths.watch⟩, ⟨oneEhcInstance.watch⟩, ⟨sduSize.watch⟩, ⟨controlPduSize.watch⟩, ⟨storesTheOthers.watch⟩,
    ⟨deliversInOrder.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨waitingGoInOrder.watch⟩,
    ⟨sendsEverySdu.watch⟩, ⟨toTheOnlyOne.watch⟩,
    ⟨sdapHeaderNotCompressed.watch⟩, ⟨ehcCidLengths.watch⟩, ⟨feedbackHasItsType.watch⟩]
  scenario := ehcScenario
  together := Or.inr (by decide +kernel)

/-- The ROHC protocol generates a feedback; another comes. ROHC is configured for the uplink only on a second bearer. On a third one, t-Reordering expires while an SDU waits. -/
def rohcScenario : List Event :=
  let c : PdcpConfig := { aDrb with rohcSend := some {}, rohcReceive := some {} }
  story 1 "UE DRB1" [.configured c, .feedbackMade .rohcFeedback false [3, 4], .submits 0 (feedbackPdu .rohcFeedback [3, 4]), .feedbackGenerated true, .feedbackFor .rohcReceive, .protects .ciphering none, .protects .integrity none, .settled, .receives 0 (feedbackPdu .rohcFeedback [5]), .feedbackFor .rohcSend, .protects .ciphering none, .givesFeedback .rohcFeedback [5] true, .hasInstances .rohcReceive 1]
  ++ story 101 "UE DRB2" [.configured { aDrb with rohcSend := some {}, uplinkOnlyRohc := true }, .largeCids false]
  ++ story 201 "UE DRB3" [.configured c, .receives 0 (drbPdu 1 [41]), .decompressesTo [6], .starts, .reorderingExpires, .delivers [6]]

def rohcSubject : Subject where
  title := "NR PDCP: ROHC feedback"
  members := [⟨profilesSupported.watch⟩, ⟨sameChannelParameters.watch⟩, ⟨onlyUplinkChannel.watch⟩, ⟨largeCidsFollowsMaxCid.watch⟩, ⟨rohcFeedbackSubmitted.watch⟩, ⟨rohcFeedbackDelivered.watch⟩,
    ⟨rohcFeedbackFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩, ⟨controlNotCiphered.watch⟩, ⟨controlNotProtected.watch⟩, ⟨notAppliedWhenInactive.watch⟩,
    ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨mayUseRohc.watch⟩, ⟨snLengths.watch⟩, ⟨oneRohcDecompressor.watch⟩, ⟨controlPduSize.watch⟩,
    ⟨deliversOnlyWithReason.watch⟩, ⟨toTheOnlyOne.watch⟩,
    ⟨feedbackOnlyIfGenerated.watch⟩, ⟨feedbackHasItsType.watch⟩, ⟨feedbackForOppositeChannel.watch⟩, ⟨expiryDecompresses.watch⟩]
  scenario := rohcScenario
  together := Or.inr (by decide +kernel)

/-- UDC with a dictionary: a compressed SDU, one that is not, a checksum error and the reset that it asks for; then a re-establishment. -/
def udcScenario : List Event :=
  let c : PdcpConfig := { aDrb with udc := some { bufferSize := 8, dictionary := some [1, 2, 3] } }; let k : Octets := [0x62, 0x63, 0x07, 0x00]; let k9 : Octets := [0xe2, 0x04, 0x00]
  story 1 "UE DRB1" [.configured c, .bufferIs [0, 0, 0, 0, 0, 1, 2, 3], .sduFromAbove 1 [6, 7] {}, .submits 0 (drbPdu 0 (0x89 :: k)), .carries 1, .processes [.udc, .ciphering], .blockGives [6, 7], .bufferIs [0, 0, 0, 0, 0, 1, 2, 3], .sduFromAbove 2 [8] {}, .submits 0 (drbPdu 1 [0, 8]), .carries 2,
    .receives 0 (udcFeedbackPdu false), .givesFeedback .udcFeedback (udcFeedbackPdu false) true, .resets .udcBuffer false, .receives 0 (udcFeedbackPdu true), .resets .udcBuffer true, .bufferIs [0, 0, 0, 0, 0, 0, 0, 0],
    .sduFromAbove 3 [9] {}, .submits 0 (drbPdu 2 (0xcf :: k9)), .carries 3, .settled, .reestablishmentAsked { c with continueUdc := true }, .resets .udcBuffer false, .submits 0 (drbPdu 0 (0x89 :: k)), .carries 1, .submits 0 (drbPdu 1 [0, 8]), .carries 2, .submits 0 (drbPdu 2 (0xcf :: k9)), .carries 3, .settled,
    .reestablishmentAsked c, .resets .udcBuffer true, .bufferIs [0, 0, 0, 0, 0, 1, 2, 3], .submits 0 (drbPdu 0 (0xc9 :: k)), .carries 1, .submits 0 (drbPdu 1 [0, 8]), .carries 2, .submits 0 (drbPdu 2 (0x8c :: k9)), .carries 3, .settled]
  ++ story 101 "UE DRB2" [.configured { aDrb with udc := some { bufferSize := 4 } }, .bufferIs [0, 0, 0, 0]]
  ++ story 201 "UE DRB3" [.configured { aDrb with udc := some { bufferSize := 2, sipSdp := true, dictionary := some sipDictionary } }, .bufferIs [0x67, 0x3d]]
  ++ story 301 "gNB DRB1" [.configured { c with atUe := false }, .receives 0 (drbPdu 0 [0x40, 8]), .resets .udcBuffer false, .receives 0 (drbPdu 1 (0x89 :: k)), .processes [.ciphering, .udc], .decompressesTo [6, 7], .receives 0 (drbPdu 2 (0x82 :: k9)), .decompressionFails, .submits 0 (udcFeedbackPdu true)]

def udcSubject : Subject where
  title := "NR PDCP: uplink data compression"
  members := [⟨sendingOrder.watch⟩, ⟨rohcOnlyWhereItIs.watch⟩, ⟨ehcOnlyWhereItIs.watch⟩, ⟨udcCompresses.watch⟩, ⟨udcFeedbackDelivered.watch⟩, ⟨udcUncompressedPacket.watch⟩,
    ⟨udcReservedBitsZero.watch⟩, ⟨udcSaysReset.watch⟩, ⟨udcSaysNoReset.watch⟩, ⟨udcChecksumIsRight.watch⟩, ⟨udcRemovesFlushBytes.watch⟩, ⟨udcStaticHuffman.watch⟩,
    ⟨udcNotCompressedTwice.watch⟩, ⟨bufferFilledWithZeros.watch⟩, ⟨bufferPrefilled.watch⟩, ⟨bufferResetToZeros.watch⟩, ⟨bufferIsFifo.watch⟩,
    ⟨errorResetsBuffer.watch⟩, ⟨noErrorNoReset.watch⟩, ⟨sipDictionaryLength.watch⟩, ⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨noMacOtherwise.watch⟩,
    ⟨dcSaysData.watch⟩, ⟨udcFeedbackFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩, ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩,
    ⟨mayUseUdc.watch⟩, ⟨snLengths.watch⟩, ⟨otherwiseKeepsStored.watch⟩, ⟨reestablishResetsUdc.watch⟩, ⟨reestablishContinuesUdc.watch⟩, ⟨sduSize.watch⟩,
    ⟨controlPduSize.watch⟩, ⟨deliversOnlyWithReason.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmittedKeepsCount.watch⟩, ⟨resubmitsInOrder.watch⟩,
    ⟨resubmitsBeforeNew.watch⟩, ⟨resubmitsOnlyWhatIsDue.watch⟩, ⟨waitingGoInOrder.watch⟩, ⟨sendsEverySdu.watch⟩, ⟨reestablishmentSendsAgain.watch⟩, ⟨toTheOnlyOne.watch⟩,
    ⟨udcBlockIsCompressedSdu.watch⟩, ⟨frOnlyWhenCompressed.watch⟩, ⟨udcDecompresses.watch⟩, ⟨checksumOnlyWhenCompressed.watch⟩, ⟨udcBlockIsAligned.watch⟩, ⟨sipDictionaryContent.watch⟩]
  scenario := udcScenario
  together := Or.inr (by decide +kernel)

/-- SDUs with different remaining times wait; two thresholds are configured. One SDU is recovered. -/
def volumeScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with statusReport := true, discardTimer := true, criticalBelow := some 5, reportingThresholds := [5, 9], reportsNonCritical := true, retransmitBelow := some 5, pollBelow := some 7 },
    .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1]), .remaining 1 9, .tells 0 (.retransmissionTime 1) false, .tells 0 (.pollingTime 1) false, .tells 0 (.delayCritical 1) false, .tells 0 (.delayReporting 1 2) false, .remaining 1 6, .tells 0 (.pollingTime 1) true, .tells 0 (.delayReporting 1 2) true,
    .remaining 1 4, .tells 0 (.retransmissionTime 1) true, .tells 0 (.delayCritical 1) true, .tells 0 (.delayReporting 1 1) true, .remaining 1 3, .tells 0 (.retransmissionTime 1) false, .tells 0 (.pollingTime 1) false,
    .sduFromAbove 2 [2] {}, .associates 2 1, .sduFromAbove 3 [3] {}, .associates 3 2, .sduFromAbove 4 [4] {}, .associates 4 3, .remaining 2 20, .remaining 3 8, .remaining 4 3, .counts .bufferStatus [2, 3, 4] [] 0, .counts .delayStatus [4] [] 0, .counts (.delayStatusThreshold 1) [2, 3, 4] [] 0, .counts (.delayStatusThreshold 2) [] [] 0,
    .recoveryAsked [0], .counts .bufferStatus [2, 3, 4] [1] 1, .counts .delayStatus [4] [1] 1, .counts (.delayStatusThreshold 1) [2, 3, 4] [1] 1, .submits 0 (statusReport 0 []), .submits 0 (drbPdu 0 [1]), .submits 0 (drbPdu 1 [2]), .submits 0 (drbPdu 2 [3]), .submits 0 (drbPdu 3 [4]), .tells 0 (.delayCritical 4) true, .settled]

def volumeSubject : Subject where
  title := "NR PDCP: data volume, delay status and remaining time"
  members := [⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨noMacOtherwise.watch⟩, ⟨statusFormat.watch⟩, ⟨controlTypeNotReserved.watch⟩, ⟨controlReservedBitsZero.watch⟩,
    ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨snLengths.watch⟩, ⟨sduSize.watch⟩, ⟨controlPduSize.watch⟩, ⟨deliversOnlyWithReason.watch⟩,
    ⟨amDrbTriggersStatus.watch⟩, ⟨statusComesFirst.watch⟩, ⟨statusIsSubmitted.watch⟩, ⟨fmcIsRxDeliv.watch⟩, ⟨bitmapOnlyWhenMissing.watch⟩, ⟨volumeHasUnsent.watch⟩,
    ⟨volumeHasRetransmissions.watch⟩, ⟨volumeHasControlPdus.watch⟩, ⟨volumeHasNothingElse.watch⟩, ⟨criticalHasUnsent.watch⟩, ⟨criticalHasRetransmissions.watch⟩, ⟨criticalHasControlPdus.watch⟩,
    ⟨criticalHasNothingElse.watch⟩, ⟨thresholdHasUnsent.watch⟩, ⟨thresholdHasNoOther.watch⟩, ⟨firstThresholdHasRetransmissions.watch⟩, ⟨firstThresholdHasControlPdus.watch⟩, ⟨laterThresholdsHaveNeither.watch⟩,
    ⟨indicatesCritical.watch⟩, ⟨indicatesCriticalOnlyThen.watch⟩, ⟨indicatesReporting.watch⟩, ⟨indicatesReportingOnlyThen.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩,
    ⟨resubmittedKeepsCount.watch⟩, ⟨resubmitsInOrder.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨resubmitsOnlyWhatIsDue.watch⟩, ⟨recoverySendsSamePdu.watch⟩, ⟨waitingGoInOrder.watch⟩,
    ⟨sendsEverySdu.watch⟩, ⟨recoverySendsAgain.watch⟩, ⟨associatesTxNext.watch⟩, ⟨toTheOnlyOne.watch⟩, ⟨retransmissionTimeIndicated.watch⟩, ⟨retransmissionTimeOnlyThen.watch⟩,
    ⟨pollingTimeIndicated.watch⟩, ⟨pollingTimeOnlyThen.watch⟩, ⟨retransmissionTimeNotAgain.watch⟩, ⟨pollingTimeNotAgain.watch⟩]
  scenario := volumeScenario
  together := Or.inr (by decide +kernel)

/-- PDUs with reserved bits, reserved types and too few octets come; ciphering is suspended for a while. -/
def oddPdusScenario : List Event :=
  story 1 "UE DRB1" [.configured { aDrb with security := bothFunctions }, .receives 0 [0x70, 1], .discards, .receives 0 [0x80], .discards, .receives 0 (0xf0 :: 0 :: [1, 9, 9, 9, 9]), .stores, .delivers [1],
    .securityIs false true, .sduFromAbove 1 [1] {}, .submits 0 (drbPdu 0 [1] [9, 9, 9, 9]), .protects .ciphering none, upIntegrity 0 0 7, .securityIs true true, .sduFromAbove 2 [2] {}, .submits 0 (drbPdu 1 [2] [9, 9, 9, 9]), upCiphering 1 0 7, .settled]
  ++ story 101 "UE SRB1" [.configured { anSrb with security := bothFunctions }, .sduFromAbove 1 [1] {}, .submits 0 (dataPdu anSrb 12 0 [1] [9, 9, 9, 9]), .protects .ciphering (some ⟨⟨1, 1⟩, .rrcEnc, 0, 0, 0, 2, 7⟩), .protects .integrity (some ⟨⟨2, 2⟩, .rrcInt, 0, 0, 0, 0, 3⟩), .settled]

def oddPdusSubject : Subject where
  title := "NR PDCP: reserved and invalid values, security states"
  members := [⟨srbFormat.watch⟩, ⟨shortDrbFormat.watch⟩, ⟨dataReservedBitsZero.watch⟩, ⟨srbAlwaysHasMac.watch⟩, ⟨macWhenConfigured.watch⟩, ⟨discardsReservedValues.watch⟩,
    ⟨discardsInvalidValues.watch⟩, ⟨ignoresReservedBits.watch⟩, ⟨cipheringApplied.watch⟩, ⟨integrityApplied.watch⟩, ⟨notAppliedWhenInactive.watch⟩, ⟨usesConfiguredAlgorithm.watch⟩,
    ⟨usesCount.watch⟩, ⟨uuBearerInput.watch⟩, ⟨uuDirection.watch⟩, ⟨uuCipheringKeys.watch⟩, ⟨uuIntegrityKeys.watch⟩, ⟨ciphersData.watch⟩,
    ⟨protectsHeaderAndData.watch⟩, ⟨pdcpChannels.watch⟩, ⟨otherLinks.watch⟩, ⟨rohcOnlyForData.watch⟩, ⟨ehcOnlyForData.watch⟩, ⟨udcOnlyForDrb.watch⟩,
    ⟨discardTimersOnlyForDrbs.watch⟩, ⟨snLengths.watch⟩, ⟨shortSnForSrbs.watch⟩, ⟨sduSize.watch⟩, ⟨storesTheOthers.watch⟩, ⟨deliversInOrder.watch⟩,
    ⟨deliversOnlyWithReason.watch⟩, ⟨carriesGivenSdu.watch⟩, ⟨newPduHasNextSn.watch⟩, ⟨resubmitsBeforeNew.watch⟩, ⟨waitingGoInOrder.watch⟩, ⟨sendsEverySdu.watch⟩,
    ⟨toTheOnlyOne.watch⟩]
  scenario := oddPdusScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrPdcp
