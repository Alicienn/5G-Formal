import FiveG.Nas.Session.EstablishmentAbnormalUe
import FiveG.Nas.Story

/-! The subjects of EstablishmentAbnormalUe.lean: 5GSM: abnormal cases of the PDU session establishment in the UE (24.501 6.4.1.6). -/
namespace FiveG.Nas

def establishmentAbnormalUe1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe, emergencyRequest] ++ lack [] ++ on t3580Expires [tellsUpper "failure of the procedure"] ++ ends)
  ++ story 1100 "Est1r0x1" (know [isUe, emergencyRequest] ++ lack [] ++ on t3580Expires [reRegistersForEmergency] ++ ends)
  ++ story 1200 "Est1r1x0" (know [isUe] ++ lack [emergencyRequest, fifthT3580] ++ on t3580Expires [retransmitsRequest, starts t3580] ++ ends)
  ++ story 1300 "Est1r2x0" (know [isUe, fifthT3580] ++ lack [emergencyRequest] ++ on t3580Expires [abortsEstablishment, releasesPtiValue, setsTransactionState transactionInactive] ++ ends)
  ++ story 1400 "Est1r3x0" (know [isUe, emergencyRequest, asksHandover] ++ lack [] ++ on t3580Expires [keepsSourceAccess] ++ ends)
  ++ story 1500 "Est1r3x1" (know [isUe, asksHandover, fifthT3580] ++ lack [emergencyRequest] ++ on t3580Expires [keepsSourceAccess] ++ ends)
  ++ story 1600 "Est1r4x0" (know [isUe, notForwardedFor routingFailure] ++ lack [] ++ on establishmentNotForwarded [stops t3580, abortsEstablishment] ++ ends)
  ++ story 1700 "Est1r4x1" (know [isUe, notForwardedFor areaRestriction] ++ lack [] ++ on establishmentNotForwarded [stops t3580, abortsEstablishment] ++ ends)
  ++ story 1800 "Est1r4x2" (know [isUe, notForwardedFor locationRefusal] ++ lack [] ++ on establishmentNotForwarded [stops t3580, abortsEstablishment] ++ ends)
  ++ story 1900 "Est1r4x3" (know [isUe, notForwardedFor uasRefusal] ++ lack [] ++ on establishmentNotForwarded [stops t3580, abortsEstablishment] ++ ends)
  ++ story 2000 "Est1r4x4" (know [isUe, notForwardedFor maxSessions] ++ lack [] ++ on establishmentNotForwarded [stops t3580, abortsEstablishment] ++ ends)
  ++ story 2100 "Est1r4x5" (know [isUe, notForwardedFor unexpectedCause] ++ lack [] ++ on establishmentNotForwarded [stops t3580, abortsEstablishment] ++ ends)
  ++ story 2200 "Est1r4x6" (know [isUe, notForwardedFor routingFailure, asksHandover] ++ lack [] ++ on establishmentNotForwarded [keepsSourceAccess] ++ ends)
  ++ story 2300 "Est1r4x7" (know [isUe, notForwardedFor areaRestriction, asksHandover] ++ lack [] ++ on establishmentNotForwarded [keepsSourceAccess] ++ ends)
  ++ story 2400 "Est1r5x0" (know [isUe, uasRefusedUntilDeregistered] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc] ++ ends)
  ++ story 2500 "Est1r6x0" (know [isUe, smMessageIs releaseCommandName, establishingIt, forMaOtherAccess] ++ lack [withIe accessTypeIe, asksHandover] ++ on getsNetworkSm [proceedsWithRelease, abortsEstablishment, stops t3580, releasesPtiValue, setsTransactionState transactionInactive] ++ ends)
  ++ story 2600 "Est1r6x1" (know [isUe, smMessageIs releaseCommandName, establishingIt, forMaOtherAccess, accessTypeFirst] ++ lack [asksHandover] ++ on getsNetworkSm [proceedsWithRelease, abortsEstablishment, stops t3580, releasesPtiValue, setsTransactionState transactionInactive] ++ ends)
  ++ story 2700 "Est1r6x2" (know [isUe, smMessageIs releaseCommandName, establishingIt, asksHandover] ++ lack [] ++ on getsNetworkSm [abortsEstablishment, proceedsWithRelease] ++ ends)
  ++ story 2800 "Est1r6x3" (know [isUe, smMessageIs releaseCommandName, establishingIt] ++ lack [forMaOtherAccess, asksHandover] ++ on getsNetworkSm [ignores "PDU SESSION RELEASE COMMAND", goesOnWithEstablishment] ++ ends)
  ++ story 2900 "Est1r6x4" (know [isUe, smMessageIs releaseCommandName, establishingIt, forMaOtherAccess, withIe accessTypeIe] ++ lack [accessTypeFirst, asksHandover] ++ on getsNetworkSm [ignores "PDU SESSION RELEASE COMMAND", goesOnWithEstablishment] ++ ends)
  ++ story 3000 "Est1r7x0" (know [isUe, smMessageIs modificationCommandName, establishingIt, forMaOtherAccess] ++ lack [asksHandover] ++ on getsNetworkSm [goesOnWithEstablishment, proceedsWithModification] ++ ends)
  ++ story 3100 "Est1r7x1" (know [isUe, smMessageIs modificationCommandName, establishingIt, asksHandover] ++ lack [] ++ on getsNetworkSm [goesOnWithEstablishment, abortsNetworkModification] ++ ends)
  ++ story 3200 "Est1r8x0" (know [isUe, overOtherAccessOfMa, differsFromStored] ++ lack [estPdnAsResource] ++ on getsEstablishmentAccept [releasesLocally, registersOverBothWithStatus] ++ ends)
  ++ story 3300 "Est1r8x1" (know [isUe, maSession, estPdnAsResource, acceptOverNon3gpp, differsFromMapped] ++ lack [] ++ on getsEstablishmentAccept [releasesLocally, registersOverNon3gppWithStatus, updatesTrackingAreaWithStatus] ++ ends)

def establishmentAbnormalUe1Subject : Subject where
  title := "5GSM: abnormal cases of the PDU session establishment in the UE, part 1"
  members := [⟨mayActOnEmergencyExpiry.watch⟩, ⟨retransmitsAtExpiry.watch⟩, ⟨abortsAtFifthExpiry.watch⟩, ⟨keepsSourceAccessAtExpiry.watch⟩, ⟨abortsWhenNotForwarded.watch⟩, ⟨noEstablishmentAfterUasRefusal.watch⟩, ⟨releaseDuringEstablishment.watch⟩, ⟨modificationDuringEstablishment.watch⟩, ⟨releasesOnMismatchOverOtherAccess.watch⟩]
  scenario := establishmentAbnormalUe1Scenario
  together := Or.inr (by decide +kernel)

def establishmentAbnormalUe2Scenario : List Event :=
  story 1000 "Est2r0x0" (know [isUe, asksHandover, forTransferTo3gpp] ++ lack [] ++ on notifiedNon3gpp [abortsEstablishment, stops t3580, handsOverByServiceRequest] ++ ends)
  ++ story 1100 "Est2r1x0" (know [isUe, establishmentOverExisting] ++ lack [lastSendAfterT3580, smAfterRequest] ++ on establishmentCut [resendsSm establishmentRequestName, stops t3580, starts t3580] ++ ends)

def establishmentAbnormalUe2Subject : Subject where
  title := "5GSM: abnormal cases of the PDU session establishment in the UE, part 2"
  members := [⟨handsOverAfterNotification.watch⟩, ⟨mayRetransmitAfterCut.watch⟩]
  scenario := establishmentAbnormalUe2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
