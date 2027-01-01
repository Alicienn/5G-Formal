import FiveG.Nas.Registration.Vocabulary

/-! More facts, causes and deeds of the registration for mobility and periodic registration update (24.501 5.5.1.3). -/
namespace FiveG.Nas

/-! ### After a REGISTRATION REJECT (5.5.1.3.5) -/
def inEmmRegistered := fact "in EMM-REGISTERED"
def givenReturnRange := fact "given a disaster return wait range"
def updatesWithOtherSlices := "registration for mobility and periodic registration update asking for S-NSSAIs of the allowed or configured NSSAI that are not rejected"
def updatesWithDefaultSlices := "registration for mobility and periodic registration update asking for the default configured NSSAI"
def memorizesTaisForSlice := regDeed "memorizes that it stored these TAIs as forbidden for roaming because of an S-NSSAI not available in the current registration area"
/-- The UE memorizes this for the current SNPN and, if it supports credentials from a credentials holder or equivalent SNPNs, for the selected entry of its subscriber data or the selected PLMN subscription. -/
def memorizesTaisForSliceSnpn := regDeed "memorizes, for the current SNPN and its entry or subscription, that it stored these TAIs as forbidden for roaming because of an S-NSSAI not available in the current registration area"
/-- Cause: in a course of events, with what came and where the UE is said first. The list comes, at an update over 3GPP access, in a REGISTRATION REJECT with #76 that the UE treats by its cause, or in a REGISTRATION ACCEPT if the UE set the CAG bit in its REGISTRATION REQUEST; in the CAG information list IE or the extended one. -/
def updateGivesCagList := regCause "the UE gets a CAG information list in the answer to its registration for mobility and periodic registration update"
/-- Cause: the UE updated to enable an emergency services fallback and was rejected with #9, #10 or #15; having then looked for an E-UTRA cell, it changes to S1 mode. -/
def toS1AfterRefusedFallback := regCause "the UE has changed to S1 mode after #9, #10 or #15 refused its update for an emergency services fallback"
/-- Cause: an S-NSSAI was rejected in the answer to an update, and the UE now deals with this S-NSSAI. In a course of events, with the rejection cause `rejectedWhy`, where the UE is and what has happened since said first. -/
def sliceRejectedAtUpdate := regCause "the UE chooses S-NSSAIs to use, one of which the answer to its registration for mobility and periodic registration update rejected"
def inRejectingNetwork := fact "in the PLMN or SNPN that rejected the S-NSSAI"
def inRejectingArea := fact "in the registration area where the S-NSSAI was rejected"
def onRejectingAccess := fact "choosing for the access over which the S-NSSAI was rejected"
def offSinceRejection := fact "switched off since the S-NSSAI was rejected"
def usimOutSinceRejection := fact "without the UICC with its USIM at some time since the S-NSSAI was rejected"
def entryNewSinceRejection := fact "given an updated entry of the list of subscriber data for the SNPN since the S-NSSAI was rejected"
def sliceTakenOutSince := fact "no longer keeping the S-NSSAI in the rejected NSSAI, by 4.6.1 or 4.6.2.2"
def attemptsRejectedSlice := regDeed "attempts to use the rejected S-NSSAI"
/-- Cause: T3526 of an S-NSSAI that the answer to an update rejected for the maximum number of UEs expires. -/
def updateT3526Expires := regCause "T3526 expires for an S-NSSAI that the answer to a registration for mobility and periodic registration update rejected"
def triesWithoutUas := regDeed "attempts again the registration procedure with the current PLMN, for services other than UAS services"
def givesReturnRangeInReject := regDeed "includes the Disaster return wait range IE in the REGISTRATION REJECT"

/-! ### At the acceptance (5.5.1.3.4) -/
def allowsFreeDefaultsInEither := regDeed "puts in the allowed or partially allowed NSSAI the S-NSSAIs that correspond to these default S-NSSAIs"
def mapsFreeDefaultsInEither := regDeed "puts these default S-NSSAIs in the allowed or partially allowed NSSAI as mapped S-NSSAIs"
def sessionInUplinkStatus := fact "one whose PDU session supports the path switching and is in the Uplink data status IE of the REGISTRATION REQUEST"
def askedToKeepOld := registrationRequestHad "the NSONR bit"
def pathSwitchAsked := registrationRequestHad "the Non-3GPP path switching information IE"
def sessionItselfEmergency := fact "one whose PDU session is an emergency PDU session"
def sessionOfOnboarding := fact "one whose PDU session was established while it was registered for onboarding services in SNPN"
def usesModeC := regDeed "operates in NSSAI inclusion mode C in the current PLMN and access type"
def takesTaiOffAreaList := regDeed "removes this TAI from the stored TAI list, if present"
def hasPdnSlice := fact "serving a UE with an active PDN connection for which interworking to 5GS is supported"
def saidEmmRegistered := registrationRequestHad "the UE status IE saying EMM-REGISTERED"
def allowsPdnSlices := regDeed "includes in the allowed NSSAI the S-NSSAI of each active PDN connection for which interworking to 5GS is supported"
def sharesNssrgWithPending := regDeed "gives a pending and an allowed NSSAI whose S-NSSAIs have together at least one common NSSRG value"
def sessionSaidGone := fact "told by the AMF, in the PDU session status IE, that the PDU session is inactive"
def emergencyPlaneUp := fact "one with user-plane resources established for its emergency PDU session"
def releasesPersistent := regDeed "performs a local release of a persistent PDU session because of the missing support"
def dropsEmergencySessionLocally := regDeed "performs a local release of the emergency PDU session because of the missing support"
def servesMusim := fact "serving a MUSIM UE"
def askedRestriction := registrationRequestHad "the Paging restriction IE"
def askedConnectionRelease := registrationRequestHad "the request type NAS signalling connection release"
def canRestrictPaging := fact "one that supports the paging restriction"
def canReleaseOnAsk := fact "one that supports the N1 NAS signalling connection release"
def saysRestrictionAccepted := regDeed "includes the 5GS additional request result IE saying that the paging restriction is accepted"
def saysRestrictionRejected := regDeed "includes the 5GS additional request result IE saying that the paging restriction is rejected"
def storesRestrictionAsked := regDeed "stores the paging restriction received and enforces it when paging"
def discardsRestrictionAsked := regDeed "discards the paging restriction received"
def endsRestriction := regDeed "deletes any stored paging restriction of the UE and stops restricting paging"
def releasesAfterAskedUpdate := regDeed "initiates the release of the NAS signalling connection after the registration procedure is completed"
def forgetsUnavailability := regDeed "deletes what it stores of the Unavailability information IE"
/-- Cause: in a course of events, once for each MA PDU session that is not inactive in the node and has user plane resources established, or being established, on the access of the message, when the other side says in the PDU session status IE that there are none; `maOnOther` is said first. -/
def amfFindsMaPlaneGone := regCause "the AMF learns from the PDU session status IE of an update that the UE has no user plane resources for an MA PDU session on the access of the message"
/-- Cause: the same in the UE, with the PDU session status IE of the REGISTRATION ACCEPT. -/
def ueFindsMaPlaneGone := regCause "the UE learns from the PDU session status IE of the answer to its update that the AMF has no user plane resources for an MA PDU session on the access of the message"
def statusIgnoredAfterS1 := fact "one that ignores the PDU session status IE of this answer, as the clause says after an inter-system change from S1 mode to N1 mode in idle mode"
def maOnOther := fact "one where the MA PDU session has user plane resources on the other access too"
def maWithMbs := fact "one whose MA PDU session is associated with multicast MBS sessions"
def maReleasedWhole := regDeed "performs a local release of this MA PDU session"
def maPlaneReleasedHere := regDeed "performs a local release of the user plane resources of this MA PDU session on the access of the message"
def leavesMaMbs := regDeed "locally leaves the multicast MBS sessions associated with this MA PDU session"

end FiveG.Nas
