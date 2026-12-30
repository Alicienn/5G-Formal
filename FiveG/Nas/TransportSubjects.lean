import FiveG.Nas.Subjects
import FiveG.Nas.TransportUe
import FiveG.Nas.TransportNetwork
import FiveG.Nas.TransportDownlink

/-! The subjects of the NAS transport procedures (24.501 5.4.5, 8.2.10, 8.2.11): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas

/-- A UE that sends a payload of each kind. -/
def transportUeKindsScenario : List Event :=
  story 100 "UE1" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))] [])
  ++ story 200 "UE2" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))] [])
  ++ story 300 "UE3" (know [isUe] ++ lack []
    ++ on (isToTransport lppContainer) [sends .gpp (ulTransportOf 3 [1, 2] (tlv 0x24 [7]))] [])
  ++ story 400 "UE4" (know [isUe, forPru] ++ lack []
    ++ on (isToTransport lcsContainer) [sends .gpp (ulTransportOf 7 [1, 2] ([0x91]))] [])
  ++ story 500 "UE5" (know [isUe] ++ lack [outsideLadnArea]
    ++ on (isToTransport ciotContainer) [sends .gpp (ulTransportOf 8 [1, 2] ([0x12, 5]))] [])
  ++ story 600 "UE6" (know [isUe, outsideLadnArea] ++ lack []
    ++ on (isToTransport ciotContainer) [] [] ++ ends)
  ++ story 700 "UE7" (know [isUe] ++ lack []
    ++ on (isToTransport multiplePayloads) [performs entriesFilling] [])
  ++ story 800 "UE8" (know [isUe, (prefersSmsOver .gpp), (registered .gpp), (registered .non), (smsAvailableOver .gpp)] ++ lack []
    ++ on (isToTransport smsPayload) [] [(ulSent.over .non)])

def transportUeKindsSubject : Subject where
  title := "The UL NAS TRANSPORT for each kind of payload"
  members := [⟨namesPayloadType.watch⟩, ⟨setsPayloadContent.watch⟩, ⟨givesRoutingInformation.watch⟩, ⟨marksPru.watch⟩, ⟨givesCiotSession.watch⟩, ⟨noCiotOutsideLadn.watch⟩, ⟨fillsEntries.watch⟩, ⟨smsOverPreferredAccess.watch⟩]
  scenario := transportUeKindsScenario
  together := Or.inr (by decide +kernel)

/-- A UE that sends 5GSM messages with each piece of PDU session information. -/
def transportUeSessionScenario : List Event :=
  story 10100 "UE101" (know [isUe, hasForTransport sessionIdIe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))] [])
  ++ story 10200 "UE102" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))] [])
  ++ story 10300 "UE103" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x59, 4] ++ [0x81])), ulHolds oldValue] [])
  ++ story 10400 "UE104" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xd1 5 1) ([0x12, 5]))] [] ++ ends)
  ++ story 10500 "UE105" (know [isUe, supportsNaps, amfSupportsNaps] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81] ++ tlv 0x4e [1]))] [])

def transportUeSessionSubject : Subject where
  title := "The PDU session information in the UL NAS TRANSPORT"
  members := [⟨givesSessionInformation.watch⟩, ⟨setsSessionId.watch⟩, ⟨setsSessionValues.watch⟩, ⟨elementsOnlyWith.watch⟩, ⟨givesPathSwitching.watch⟩]
  scenario := transportUeSessionScenario
  together := Or.inr (by decide +kernel)

/-- A UE that acknowledges steering of roaming information and UE parameters update data, with what it supports. -/
def transportUeAcksScenario : List Event :=
  story 20100 "UE201" (know [isUe] ++ lack []
    ++ on (isToTransport sorContainer) [sends .gpp (ulTransportOf 4 [3] ([]))] [])
  ++ story 20200 "UE202" (know [isUe, supportsCredentialsHolder] ++ lack [snpnMode]
    ++ on (isToTransport sorContainer) [sends .gpp (ulTransportOf 4 [7] ([]))] [])
  ++ story 20300 "UE203" (know [isUe] ++ lack []
    ++ on (isToTransport upuContainer) [sends .gpp (ulTransportOf 6 [1] ([]))] [])

def transportUeAcksSubject : Subject where
  title := "The acknowledgements of steering of roaming and of UE parameters update"
  members := [⟨acknowledgesSor.watch⟩, ⟨maySignalSnpnSi.watch⟩, ⟨acknowledgesUpu.watch⟩]
  scenario := transportUeAcksScenario
  together := Or.inr (by decide +kernel)

/-- A UE that sends UL NAS TRANSPORT messages with and without each optional IE. -/
def transportUlPresenceScenario : List Event :=
  story 30100 "UE301" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))] [])
  ++ story 30200 "UE302" (know [isUe, afterReactivation] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x59, 4] ++ [0x81]))] [])
  ++ story 30300 "UE303" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))] [])
  ++ story 30400 "UE304" (know [isUe] ++ lack [registeredForOnboarding]
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81] ++ tlv 0x22 [1] ++ tlv 0x25 [3, 0x69, 0x6d, 0x73]))] [])
  ++ story 30500 "UE305" (know [isUe] ++ lack []
    ++ on (isToTransport smsPayload) [sends .gpp (ulTransportOf 2 [1, 2] ([]))] [] ++ ends)
  ++ story 30600 "UE306" (know [isUe] ++ lack []
    ++ on (isToTransport lppContainer) [sends .gpp (ulTransportOf 3 [1, 2] (tlv 0x24 [7]))] [])
  ++ story 30700 "UE307" (know [isUe] ++ lack []
    ++ on (isToTransport lcsContainer) [sends .gpp (ulTransportOf 7 [1, 2] (tlv 0x24 [7]))] [])
  ++ story 30800 "UE308" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))] [] ++ ends)
  ++ story 30900 "UE309" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81] ++ [0xa1]))] [])
  ++ story 31000 "UE310" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xd1 5 1) ([0x12, 5]))] [] ++ ends)
  ++ story 31100 "UE311" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81] ++ [0xf1]))] [])
  ++ story 31200 "UE312" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81] ++ tlv 0x4e [1]))] [])
  ++ story 31300 "UE313" (know [isUe] ++ lack []
    ++ on (isToTransport smsPayload) [sends .gpp (ulTransportOf 2 [1, 2] ([]))] [] ++ ends)
  ++ story 31400 "UE314" (know [isUe, canGiveAlternative] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81] ++ tlv 0x5a [2]))] [])
  ++ story 31500 "UE315" (know [isUe] ++ lack []
    ++ on (isToTransport lcsContainer) [sends .gpp (ulTransportOf 7 [1, 2] ([0x90]))] [])
  ++ story 31600 "UE316" (know [isUe] ++ lack []
    ++ on (isToTransport n1SmInformation) [sends .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))] [] ++ ends)

def transportUlPresenceSubject : Subject where
  title := "The optional IEs of the UL NAS TRANSPORT"
  members := [⟨ulHasSessionId.watch⟩, ⟨ulHasOldSessionId.watch⟩, ⟨ulHasRequestType.watch⟩, ⟨ulMayHaveSliceAndDnn.watch⟩, ⟨ulSliceAndDnnOnlyThen.watch⟩, ⟨ulHasAdditionalInformation.watch⟩, ⟨ulMayHaveAdditionalInformation.watch⟩, ⟨ulAdditionalInformationOnlyThen.watch⟩, ⟨ulMayHaveMaInformation.watch⟩, ⟨ulMaInformationOnlyThen.watch⟩, ⟨ulMayHaveReleaseAssistance.watch⟩, ⟨ulMayHavePathSwitching.watch⟩, ⟨ulPathSwitchingOnlyThen.watch⟩, ⟨ulHasAlternativeSlice.watch⟩, ⟨ulMayHavePayloadInformation.watch⟩, ⟨ulPayloadInformationOnlyThen.watch⟩]
  scenario := transportUlPresenceScenario
  together := Or.inr (by decide +kernel)

/-- A UE whose access attempt is barred while it has an UL NAS TRANSPORT to send, then freed. -/
def transportUeBarredScenario : List Event :=
  story 40100 "UE401" (know [isUe] ++ lack [forSmsOnCategory6]
    ++ on (isToTransport smsPayload) [] ++ on accessBarred [] [] ++ ends)
  ++ story 40200 "UE402" (know [isUe] ++ lack []
    ++ on (isToTransport smsPayload) [] ++ on accessBarred [performs staysInCell, performs cellReselection] [])
  ++ story 40300 "UE403" (know [isUe, forSmsOnCategory6, (registered .gpp), (registered .non), (smsAvailableOver .non)] ++ lack []
    ++ on (isToTransport smsPayload) [] ++ on accessBarred [(ulSent.over .non)] [])
  ++ story 40400 "UE404" (know [isUe] ++ lack []
    ++ on (isToTransport smsPayload) [] ++ on barringAlleviated [sends .gpp (ulTransportOf 2 [1, 2] ([]))] [])
  ++ story 40500 "UE405" (know [isUe] ++ lack []
    ++ on (isToTransport smsPayload) [] ++ on rrcSuspended [aborts transportProcedure] [])
  ++ story 40600 "UE406" (know [isUe] ++ lack []
    ++ on macAsked [performs macCalculation, givesMacDown, increments uplinkCount] [])

def transportUeBarredSubject : Subject where
  title := "The UE-initiated NAS transport when access is barred"
  members := [⟨barredSendsNothing.watch⟩, ⟨barredStaysInCell.watch⟩, ⟨barredSmsOverNon3gpp.watch⟩, ⟨unbarredSends.watch⟩, ⟨suspendedAborts.watch⟩, ⟨calculatesMac.watch⟩]
  scenario := transportUeBarredScenario
  together := Or.inr (by decide +kernel)

/-- A UE that holds back UL NAS TRANSPORT messages while T3447 or T3346 runs, sends the exempted ones, and sends again later. -/
def transportUeTimersScenario : List Event :=
  story 50100 "UE501" (know [isUe, (runs t3447)] ++ lack [highPriority, pagedConnection, reachedWhileConnected, exceptionData]
    ++ on (isToTransport smsPayload) [] [] ++ ends)
  ++ story 50200 "UE502" (know [isUe, (runs t3346)] ++ lack [highPriority]
    ++ on (isToTransport smsPayload) [] [] ++ ends)
  ++ story 50300 "UE503" (know [isUe, updatePendingForSlicing, hasEmergencySession, requestIs initialRequest] ++ lack [requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest]
    ++ on (isToTransport n1SmInformation) [] [] ++ ends)
  ++ story 50400 "UE504" (know [isUe] ++ lack []
    ++ on (isToTransport smsPayload) [] ++ on (registrationSucceeds .gpp) [sends .gpp (ulTransportOf 2 [1, 2] ([]))] [])
  ++ story 50500 "UE505" (know [isUe, taiChanged] ++ lack [inTaiList]
    ++ on transportNotTransmitted [aborts transportProcedure, sends .gpp (registrationRequest 2 gutiExample)] [])

def transportUeTimersSubject : Subject where
  title := "The UL NAS TRANSPORT while T3447 or T3346 runs"
  members := [⟨holdsDuringT3447.watch⟩, ⟨holdsDuringT3346.watch⟩, ⟨holdsForEmergencyUpdate.watch⟩, ⟨maySendWhenFreed.watch⟩, ⟨failureElsewhereUpdates.watch⟩]
  scenario := transportUeTimersScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that forwards 5GSM messages for PDU sessions that have a PDU session routing context. -/
def transportAmfSessionScenario : List Event :=
  story 60100 "AMF601" (know [isNetwork, (routingContext).of (session 5)] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5]))) [sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe] [])
  ++ story 60200 "AMF602" (know [isNetwork, (routingContext).of (session 5), (sliceAllowedForAccess).of (session 5)] ++ lack [(emergencyRouting).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x82]))) [sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf sliceIe, sendsTowardsSmf requestItem] [])
  ++ story 60300 "AMF603" (know [isNetwork, (routingContext).of (session 5), (emergencyRouting).of (session 5)] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x84]))) [sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf requestItem] [])
  ++ story 60400 "AMF604" (know [isNetwork, smfIdRetrieved] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x82]))) [stores routingContextItem, setsSmfId retrievedSmfId, sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf sliceIe, sendsTowardsSmf requestItem] [])
  ++ story 60500 "AMF605" (know [isNetwork, emergencySmfIdRetrieved] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x84]))) [stores routingContextItem, setsSmfId retrievedSmfId, sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf requestItem] [])

def transportAmfSessionSubject : Subject where
  title := "The AMF forwards 5GSM messages with a routing context"
  members := [⟨forwardsWithContext.watch⟩, ⟨forwardsExisting.watch⟩, ⟨forwardsExistingEmergency.watch⟩, ⟨forwardsRetrieved.watch⟩, ⟨forwardsRetrievedEmergency.watch⟩]
  scenario := transportAmfSessionScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that selects an SMF, an S-NSSAI and a DNN for new PDU sessions, and forwards the 5GSM message. -/
def transportAmfNewScenario : List Event :=
  story 70100 "AMF701" (know [isNetwork, smfSelected] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [stores routingContextItem, setsSmfId subscriptionSmfId, sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf sliceIe, sendsTowardsSmf dnnIe, sendsTowardsSmf requestItem] [])
  ++ story 70200 "AMF702" (know [isNetwork] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [performs smfSelection] [])
  ++ story 70300 "AMF703" (know [isNetwork, oneAllowedSlice] ++ lack [registeredForOnboarding, hasPartiallyAllowed, nsAosProvided, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [usesAsSlice sliceOfAllowed] [])
  ++ story 70400 "AMF704" (know [isNetwork] ++ lack [registeredForOnboarding, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81] ++ tlv 0x25 [3, 0x69, 0x6d, 0x73]))) [usesAsDnn dnnRequested] [])
  ++ story 70500 "AMF705" (know [isNetwork, supportsReplacement, sliceToReplace] ++ lack [registeredForOnboarding, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [performs alternativeRetrieval, performs configurationUpdate] [])
  ++ story 70600 "AMF706" (know [isNetwork, registeredForOnboarding, onboardingSlice] ++ lack [onboardingSmf, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [usesAsSlice sliceForOnboarding] [])

def transportAmfNewSubject : Subject where
  title := "The AMF selects an SMF for a new PDU session"
  members := [⟨forwardsNew.watch⟩, ⟨selectsSmf.watch⟩, ⟨choosesSlice.watch⟩, ⟨choosesDnn.watch⟩, ⟨retrievesAlternative.watch⟩, ⟨choosesForOnboarding.watch⟩]
  scenario := transportAmfNewScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that forwards initial emergency requests and requests with an old PDU session ID. -/
def transportAmfEmergencyScenario : List Event :=
  story 80100 "AMF801" (know [isNetwork, smfSelected] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x83]))) [stores routingContextItem, setsSmfId selectedSmfId, stores emergencyItem, sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf requestItem] [])
  ++ story 80200 "AMF802" (know [isNetwork, emergencyRouting.of (session 9)] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x83]))) [stores routingContextItem, setsSmfId otherEmergencySmfId, sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf requestItem] [])
  ++ story 80300 "AMF803" (know [isNetwork, reuseRequested, routingContext.of (session 4)] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x59, 4] ++ [0x81]))) [stores routingContextItem, setsSmfId oldSmfId, sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf oldSessionItem, sendsTowardsSmf dnnIe, sendsTowardsSmf requestItem] [])
  ++ story 80400 "AMF804" (know [isNetwork, reallocationRequested, ladnDnnRequested, routingContext.of (session 4)] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x59, 4] ++ [0x81]))) [performs ladnPresence] [])

def transportAmfEmergencySubject : Subject where
  title := "The AMF forwards emergency and reallocated PDU sessions"
  members := [⟨forwardsNewEmergency.watch⟩, ⟨forwardsSecondEmergency.watch⟩, ⟨forwardsReusedSmf.watch⟩, ⟨forwardsReallocatedSmf.watch⟩]
  scenario := transportAmfEmergencyScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that forwards each other kind of payload to its node. -/
def transportAmfOthersScenario : List Event :=
  story 90100 "AMF901" (know [isNetwork] ++ lack [noSmsf, satelliteNotAllowedHere, lspNotAllowedHere]
    ++ on (receives .gpp (ulTransportOf 2 [1, 2] ([]))) [sendsToNode smsf contentItem] [])
  ++ story 90200 "AMF902" (know [isNetwork, (routingContext).of (session 5)] ++ lack []
    ++ on (receives .gpp (ulTransportOf 8 [1, 2] ([0x12, 5]))) [sendsTowardsSmf contentItem] [])
  ++ story 90300 "AMF903" (know [isNetwork] ++ lack []
    ++ on (receives .gpp (ulTransportOf 15 [1, 0, 3, 0x12, 1, 7] ([]))) [performs entriesDecoding, performs entriesHandling] [])

def transportAmfOthersSubject : Subject where
  title := "The AMF forwards the other payloads"
  members := [⟨forwardsPayload.watch⟩, ⟨forwardsCiotData.watch⟩, ⟨handlesEntries.watch⟩]
  scenario := transportAmfOthersScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that sends back 5GSM messages for congestion, the maximum number of PDU sessions, NSSAA, UAS services and service gap control. -/
def transportAmfRefusalScenario : List Event :=
  story 100100 "AMF1001" (know [isNetwork, dnnCongested] ++ lack [highPriority]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backF, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 22] ++ tlv 0x37 [0x21]))] [])
  ++ story 100200 "AMF1002" (know [isNetwork, (runs t3447)] ++ lack [highPriority, pagedConnection, supportsServiceGap, terminatingSent]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backF, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 22] ++ tlv 0x37 [0x21]))] [])
  ++ story 100300 "AMF1003" (know [isNetwork, (runs t3447)] ++ lack [highPriority, pagedConnection, supportsServiceGap, terminatingSent]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backF, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 22] ++ tlv 0x37 [0x21]))] [])
  ++ story 100400 "AMF1004" (know [isNetwork, maxSessionsReached] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backH, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 65]))] [])
  ++ story 100500 "AMF1005" (know [isNetwork, nbN1, prefersUserPlaneCiot, userPlaneCiotAccepted, userPlaneAtMaximum] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [backOrOn] [])
  ++ story 100600 "AMF1006" (know [isNetwork, nbN1, prefersUserPlaneCiot, userPlaneCiotAccepted, userPlaneAtMaximum] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x82]))) [sendsBack backH1, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 92]))] [])
  ++ story 100700 "AMF1007" (know [isNetwork, underNsAos, outsideNsAos] ++ lack [supportsLocationValidity]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backH6, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 69] ++ tlv 0x37 [0x21]))] [])
  ++ story 100800 "AMF1008" (know [isNetwork, nssaaUnderWay, keepsByPolicy] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backH2, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 100900 "AMF1009" (know [isNetwork, forUas, uasMarked] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backH5, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 79]))] [])
  ++ story 101000 "AMF1010" (know [isNetwork, (runs t3447)] ++ lack [highPriority, pagedConnection, supportsServiceGap, terminatingSent]
    ++ on (receives .gpp (ulTransportOf 8 [1, 2] ([0x12, 5]))) [sendsBack backL2, sends .gpp (dlTransportOf 8 [1, 2] ([0x12, 5] ++ [0x58, 22] ++ tlv 0x37 [0x21]))] [])
  ++ story 101100 "AMF1011" (know [isNetwork, (runs t3447)] ++ lack [highPriority, pagedConnection, supportsServiceGap, terminatingSent]
    ++ on (receives .gpp (ulTransportOf 2 [1, 2] ([]))) [aborts transportProcedure] [])

def transportAmfRefusalSubject : Subject where
  title := "The AMF sends back 5GSM messages that it does not forward"
  members := [⟨congestionSendsBack.watch⟩, ⟨gapSendsBack.watch⟩, ⟨gapMayGiveRemaining.watch⟩, ⟨maxSessionsSendsBack.watch⟩, ⟨userPlaneFullChoice.watch⟩, ⟨userPlaneFullSendsBack.watch⟩, ⟨nsAosMaySendBack.watch⟩, ⟨nssaaSendsBack.watch⟩, ⟨uasSendsBack.watch⟩, ⟨gapSendsBackCiot.watch⟩, ⟨gapAborts.watch⟩]
  scenario := transportAmfRefusalScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that meets each abnormal case of the UE-initiated NAS transport. -/
def transportAmfAbnormalScenario : List Event :=
  story 110100 "AMF1101" (know [isNetwork] ++ lack [smfSelected, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 110200 "AMF1102" (know [isNetwork] ++ lack [subscribedSmfId, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x82]))) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 110300 "AMF1103" (know [isNetwork, sliceRefused] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 110400 "AMF1104" (know [isNetwork, routingContext.of (session 4)] ++ lack [reuseRequested, reallocationRequested, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x59, 4] ++ [0x81]))) [performs smfSelection] [])
  ++ story 110500 "AMF1105" (know [isNetwork, oneAllowedSlice, routingContext.of (session 4)] ++ lack [reuseRequested, reallocationRequested, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x59, 4] ++ [0x81]))) [usesAsSlice sliceOfAllowed] [])
  ++ story 110600 "AMF1106" (know [isNetwork, smfSelected, routingContext.of (session 4)] ++ lack [reuseRequested, reallocationRequested, (routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x59, 4] ++ [0x81]))) [stores routingContextItem, setsSmfId selectedSmfId, sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf oldSessionItem, sendsTowardsSmf sliceIe, sendsTowardsSmf dnnIe, sendsTowardsSmf requestItem] [])
  ++ story 110700 "AMF1107" (know [isNetwork, (routingContext).of (session 5), (emergencyRouting).of (session 5)] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x83]))) [sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf requestItem] [])
  ++ story 110800 "AMF1108" (know [isNetwork, (routingContext).of (session 5), (emergencyRouting).of (session 5)] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x82]))) [sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe, sendsTowardsSmf requestItem] [])
  ++ story 110900 "AMF1109" (know [isNetwork] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x83] ++ tlv 0x22 [1]))) [ignores receivedSliceDnn] [])
  ++ story 111000 "AMF1110" (know [isNetwork, (routingContext).of (session 5)] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [performs localRelease, performs smfLocalRelease, performs asWithoutContext] [])
  ++ story 111100 "AMF1111" (know [isNetwork, nonAllowedArea] ++ lack [highPriority]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backI, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 28]))] [])
  ++ story 111200 "AMF1112" (know [isNetwork, satelliteNotAllowedHere] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81]))) [sendsBack backI1, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 78]))] [])
  ++ story 111300 "AMF1113" (know [isNetwork, (routingContext).of (session 5)] ++ lack [highPriority, (emergencyRouting).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xd1 5 1) ([0x12, 5]))) [sendsTowardsSmf smItem, sendsTowardsSmf sessionIdIe] [])
  ++ story 111400 "AMF1114" (know [isNetwork, movesToNon3gpp, (controlPlaneOnly).of (session 5)] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x82]))) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 111500 "AMF1115" (know [isNetwork, ladnDnnRequested] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x86]))) [sendsBack backH3, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 111600 "AMF1116" (know [isNetwork, ladnDnnRequested] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xc1 5 1) ([0x12, 5] ++ [0x81] ++ [0xa1]))) [] [sendsTowardsSmf maInfoIe])
  ++ story 111700 "AMF1117" (know [isNetwork, noSmsf] ++ lack []
    ++ on (receives .gpp (ulTransportOf 2 [1, 2] ([]))) [aborts transportProcedure] [])
  ++ story 111800 "AMF1118" (know [isNetwork] ++ lack [(routingContext).of (session 5)]
    ++ on (receives .gpp (ulTransportOf 8 [1, 2] ([0x12, 5]))) [sendsBack backL1, sends .gpp (dlTransportOf 8 [1, 2] ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 111900 "AMF1119" (know [isNetwork, (runs t3447), supportsServiceGap] ++ lack [highPriority, pagedConnection, terminatingSent]
    ++ on (receives .gpp (ulTransportOf 8 [1, 2] ([0x12, 5]))) [sendsBack backL1, sends .gpp (dlTransportOf 8 [1, 2] ([0x12, 5] ++ [0x58, 90]))] [])

def transportAmfAbnormalSubject : Subject where
  title := "The abnormal cases at the AMF"
  members := [⟨failureSendsBack.watch⟩, ⟨maySendBack.watch⟩, ⟨sliceRefusedSendsBack.watch⟩, ⟨shouldReselect.watch⟩, ⟨reselectsWith.watch⟩, ⟨shouldForwardReselected.watch⟩, ⟨shouldForwardEmergencyAgain.watch⟩, ⟨mayForwardExistingToEmergency.watch⟩, ⟨emergencyIgnoresSliceDnn.watch⟩, ⟨releasesOldContext.watch⟩, ⟨areaSendsBack.watch⟩, ⟨locationMaySendBack.watch⟩, ⟨forwardsExempted.watch⟩, ⟨controlPlaneOnlySendsBack.watch⟩, ⟨ladnMaSendsBack.watch⟩, ⟨ladnKeepsMa.watch⟩, ⟨abortsUnforwardable.watch⟩, ⟨ciotMaySendBack.watch⟩, ⟨gapSendsBackCiotData.watch⟩]
  scenario := transportAmfAbnormalScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that transports to the UE a payload of each kind, and each payload that it sends back. -/
def transportAmfDownlinkScenario : List Event :=
  story 120100 "AMF1201" (know [isNetwork] ++ lack [skipAllowed]
    ++ on (isGivenForUe fromSmf) [sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5]))] [])
  ++ story 120200 "AMF1202" (know [isNetwork] ++ lack [supportsEventNotification]
    ++ on (isGivenForUe eventForUpperLayers) [] [] ++ ends)
  ++ story 120300 "AMF1203" (know [isNetwork, accessChoiceNeeded, (registered .gpp), (registered .non), smsAllowedInContext, micoMode, (connected .non)] ++ lack [(connected .gpp)]
    ++ on (isGivenForUe fromSmsf) [sends .non (dlTransportOf 2 [1, 2] ([])), (dlSent.over .non)] [])
  ++ story 120400 "AMF1204" (know [isNetwork, accessChoiceNeeded, (registered .gpp), (registered .non), (deliveryFailed .gpp)] ++ lack []
    ++ on (isGivenForUe fromSmsf) [sends .non (dlTransportOf 2 [1, 2] ([])), (dlSent.over .non)] [])
  ++ story 120500 "AMF1205" (know [isNetwork] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xcb 5 0) [0x12, 5])) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 120600 "AMF1206" (know [isNetwork, dnnUnsupported] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xcb 5 0) [0x12, 5])) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 91]))] [])
  ++ story 120700 "AMF1207" (know [isNetwork, dnnUnsupported] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xcb 5 0) [0x12, 5])) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 91] ++ tlv 0x37 [0x21]))] [])
  ++ story 120800 "AMF1208" (know [isNetwork] ++ lack [dnnUnsupported]
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xcb 5 0) [0x12, 5])) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [] ++ ends)

def transportAmfDownlinkSubject : Subject where
  title := "The DL NAS TRANSPORT for each payload"
  members := [⟨transportsToUe.watch⟩, ⟨noEventNotificationElse.watch⟩, ⟨smsAccessChoice.watch⟩, ⟨smsMayResend.watch⟩, ⟨returnsPayload.watch⟩, ⟨givesReturnCause.watch⟩, ⟨mayGiveBackOffForDnn.watch⟩, ⟨noBackOffForRouting.watch⟩]
  scenario := transportAmfDownlinkScenario
  together := Or.inr (by decide +kernel)

/-- An AMF that sends DL NAS TRANSPORT messages with and without each optional IE. -/
def transportDlPresenceScenario : List Event :=
  story 130100 "AMF1301" (know [isNetwork] ++ lack []
    ++ on (isGivenForUe fromSmf) [sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5]))] [])
  ++ story 130200 "AMF1302" (know [isNetwork] ++ lack []
    ++ on (isGivenForUe fromSmf) [sends .gpp (dlTransportOf 3 [1, 2] (tlv 0x24 [7]))] [])
  ++ story 130300 "AMF1303" (know [isNetwork] ++ lack []
    ++ on (isGivenForUe fromSmf) [sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5]))] [] ++ ends)
  ++ story 130400 "AMF1304" (know [isNetwork] ++ lack []
    ++ on (receives .gpp (ulTransportOf 1 (sessionMessage 0xcb 5 0) [0x12, 5])) [sendsBack backE, sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 90]))] [])
  ++ story 130500 "AMF1305" (know [isNetwork] ++ lack []
    ++ on (isGivenForUe fromSmf) [sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ tlv 0x37 [0x21]))] [])
  ++ story 130600 "AMF1306" (know [isNetwork] ++ lack []
    ++ on (isGivenForUe fromSmf) [sends .gpp (dlTransportOf 15 [1, 0, 3, 0x12, 1, 7] ([]))] [] ++ ends)
  ++ story 130700 "AMF1307" (know [isNetwork] ++ lack []
    ++ on (isGivenForUe fromSmf) [sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 78] ++ tlv 0x3a [0x21]))] [])
  ++ story 130800 "AMF1308" (know [isNetwork] ++ lack []
    ++ on (isGivenForUe fromSmf) [sends .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5]))] [] ++ ends)

def transportDlPresenceSubject : Subject where
  title := "The optional IEs of the DL NAS TRANSPORT"
  members := [⟨dlHasSessionId.watch⟩, ⟨dlHasAdditionalInformation.watch⟩, ⟨dlAdditionalInformationOnlyThen.watch⟩, ⟨dlHasCause.watch⟩, ⟨dlMayHaveBackOff.watch⟩, ⟨dlBackOffOnlyThen.watch⟩, ⟨dlMayHaveLowerBound.watch⟩, ⟨dlLowerBoundOnlyThen.watch⟩]
  scenario := transportDlPresenceScenario
  together := Or.inr (by decide +kernel)

/-- A UE that receives a payload of each kind and hands it on. -/
def transportUeDownlinkScenario : List Event :=
  story 140100 "UE1401" (know [isUe] ++ lack []
    ++ on (receives .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5]))) [handsTo5gsm] [])
  ++ story 140200 "UE1402" (know [isUe] ++ lack []
    ++ on (receives .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 22]))) [notForwarded dnnCongestion, passesBackOff] [])
  ++ story 140300 "UE1403" (know [isUe, fromSatelliteCombination] ++ lack []
    ++ on (receives .gpp (dlTransportOf 1 (sessionMessage 0xcb 5 0) ([0x12, 5] ++ [0x58, 78]))) [sendsNoTransport, setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes lastTai, deletes taiList, starts locationTimer, enters plmnSearch, performs plmnSelection] [])
  ++ story 140400 "UE1404" (know [isUe] ++ lack []
    ++ on (receives .gpp (dlTransportOf 8 [1, 2] ([0x12, 5] ++ [0x58, 22]))) [notForwarded ciotCongestion, passesBackOff, passesSessionId] [])
  ++ story 140500 "UE1405" (know [isUe, establishing, providedDnn, providedSlice] ++ lack []
    ++ on (receives .gpp (dlTransportOf 8 [1, 2] ([0x12, 5]))) [stopsFor t3396 theDnn, stopsFor t3584 (dnnAndSlice theDnn theSlice), stopsFor t3585 theSlice] [])

def transportUeDownlinkSubject : Subject where
  title := "The UE handles each payload of a DL NAS TRANSPORT"
  members := [⟨handsOnPayload.watch⟩, ⟨passesNotForwarded.watch⟩, ⟨locationRefusalStops.watch⟩, ⟨passesCiotNotForwarded.watch⟩, ⟨ciotStopsTimers.watch⟩]
  scenario := transportUeDownlinkScenario
  together := Or.inr (by decide +kernel)

/-- A UE that receives steering of roaming information and UE parameters update data, checked or not. -/
def transportUeSteeringScenario : List Event :=
  story 150100 "UE1501" (know [isUe, checksPass sorContainer] ++ lack []
    ++ on (receives .gpp (dlTransportOf 4 [0] ([]))) [stores sorCounter, performs annexC] [])
  ++ story 150200 "UE1502" (know [isUe, checksPass sorContainer] ++ lack []
    ++ on (receives .gpp (dlTransportOf 4 [12] ([]))) [sends .gpp (ulTransportOf 4 [3] ([]))] [])
  ++ story 150300 "UE1503" (know [isUe] ++ lack [checksPass sorContainer]
    ++ on (receives .gpp (dlTransportOf 4 [0] ([]))) [discardsPayload, performs annexC] [])
  ++ story 150400 "UE1504" (know [isUe, checksPass upuContainer] ++ lack []
    ++ on (receives .gpp (dlTransportOf 6 [0] ([]))) [stores upuCounter] [])
  ++ story 150500 "UE1505" (know [isUe, checksPass upuContainer, upuHas routingIndicatorData, uiccReceived] ++ lack []
    ++ on (receives .gpp (dlTransportOf 6 [2] ([]))) [sends .gpp (ulTransportOf 6 [1] ([]))] [])
  ++ story 150600 "UE1506" (know [isUe, checksPass upuContainer, upuHas defaultNssaiData] ++ lack [upuHas routingIndicatorData]
    ++ on (receives .gpp (dlTransportOf 6 [4] ([]))) [waitsFor idleEntry, sends .gpp (registrationRequest 2 gutiExample)] [])
  ++ story 150700 "UE1507" (know [isUe, checksPass upuContainer, upuHas routingIndicatorData, refreshReceived, (registered .gpp)] ++ lack []
    ++ on (receives .gpp (dlTransportOf 6 [4] ([]))) [waitsFor emergencyEnd, goesIdleOrInactive, performs deregistrationProcedure, deletes guti5g, (initial (comesToSend registrationRequestName))] [])
  ++ story 150800 "UE1508" (know [isUe, checksPass upuContainer, upuHas meRoutingData, (registered .gpp)] ++ lack [(registered .non)]
    ++ on (receives .gpp (dlTransportOf 6 [4] ([]))) [waitsFor emergencyEnd, goesIdleOrInactive, performs deregistrationProcedure, deletes guti5g, (initial (comesToSend registrationRequestName))] [])
  ++ story 150900 "UE1509" (know [isUe] ++ lack [checksPass upuContainer]
    ++ on (receives .gpp (dlTransportOf 6 [0] ([]))) [discardsPayload] [])

def transportUeSteeringSubject : Subject where
  title := "Steering of roaming and UE parameters update at the UE"
  members := [⟨appliesSor.watch⟩, ⟨acknowledgesSteering.watch⟩, ⟨discardsFailedSor.watch⟩, ⟨appliesUpu.watch⟩, ⟨acknowledgesUpdate.watch⟩, ⟨reregistersAfterUpdate.watch⟩, ⟨reregistersAfterRoutingIndicator.watch⟩, ⟨reregistersAfterMeRoutingIndicator.watch⟩, ⟨discardsFailedUpu.watch⟩]
  scenario := transportUeSteeringScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
