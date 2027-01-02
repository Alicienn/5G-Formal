import FiveG.Nas.General.Vocabulary
import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Mobility.Vocabulary
import FiveG.Nas.Registration.Vocabulary

/-! The coordination of 5GMM with 5GSM and with EMM, the access technology restrictions, and the choice of domain by the usage setting (24.501 4.2, 4.2A, 4.3, 5.1.4). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## 5GMM and 5GSM -/

def wantsSmProcedure := genCause "the UE has a 5GSM procedure to initiate"
def during5gmm := genCause "a 5GMM procedure is under way while there is a 5GSM message to send"
def handoverOutsideArea := genCause "a handover within N1 mode or to N1 mode is under way"
def releasesAfterSor := genCause "the UE decided, on a SOR transparent container received during a registration, to release its signalling connection locally as 23.122 C.2 says"
def delivers5gsm := genCause "a 5GMM message that carries a 5GSM message of a PDU session is to be sent"
def with5gmmContext := fact "having a 5GMM context established"
def procedureCarries5gsm := fact "in a 5GMM procedure that carries the 5GSM message"
def userPlaneRequestWithoutStatus := fact "with the UE in 5GMM-CONNECTED and a service request under way for user-plane resources, sent with neither the PDU session status nor the allowed PDU session status"
def sessionNotAsked := fact "about a 5GSM message of a PDU session whose user-plane resources the service request does not ask for"
def targetOutsideArea := fact "given a target cell whose tracking area is not in the registration area"
def registrationCompleted := fact "given that the registration procedure was completed"
def completeSent := fact "after sending the REGISTRATION COMPLETE"
def connectionReleased5gsm := fact "after the release of the N1 NAS signalling connection"
def sessionTied := fact "about a PDU session that is associated with an access"
def byReachability := fact "about a downlink 5GSM message of a network-requested procedure for a PDU session of non-3GPP access, with the conditions of 5.5.1.3.4 or 5.6.1.4 met"
def answersSuchMessage := fact "answering a 5GSM message that came over 3GPP access for a PDU session of non-3GPP access"
def movesSession := fact "about a 5GSM message of request type existing PDU session or existing emergency PDU session, for a handover between 3GPP access and non-3GPP access"
def connectedOverNon := fact "in 5GMM-CONNECTED over non-3GPP access"
def answersMaRequest := fact "about a response to a request message of an MA PDU session"
def runsBothInParallel := genDeed "executes the 5GMM procedure and the 5GSM procedure in parallel"
def failsMmWithSm := genDeed "lets the 5GMM procedure fail because the 5GSM procedure that it carries failed"
def sends5gsm := genDeed "sends the 5GSM message"
def usesSessionAccess := genDeed "sends the message over the access of the PDU session"
def usesOtherAccess := genDeed "sends the message over another access than that of the PDU session"
def uses3gpp := genDeed "sends the DL NAS TRANSPORT over 3GPP access"
def answersOver3gpp := genDeed "sends the UL NAS TRANSPORT with the response over 3GPP access"
def answersOverNon := genDeed "sends the UL NAS TRANSPORT with the response over non-3GPP access"
def usesTargetAccess := genDeed "sends the UL NAS TRANSPORT over the target access"
def usesSameAccess := genDeed "sends the response over the access where the initial message came"
/-! ## Access technology restrictions -/

def restrictsTechnologies := genCause "the network restricts the access of a subscriber to access technologies"
def techListUpdated := genCause "the list of PLMNs with associated access technology restrictions of the UE is updated"
def selectsByTechnology := genCause "the UE selects a PLMN or selects or reselects a cell"
def techInfoComes := genCause "the UE receives access technology utilization control information"
def techListKept := genCause "the UE keeps its list of PLMNs with associated access technology restrictions"
def subjectBySubscription := fact "about an access technology that is subject to access technology utilization in the subscription information"
def subjectByConfiguration := fact "about an access technology that the local configuration of the serving network says to be subject to access technology utilization"
def forCurrentAndEquivalents := fact "given a type of control that covers the current PLMN and its equivalent PLMNs"
def forCurrentOnly := fact "given a type of control that covers the current PLMN only"
def deadEntries := fact "holding entries where only GSM, only UTRAN or only both are not restricted, or where all the access technologies it supports are restricted"
def ueGoesOff := fact "being switched off"
def usimGoes := fact "having its UICC with the USIM removed"
def periodDue := fact "at the end of its period, of 12 to 24 hours, for this check"
def techListFull := fact "with a full list and a new entry to insert"
def restrictsIt := genDeed "restricts the access to this access technology"
def givesTechList := genDeed "gives the lower layers the updated list of PLMNs with associated access technology restrictions"
def appliesTechList := genDeed "applies the access technology utilization control information that it has"
def replacesTechEntry := genDeed "puts the new information with the identity of the current PLMN in the list, in place of the entry that it had for it"
def dropsEquivalentEntries := genDeed "deletes all entries of PLMNs of the equivalent PLMN list, but the one of the current PLMN"
def dropsSharedEquivalentEntries := genDeed "deletes the entries of PLMNs of the equivalent PLMN list that cover the current PLMN and its equivalent PLMNs"
def dropsDeadEntries := genDeed "deletes these entries"
def keepsTechList := genDeed "keeps the list for use after the next switch-on"
def dropsTechList := genDeed "deletes the list"
def holdsOneTechEntry := genDeed "can store at least one entry"
def oneListForAll := genDeed "uses the same list for 5GMM, EMM, GMM and MM, in single-registration and in dual-registration mode"
/-! ## The usage setting and IMS voice -/

def assessesVoice := genCause "the UE evaluates whether IMS voice is available over an access type"
def assessesSupport := genCause "the UE evaluates whether it supports IMS voice over an access type"
def voiceMissing := genCause "IMS voice is not available over an access of the UE"
def becomesVoiceCentric := genCause "the usage setting of the UE changes from data centric to voice centric"
def becomesDataCentric := genCause "the usage setting of the UE changes, in single-registration mode, from voice centric to data centric"
def voiceAvailabilitySet := genCause "the UE determines the IMS voice availability, or sees it change"
def disablesForVoice := genCause "the UE disables its N1 mode capability for 3GPP access because IMS voice is not available"
def toS1AfterReject := genCause "the UE changes from N1 mode to S1 mode after a 5GSM reject made it find IMS voice not available"
def singleSetting := genCause "the UE, capable of S1 mode, has a usage setting"
def noImsSupport := fact "one that does not support IMS voice over that access"
def acceptDeniesVoice := fact "told in the REGISTRATION ACCEPT that IMS voice over PS sessions is not supported"
def acceptGrantsVoice := fact "told in the REGISTRATION ACCEPT that IMS voice over PS sessions is supported"
def imsSilent := fact "without an indication of the upper layers within its own period that it is available for voice calls in the IMS"
def imsUnavailable := fact "told by the upper layers that it is not available for voice calls in the IMS"
def imsReady := fact "told in time by the upper layers that it is available for voice calls in the IMS"
def imsOverNr := fact "supporting IMS voice over NR connected to 5GCN"
def imsOverEutra := fact "supporting IMS voice over E-UTRA connected to 5GCN"
def imsInEps := fact "supporting IMS voice in EPS"
def imsOverNon := fact "supporting IMS voice over non-3GPP access connected to 5GCN"
def noVoiceNgran := fact "without IMS voice over its NG-RAN access, in non-satellite cells"
def noVoiceSatellite := fact "without IMS voice over satellite NG-RAN access"
def noVoiceNon := fact "without IMS voice over non-3GPP access"
def only3gpp := fact "registered over 3GPP access only"
def onlyNon := fact "registered over non-3GPP access only"
def bothAccesses := fact "registered over both accesses"
def persistentEnded := fact "with the radio bearer of its persistent PDU session released"
def n1OffFor3gppVoice := fact "with its N1 mode capability for 3GPP access disabled for want of IMS voice"
def n1OffForNonVoice := fact "with its N1 mode capability for non-3GPP access disabled for want of IMS voice"
def satOffForVoice := fact "with its satellite NG-RAN capability disabled for want of IMS voice"
def epcCellNotFound := fact "without any E-UTRA cell connected to EPC found"
def epcCellThere := fact "having found an E-UTRA cell connected to EPC"
def noRetryInS1 := fact "told, with a back-off timer value, that it is not allowed to attempt the procedure again in S1 mode"
def deemsVoiceMissing := genDeed "considers IMS voice as not available over the access"
def deemsVoiceAvailable := genDeed "considers IMS voice as available over the access"
def deemsSupport3gpp := genDeed "considers that it supports IMS voice over 3GPP access"
def deemsSupportNon := genDeed "considers that it supports IMS voice over non-3GPP access"
def disableN1Non := genDeed "disables its N1 mode capability for non-3GPP access, as 4.9.3 says"
def searchesEpc := genDeed "attempts to select an E-UTRA cell connected to EPC"
def selectsVoiceDomain := genDeed "performs the voice domain selection of 24.301"
def searchesVoiceRat := genDeed "attempts to select another supported radio access technology that supports voice services"
def enablesN1For3gpp := genDeed "re-enables its N1 mode capability for 3GPP access, as 4.9.2 says"
def enablesN1Non := genDeed "re-enables its N1 mode capability for non-3GPP access, as 4.9.3 says"
def enablesSat := genDeed "re-enables its satellite NG-RAN capability, as 4.9.4 says"
def follows4324 := genDeed "proceeds as 24.301 4.3.2.4 says"
def sharesSetting := genDeed "applies one single usage setting to 5GS and EPS"
/-! ## 5GMM and EMM -/

def isCapableOfBoth := genCause "the UE in single-registration mode has 5GMM and EMM enabled"
def notRegisteredGpp := genCause "the UE in single-registration mode is not registered over 3GPP access"
def registersInN1 := genCause "a registration procedure over 3GPP access of the UE in single-registration mode succeeds in N1 mode"
def registersInS1 := genCause "an attach or a tracking area updating procedure of the UE in single-registration mode succeeds in S1 mode"
def movesToN1 := genCause "the UE in single-registration mode changes from S1 mode to N1 mode"
def movesToS1 := genCause "the UE in single-registration mode changes from N1 mode to S1 mode"
def areaAllowsService := fact "where 5.3.5.2 gives it normal service"
def areaDeniesService := fact "where 5.3.5.2 gives it non-allowed service"
def movesIdle := fact "in 5GMM-IDLE mode at the change"
def epsSessionActive := fact "with an active PDU session for which interworking with EPS is supported"
def emmWithoutPdn := fact "supporting EMM-REGISTERED without PDN connection, as the MME does"
def registeredNormalS1 := fact "registered for normal service in S1 mode"
def registeredEmergencyS1 := fact "registered for emergency bearer services in S1 mode"
def afterAttach := fact "one that succeeded in an attach"
def afterTau := fact "one that succeeded in a tracking area updating"
def oneRegistration := genDeed "maintains one common registration for 5GMM for 3GPP access and EMM"
def resetsAttachCounter := genDeed "resets the attach attempt counter"
def resetsTauCounter := genDeed "resets the tracking area updating attempt counter"
def resetsGppCounter := genDeed "resets the registration attempt counter for 3GPP access"
def updatesMobilityGpp := genDeed "initiates over 3GPP access a registration update of type mobility registration updating"
def attachesEps := genDeed "initiates the EPS attach procedure"
def startsTau := genDeed "initiates a tracking area updating procedure"
def follows4823 := genDeed "behaves as 4.8.2.3 says"
def registersEmergencyN1 := genDeed "initiates the initial registration for emergency services"

def smNeedsContextCases : List StepCase :=
  [([], [with5gmmContext], [startsSmProcedure])]

/-- The UE does not initiate a 5GSM procedure without an established 5GMM context. -/
abbrev smNeedsContext : Rule (Step wantsSmProcedure) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smNeedsContextCases
  demands x := x.done = false
  respected := { facts := [(with5gmmContext, false)], deed := startsSmProcedure, done := false }
  broken := { facts := [(with5gmmContext, false)], deed := startsSmProcedure, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smNeedsContext.watch : Watch smNeedsContext where read := fun es => onlyAbout (smNeedsContextCases.flatMap (·.2.2)) (ueSteps wantsSmProcedure .whole es)

def mmSuspendsSmCases : List StepCase :=
  [([], [procedureCarries5gsm, userPlaneRequestWithoutStatus], [sends5gsm]),
   ([], [procedureCarries5gsm, sessionNotAsked], [sends5gsm])]

/-- During a 5GMM procedure the UE and the AMF send no 5GSM message, unless the procedure carries it, or the UE in 5GMM-CONNECTED asks by a service request without PDU session status and allowed PDU session status for user-plane resources of other PDU sessions. -/
abbrev mmSuspendsSm : Rule (Step during5gmm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase mmSuspendsSmCases
  demands x := x.done = false
  respected := { facts := [(procedureCarries5gsm, false), (userPlaneRequestWithoutStatus, false)], deed := sends5gsm, done := false }
  broken := { facts := [(procedureCarries5gsm, false), (userPlaneRequestWithoutStatus, false)], deed := sends5gsm, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSuspendsSm.watch : Watch mmSuspendsSm where read := fun es => onlyAbout (mmSuspendsSmCases.flatMap (·.2.2)) (ueSteps during5gmm .whole es ++ networkSteps during5gmm .whole es)

def smRunsBesideCases : List StepCase :=
  [([procedureCarries5gsm], [], [runsBothInParallel])]

/-- When a 5GMM message carries a 5GSM message, both procedures are executed in parallel. -/
abbrev smRunsBeside : Rule (Step during5gmm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase smRunsBesideCases
  demands x := x.done = true
  respected := { facts := [(procedureCarries5gsm, true)], deed := runsBothInParallel, done := true }
  broken := { facts := [(procedureCarries5gsm, true)], deed := runsBothInParallel, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smRunsBeside.watch : Watch smRunsBeside where read := fun es => onlyAbout (smRunsBesideCases.flatMap (·.2.2)) (ueSteps during5gmm .whole es ++ networkSteps during5gmm .whole es)

def mmOutlivesSmCases : List StepCase :=
  [([procedureCarries5gsm], [], [failsMmWithSm])]

/-- The success of the 5GMM procedure does not depend on that of the 5GSM procedure that it carries. -/
abbrev mmOutlivesSm : Rule (Step during5gmm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase mmOutlivesSmCases
  demands x := x.done = false
  respected := { facts := [(procedureCarries5gsm, true)], deed := failsMmWithSm, done := false }
  broken := { facts := [(procedureCarries5gsm, true)], deed := failsMmWithSm, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmOutlivesSm.watch : Watch mmOutlivesSm where read := fun es => onlyAbout (mmOutlivesSmCases.flatMap (·.2.2)) (ueSteps during5gmm .whole es ++ networkSteps during5gmm .whole es)

def smMayGoOnCases : List StepCase :=
  [([userPlaneRequestWithoutStatus, sessionNotAsked], [], [sends5gsm])]

/-- The UE and the AMF may go on with 5GSM messages of the PDU sessions whose user-plane resources are not asked for, when the UE in 5GMM-CONNECTED does a service request without PDU session status and allowed PDU session status. -/
abbrev smMayGoOn : Rule (Step during5gmm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase smMayGoOnCases
  demands x := x.done = true
  respected := { facts := [(userPlaneRequestWithoutStatus, true), (sessionNotAsked, true)], deed := sends5gsm, done := true }
  broken := { facts := [(userPlaneRequestWithoutStatus, true), (sessionNotAsked, true)], deed := sends5gsm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smMayGoOn.watch : Watch smMayGoOn where read := fun es => onlyAbout (smMayGoOnCases.flatMap (·.2.2)) (ueSteps during5gmm .whole es ++ networkSteps during5gmm .whole es)

def smWaitsForRegistrationCases : List StepCase :=
  [([targetOutsideArea], [registrationCompleted], [sends5gsm])]

/-- While a handover within N1 mode or to N1 mode leads to a cell outside the registration area, the AMF sends no 5GSM message until the registration procedure is completed. -/
abbrev smWaitsForRegistration : Rule (Step handoverOutsideArea) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase smWaitsForRegistrationCases
  demands x := x.done = false
  respected := { facts := [(targetOutsideArea, true), (registrationCompleted, false)], deed := sends5gsm, done := false }
  broken := { facts := [(targetOutsideArea, true), (registrationCompleted, false)], deed := sends5gsm, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smWaitsForRegistration.watch : Watch smWaitsForRegistration where read := fun es => onlyAbout (smWaitsForRegistrationCases.flatMap (·.2.2)) (networkSteps handoverOutsideArea .whole es)

def smWaitsForReleaseCases : List StepCase :=
  [([completeSent], [connectionReleased5gsm, hasEmergencySession], [sends5gsm])]

/-- A UE that will release its connection locally because of a SOR transparent container sends no 5GSM message between its REGISTRATION COMPLETE and that release, unless it has an emergency PDU session. -/
abbrev smWaitsForRelease : Rule (Step releasesAfterSor) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smWaitsForReleaseCases
  demands x := x.done = false
  respected := { facts := [(completeSent, true), (connectionReleased5gsm, false), (hasEmergencySession, false)], deed := sends5gsm, done := false }
  broken := { facts := [(completeSent, true), (connectionReleased5gsm, false), (hasEmergencySession, false)], deed := sends5gsm, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smWaitsForRelease.watch : Watch smWaitsForRelease where read := fun es => onlyAbout (smWaitsForReleaseCases.flatMap (·.2.2)) (ueSteps releasesAfterSor .whole es)

def smOverItsAccessCases : List StepCase :=
  [([sessionTied], [byReachability, answersSuchMessage, movesSession, answersMaRequest], [usesSessionAccess]),
   ([answersMaRequest], [], [usesSameAccess])]

/-- A 5GMM message that carries a 5GSM message goes over the access of the PDU session, if it has one, but in the three cases of the other rules of this clause; the response to a request of an MA PDU session goes over the access where the request came. -/
abbrev smOverItsAccess : Rule (Step delivers5gsm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase smOverItsAccessCases
  demands x := x.done = true
  respected := { facts := [(sessionTied, true), (byReachability, false), (answersSuchMessage, false), (movesSession, false), (answersMaRequest, false)], deed := usesSessionAccess, done := true }
  broken := { facts := [(sessionTied, true), (byReachability, false), (answersSuchMessage, false), (movesSession, false), (answersMaRequest, false)], deed := usesSessionAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smOverItsAccess.watch : Watch smOverItsAccess where read := fun es => onlyAbout (smOverItsAccessCases.flatMap (·.2.2)) (ueSteps delivers5gsm .whole es ++ networkSteps delivers5gsm .whole es)

def smNotElsewhereCases : List StepCase :=
  [([sessionTied], [byReachability, answersSuchMessage, movesSession, answersMaRequest], [usesOtherAccess])]

/-- Outside the three exceptions and the MA PDU sessions, a 5GMM message that carries a 5GSM message does not go over another access than that of the PDU session. -/
abbrev smNotElsewhere : Rule (Step delivers5gsm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase smNotElsewhereCases
  demands x := x.done = false
  respected := { facts := [(sessionTied, true), (byReachability, false), (answersSuchMessage, false), (movesSession, false), (answersMaRequest, false)], deed := usesOtherAccess, done := false }
  broken := { facts := [(sessionTied, true), (byReachability, false), (answersSuchMessage, false), (movesSession, false), (answersMaRequest, false)], deed := usesOtherAccess, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smNotElsewhere.watch : Watch smNotElsewhere where read := fun es => onlyAbout (smNotElsewhereCases.flatMap (·.2.2)) (ueSteps delivers5gsm .whole es ++ networkSteps delivers5gsm .whole es)

def smDownOver3gppCases : List StepCase :=
  [([byReachability], [], [uses3gpp])]

/-- The AMF sends over 3GPP access the DL NAS TRANSPORT with a 5GSM message of a network-requested procedure for a PDU session of non-3GPP access, when the conditions of 5.5.1.3.4 or 5.6.1.4 are met. -/
abbrev smDownOver3gpp : Rule (Step delivers5gsm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase smDownOver3gppCases
  demands x := x.done = true
  respected := { facts := [(byReachability, true)], deed := uses3gpp, done := true }
  broken := { facts := [(byReachability, true)], deed := uses3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smDownOver3gpp.watch : Watch smDownOver3gpp where read := fun es => onlyAbout (smDownOver3gppCases.flatMap (·.2.2)) (networkSteps delivers5gsm .whole es)

def smMovesOverTargetCases : List StepCase :=
  [([movesSession], [], [usesTargetAccess])]

/-- For the handover of a PDU session between 3GPP access and non-3GPP access the UE sends the 5GSM message over the target access. -/
abbrev smMovesOverTarget : Rule (Step delivers5gsm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smMovesOverTargetCases
  demands x := x.done = true
  respected := { facts := [(movesSession, true)], deed := usesTargetAccess, done := true }
  broken := { facts := [(movesSession, true)], deed := usesTargetAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smMovesOverTarget.watch : Watch smMovesOverTarget where read := fun es => onlyAbout (smMovesOverTargetCases.flatMap (·.2.2)) (ueSteps delivers5gsm .whole es)

def smAnswerMayCases : List StepCase :=
  [([answersSuchMessage], [], [answersOver3gpp]),
   ([answersSuchMessage, connectedOverNon], [], [answersOverNon])]

/-- The UE may send the response to a 5GSM message that came over 3GPP access for a PDU session of non-3GPP access over 3GPP access, or over non-3GPP access if it is in 5GMM-CONNECTED there. -/
abbrev smAnswerMay : Rule (Step delivers5gsm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase smAnswerMayCases
  demands x := x.done = true
  respected := { facts := [(answersSuchMessage, true)], deed := answersOver3gpp, done := true }
  broken := { facts := [(answersSuchMessage, true)], deed := answersOver3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smAnswerMay.watch : Watch smAnswerMay where read := fun es => onlyAbout (smAnswerMayCases.flatMap (·.2.2)) (ueSteps delivers5gsm .whole es)

def smAnswerNotOverIdleCases : List StepCase :=
  [([answersSuchMessage], [connectedOverNon], [answersOverNon])]

/-- The UE does not send that response over non-3GPP access when it is not in 5GMM-CONNECTED there. -/
abbrev smAnswerNotOverIdle : Rule (Step delivers5gsm) where
  sources := [⟨"24.501", "4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smAnswerNotOverIdleCases
  demands x := x.done = false
  respected := { facts := [(answersSuchMessage, true), (connectedOverNon, false)], deed := answersOverNon, done := false }
  broken := { facts := [(answersSuchMessage, true), (connectedOverNon, false)], deed := answersOverNon, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smAnswerNotOverIdle.watch : Watch smAnswerNotOverIdle where read := fun es => onlyAbout (smAnswerNotOverIdleCases.flatMap (·.2.2)) (ueSteps delivers5gsm .whole es)

def onlySubjectTechnologiesCases : List StepCase :=
  [([], [subjectBySubscription, subjectByConfiguration], [restrictsIt])]

/-- The network does not restrict an access technology that is not subject to access technology utilization in the subscription information, unless its local configuration says that it is. -/
abbrev onlySubjectTechnologies : Rule (Step restrictsTechnologies) where
  sources := [⟨"24.501", "4.2A.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase onlySubjectTechnologiesCases
  demands x := x.done = false
  respected := { facts := [(subjectBySubscription, false), (subjectByConfiguration, false)], deed := restrictsIt, done := false }
  broken := { facts := [(subjectBySubscription, false), (subjectByConfiguration, false)], deed := restrictsIt, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlySubjectTechnologies.watch : Watch onlySubjectTechnologies where read := fun es => onlyAbout (onlySubjectTechnologiesCases.flatMap (·.2.2)) (networkSteps restrictsTechnologies .whole es)

def mayRestrictTechnologiesCases : List StepCase :=
  [([subjectBySubscription], [], [restrictsIt]),
   ([subjectByConfiguration], [], [restrictsIt])]

/-- The network may restrict the access of a subscriber to access technologies that are subject to it by the subscription information or by the local configuration. -/
abbrev mayRestrictTechnologies : Rule (Step restrictsTechnologies) where
  sources := [⟨"24.501", "4.2A.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRestrictTechnologiesCases
  demands x := x.done = true
  respected := { facts := [(subjectBySubscription, true)], deed := restrictsIt, done := true }
  broken := { facts := [(subjectBySubscription, true)], deed := restrictsIt, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRestrictTechnologies.watch : Watch mayRestrictTechnologies where read := fun es => onlyAbout (mayRestrictTechnologiesCases.flatMap (·.2.2)) (networkSteps restrictsTechnologies .whole es)

def lowerLayersGetTechListCases : List StepCase :=
  [([], [], [givesTechList])]

/-- The UE gives the lower layers the updated list of PLMNs with associated access technology restrictions. -/
abbrev lowerLayersGetTechList : Rule (Step techListUpdated) where
  sources := [⟨"24.501", "4.2A.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lowerLayersGetTechListCases
  demands x := x.done = true
  respected := { facts := [], deed := givesTechList, done := true }
  broken := { facts := [], deed := givesTechList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerLayersGetTechList.watch : Watch lowerLayersGetTechList where read := fun es => onlyAbout (lowerLayersGetTechListCases.flatMap (·.2.2)) (ueSteps techListUpdated .whole es)

def techListAppliedCases : List StepCase :=
  [([], [], [appliesTechList])]

/-- The UE applies the access technology utilization control information when it selects a PLMN and when it selects or reselects a cell. -/
abbrev techListApplied : Rule (Step selectsByTechnology) where
  sources := [⟨"24.501", "4.2A.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase techListAppliedCases
  demands x := x.done = true
  respected := { facts := [], deed := appliesTechList, done := true }
  broken := { facts := [], deed := appliesTechList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def techListApplied.watch : Watch techListApplied where read := fun es => onlyAbout (techListAppliedCases.flatMap (·.2.2)) (ueSteps selectsByTechnology .whole es)

def storesTechEntryCases : List StepCase :=
  [([], [], [replacesTechEntry]),
   ([forCurrentAndEquivalents], [], [dropsEquivalentEntries]),
   ([forCurrentOnly], [], [dropsSharedEquivalentEntries]),
   ([techListFull], [], [deletesOldestEntry])]

/-- The UE replaces the entry of the current PLMN by the new information; it deletes the entries of the equivalent PLMNs, but that of the current PLMN, when the information covers the equivalent PLMNs, and, when it covers the current PLMN only, those of them that cover equivalent PLMNs. When the list is full it deletes the oldest entry. -/
abbrev storesTechEntry : Rule (Step techInfoComes) where
  sources := [⟨"24.501", "4.2A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesTechEntryCases
  demands x := x.done = true
  respected := { facts := [], deed := replacesTechEntry, done := true }
  broken := { facts := [], deed := replacesTechEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesTechEntry.watch : Watch storesTechEntry where read := fun es => onlyAbout (storesTechEntryCases.flatMap (·.2.2)) (ueSteps techInfoComes .whole es)

def keepsTechListCleanCases : List StepCase :=
  [([deadEntries, ueGoesOff], [], [dropsDeadEntries]),
   ([deadEntries, usimGoes], [], [dropsDeadEntries]),
   ([deadEntries, periodDue], [], [dropsDeadEntries]),
   ([ueGoesOff], [usimGoes], [keepsTechList]),
   ([usimGoes], [], [dropsTechList]),
   ([], [], [holdsOneTechEntry, oneListForAll])]

/-- At switch-off, when the USIM is removed, and periodically each 12 to 24 hours, the UE deletes the entries where only GSM or UTRAN are not restricted, and those where all it supports is restricted. It keeps the list when switched off, deletes it when the USIM is removed, can store at least one entry, and uses the one list for 5GMM, EMM, GMM and MM in both registration modes. -/
abbrev keepsTechListClean : Rule (Step techListKept) where
  sources := [⟨"24.501", "4.2A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsTechListCleanCases
  demands x := x.done = true
  respected := { facts := [(deadEntries, true), (ueGoesOff, true)], deed := dropsDeadEntries, done := true }
  broken := { facts := [(deadEntries, true), (ueGoesOff, true)], deed := dropsDeadEntries, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsTechListClean.watch : Watch keepsTechListClean where read := fun es => onlyAbout (keepsTechListCleanCases.flatMap (·.2.2)) (ueSteps techListKept .whole es)

def techListSurvivesOffCases : List StepCase :=
  [([ueGoesOff], [usimGoes], [dropsTechList])]

/-- The UE does not delete the list because it is switched off, as long as the USIM is not removed. -/
abbrev techListSurvivesOff : Rule (Step techListKept) where
  sources := [⟨"24.501", "4.2A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase techListSurvivesOffCases
  demands x := x.done = false
  respected := { facts := [(ueGoesOff, true), (usimGoes, false)], deed := dropsTechList, done := false }
  broken := { facts := [(ueGoesOff, true), (usimGoes, false)], deed := dropsTechList, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def techListSurvivesOff.watch : Watch techListSurvivesOff where read := fun es => onlyAbout (techListSurvivesOffCases.flatMap (·.2.2)) (ueSteps techListKept .whole es)

def supportOfVoiceCases : List StepCase :=
  [([imsOverNr], [], [deemsSupport3gpp]),
   ([imsOverEutra], [], [deemsSupport3gpp]),
   ([imsInEps], [], [deemsSupport3gpp]),
   ([imsOverNon], [], [deemsSupportNon])]

/-- The UE counts as supporting IMS voice over 3GPP access when it supports it over NR or E-UTRA connected to 5GCN or in EPS, and over non-3GPP access when it supports it over non-3GPP access connected to 5GCN. -/
abbrev supportOfVoice : Rule (Step assessesSupport) where
  sources := [⟨"24.501", "4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase supportOfVoiceCases
  demands x := x.done = true
  respected := { facts := [(imsOverNr, true)], deed := deemsSupport3gpp, done := true }
  broken := { facts := [(imsOverNr, true)], deed := deemsSupport3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportOfVoice.watch : Watch supportOfVoice where read := fun es => onlyAbout (supportOfVoiceCases.flatMap (·.2.2)) (ueSteps assessesSupport .whole es)

def supportOfVoiceNotCases : List StepCase :=
  [([], [imsOverNr, imsOverEutra, imsInEps], [deemsSupport3gpp]),
   ([], [imsOverNon], [deemsSupportNon])]

/-- The UE does not count as supporting IMS voice over 3GPP access when it supports it neither over NR nor over E-UTRA connected to 5GCN nor in EPS, nor over non-3GPP access when it does not support it there. -/
abbrev supportOfVoiceNot : Rule (Step assessesSupport) where
  sources := [⟨"24.501", "4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase supportOfVoiceNotCases
  demands x := x.done = false
  respected := { facts := [(imsOverNr, false), (imsOverEutra, false), (imsInEps, false)], deed := deemsSupport3gpp, done := false }
  broken := { facts := [(imsOverNr, false), (imsOverEutra, false), (imsInEps, false)], deed := deemsSupport3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportOfVoiceNot.watch : Watch supportOfVoiceNot where read := fun es => onlyAbout (supportOfVoiceNotCases.flatMap (·.2.2)) (ueSteps assessesSupport .whole es)

def voiceNotAvailableCases : List StepCase :=
  [([noImsSupport], [], [deemsVoiceMissing]),
   ([acceptDeniesVoice], [], [deemsVoiceMissing]),
   ([acceptGrantsVoice, imsSilent], [], [deemsVoiceMissing]),
   ([acceptGrantsVoice, imsUnavailable], [], [deemsVoiceMissing])]

/-- IMS voice is not available over an access type when the UE does not support it, when the REGISTRATION ACCEPT says that the network does not, or when the network does but the upper layers say that the UE is not available for voice calls in the IMS or say nothing within its own period. -/
abbrev voiceNotAvailable : Rule (Step assessesVoice) where
  sources := [⟨"24.501", "4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase voiceNotAvailableCases
  demands x := x.done = true
  respected := { facts := [(noImsSupport, true)], deed := deemsVoiceMissing, done := true }
  broken := { facts := [(noImsSupport, true)], deed := deemsVoiceMissing, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voiceNotAvailable.watch : Watch voiceNotAvailable where read := fun es => onlyAbout (voiceNotAvailableCases.flatMap (·.2.2)) (ueSteps assessesVoice .whole es)

def voiceAvailableCases : List StepCase :=
  [([acceptGrantsVoice, imsReady], [noImsSupport, acceptDeniesVoice, imsSilent, imsUnavailable], [deemsVoiceAvailable])]

/-- IMS voice is available over an access type when none of these conditions holds; the text leaves room for other conditions of the implementation. -/
abbrev voiceAvailable : Rule (Step assessesVoice) where
  sources := [⟨"24.501", "4.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase voiceAvailableCases
  demands x := x.done = true
  respected := { facts := [(acceptGrantsVoice, true), (imsReady, true), (noImsSupport, false), (acceptDeniesVoice, false), (imsSilent, false), (imsUnavailable, false)], deed := deemsVoiceAvailable, done := true }
  broken := { facts := [(acceptGrantsVoice, true), (imsReady, true), (noImsSupport, false), (acceptDeniesVoice, false), (imsSilent, false), (imsUnavailable, false)], deed := deemsVoiceAvailable, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voiceAvailable.watch : Watch voiceAvailable where read := fun es => onlyAbout (voiceAvailableCases.flatMap (·.2.2)) (ueSteps assessesVoice .whole es)

def oneUsageSettingCases : List StepCase :=
  [([], [], [sharesSetting])]

/-- A UE capable of S1 mode has one single usage setting for 5GS and EPS. -/
abbrev oneUsageSetting : Rule (Step singleSetting) where
  sources := [⟨"24.501", "4.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneUsageSettingCases
  demands x := x.done = true
  respected := { facts := [], deed := sharesSetting, done := true }
  broken := { facts := [], deed := sharesSetting, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneUsageSetting.watch : Watch oneUsageSetting where read := fun es => onlyAbout (oneUsageSettingCases.flatMap (·.2.2)) (ueSteps singleSetting .whole es)

def voiceCentricLeavesN1Cases : List StepCase :=
  [([voiceCentric, singleRegistration, noVoiceNgran, only3gpp], [persistentSession], [disablesN1Gpp]),
   ([voiceCentric, singleRegistration, noVoiceNgran, bothAccesses, noVoiceNon], [persistentSession], [disablesN1Gpp]),
   ([voiceCentric, singleRegistration, noVoiceNgran, only3gpp, persistentEnded], [], [disablesN1Gpp]),
   ([voiceCentric, singleRegistration, noVoiceNgran, bothAccesses, noVoiceNon, persistentEnded], [], [disablesN1Gpp]),
   ([voiceCentric, singleRegistration, noVoiceSatellite], [persistentSession], [disablesSatellite]),
   ([voiceCentric, singleRegistration, noVoiceSatellite, persistentEnded], [], [disablesSatellite]),
   ([voiceCentric, singleRegistration, noVoiceNon, onlyNon], [], [disableN1Non])]

/-- A voice centric UE in single-registration mode without IMS voice over non-satellite NG-RAN, registered over 3GPP access only or also without IMS voice over the non-3GPP access where it is registered too, disables its N1 mode capability for 3GPP access; without IMS voice over satellite NG-RAN it disables its satellite NG-RAN capability; both only once the radio bearer of its persistent PDU session, if it has one, is released. Without IMS voice over non-3GPP access, when registered only there, it disables its N1 mode capability for non-3GPP access. -/
abbrev voiceCentricLeavesN1 : Rule (Step voiceMissing) where
  sources := [⟨"24.501", "4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase voiceCentricLeavesN1Cases
  demands x := x.done = true
  respected := { facts := [(voiceCentric, true), (singleRegistration, true), (noVoiceNgran, true), (only3gpp, true), (persistentSession, false)], deed := disablesN1Gpp, done := true }
  broken := { facts := [(voiceCentric, true), (singleRegistration, true), (noVoiceNgran, true), (only3gpp, true), (persistentSession, false)], deed := disablesN1Gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voiceCentricLeavesN1.watch : Watch voiceCentricLeavesN1 where read := fun es => onlyAbout (voiceCentricLeavesN1Cases.flatMap (·.2.2)) (ueSteps voiceMissing .whole es)

def voiceCentricMayLeaveN1Cases : List StepCase :=
  [([voiceCentric, singleRegistration, noVoiceNgran, bothAccesses], [noVoiceNon, persistentSession], [disablesN1Gpp]),
   ([voiceCentric, singleRegistration, noVoiceNgran, bothAccesses, persistentEnded], [noVoiceNon], [disablesN1Gpp]),
   ([voiceCentric, singleRegistration, noVoiceNon, bothAccesses, noVoiceNgran], [], [disableN1Non])]

/-- A voice centric UE in single-registration mode, registered over both accesses, may disable its N1 mode capability for 3GPP access when IMS voice is missing there and available over non-3GPP access, once its persistent PDU session, if any, lost its radio bearer; and for non-3GPP access when IMS voice is missing over both. -/
abbrev voiceCentricMayLeaveN1 : Rule (Step voiceMissing) where
  sources := [⟨"24.501", "4.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase voiceCentricMayLeaveN1Cases
  demands x := x.done = true
  respected := { facts := [(voiceCentric, true), (singleRegistration, true), (noVoiceNgran, true), (bothAccesses, true), (noVoiceNon, false), (persistentSession, false)], deed := disablesN1Gpp, done := true }
  broken := { facts := [(voiceCentric, true), (singleRegistration, true), (noVoiceNgran, true), (bothAccesses, true), (noVoiceNon, false), (persistentSession, false)], deed := disablesN1Gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voiceCentricMayLeaveN1.watch : Watch voiceCentricMayLeaveN1 where read := fun es => onlyAbout (voiceCentricMayLeaveN1Cases.flatMap (·.2.2)) (ueSteps voiceMissing .whole es)

def voiceCentricWaitsCases : List StepCase :=
  [([voiceCentric, singleRegistration, noVoiceNgran, persistentSession], [persistentEnded], [disablesN1Gpp]),
   ([voiceCentric, singleRegistration, noVoiceSatellite, persistentSession], [persistentEnded], [disablesSatellite])]

/-- A voice centric UE in single-registration mode with a persistent PDU session does not disable its N1 mode capability for 3GPP access, or its satellite NG-RAN capability, for want of IMS voice before the radio bearer of that session is released. -/
abbrev voiceCentricWaits : Rule (Step voiceMissing) where
  sources := [⟨"24.501", "4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase voiceCentricWaitsCases
  demands x := x.done = false
  respected := { facts := [(voiceCentric, true), (singleRegistration, true), (noVoiceNgran, true), (persistentSession, true), (persistentEnded, false)], deed := disablesN1Gpp, done := false }
  broken := { facts := [(voiceCentric, true), (singleRegistration, true), (noVoiceNgran, true), (persistentSession, true), (persistentEnded, false)], deed := disablesN1Gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voiceCentricWaits.watch : Watch voiceCentricWaits where read := fun es => onlyAbout (voiceCentricWaitsCases.flatMap (·.2.2)) (ueSteps voiceMissing .whole es)

def voiceSearchesCellCases : List StepCase :=
  [([voiceCentric, singleRegistration], [], [searchesEpc]),
   ([voiceCentric, singleRegistration, epcCellThere], [], [selectsVoiceDomain]),
   ([voiceCentric, singleRegistration, epcCellNotFound], [], [searchesVoiceRat])]

/-- A voice centric UE in single-registration mode that disables its N1 mode capability attempts to select an E-UTRA cell connected to EPC and then performs the voice domain selection of 24.301; when there is none it attempts to select another supported radio access technology with voice services. -/
abbrev voiceSearchesCell : Rule (Step disablesForVoice) where
  sources := [⟨"24.501", "4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase voiceSearchesCellCases
  demands x := x.done = true
  respected := { facts := [(voiceCentric, true), (singleRegistration, true)], deed := searchesEpc, done := true }
  broken := { facts := [(voiceCentric, true), (singleRegistration, true)], deed := searchesEpc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def voiceSearchesCell.watch : Watch voiceSearchesCell where read := fun es => onlyAbout (voiceSearchesCellCases.flatMap (·.2.2)) (ueSteps disablesForVoice .whole es)

def onVoiceCentricCases : List StepCase :=
  [([singleRegistration, noVoiceNgran, only3gpp], [noVoiceNon, persistentSession], [disablesN1Gpp]),
   ([singleRegistration, noVoiceNgran, only3gpp, persistentEnded], [noVoiceNon], [disablesN1Gpp]),
   ([singleRegistration, noVoiceSatellite], [], [disablesSatellite]),
   ([singleRegistration, noVoiceNgran, noVoiceNon, bothAccesses], [persistentSession], [disablesN1Gpp, disableN1Non]),
   ([singleRegistration, noVoiceNgran, noVoiceNon, bothAccesses, persistentEnded], [], [disablesN1Gpp, disableN1Non]),
   ([singleRegistration, noVoiceNgran, noVoiceNon, only3gpp], [persistentSession], [disablesN1Gpp]),
   ([singleRegistration, noVoiceNgran, noVoiceNon, only3gpp, persistentEnded], [], [disablesN1Gpp]),
   ([singleRegistration, noVoiceNgran, noVoiceNon, onlyNon], [], [disableN1Non]),
   ([singleRegistration, noVoiceNon, onlyNon], [noVoiceNgran], [disableN1Non])]

/-- A UE in single-registration mode that becomes voice centric does, by the table, what the missing IMS voice asks: it disables its N1 mode capability for 3GPP access when voice is missing over NG-RAN only and it is registered over 3GPP access only; the satellite NG-RAN capability when it is missing there; and, when it is missing over both accesses, its N1 mode capability for each access where it is registered; for non-3GPP access alone when it is missing there only and the UE is registered only there. With a persistent PDU session it waits for the release of its radio bearer before it acts on 3GPP access. -/
abbrev onVoiceCentric : Rule (Step becomesVoiceCentric) where
  sources := [⟨"24.501", "4.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onVoiceCentricCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (noVoiceNgran, true), (only3gpp, true), (noVoiceNon, false), (persistentSession, false)], deed := disablesN1Gpp, done := true }
  broken := { facts := [(singleRegistration, true), (noVoiceNgran, true), (only3gpp, true), (noVoiceNon, false), (persistentSession, false)], deed := disablesN1Gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onVoiceCentric.watch : Watch onVoiceCentric where read := fun es => onlyAbout (onVoiceCentricCases.flatMap (·.2.2)) (ueSteps becomesVoiceCentric .whole es)

def onVoiceCentricWaitsCases : List StepCase :=
  [([singleRegistration, noVoiceNgran, persistentSession], [persistentEnded], [disablesN1Gpp])]

/-- A UE in single-registration mode, registered over 3GPP access, that becomes voice centric with a persistent PDU session does not disable its N1 mode capability for 3GPP access before the radio bearer of that session is released. -/
abbrev onVoiceCentricWaits : Rule (Step becomesVoiceCentric) where
  sources := [⟨"24.501", "4.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onVoiceCentricWaitsCases
  demands x := x.done = false
  respected := { facts := [(singleRegistration, true), (noVoiceNgran, true), (persistentSession, true), (persistentEnded, false)], deed := disablesN1Gpp, done := false }
  broken := { facts := [(singleRegistration, true), (noVoiceNgran, true), (persistentSession, true), (persistentEnded, false)], deed := disablesN1Gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onVoiceCentricWaits.watch : Watch onVoiceCentricWaits where read := fun es => onlyAbout (onVoiceCentricWaitsCases.flatMap (·.2.2)) (ueSteps becomesVoiceCentric .whole es)

def onDataCentricCases : List StepCase :=
  [([n1OffFor3gppVoice], [], [enablesN1For3gpp]),
   ([n1OffForNonVoice], [], [enablesN1Non]),
   ([satOffForVoice], [], [enablesSat])]

/-- A UE in single-registration mode that becomes data centric re-enables what it had disabled for want of IMS voice: its N1 mode capability for 3GPP access or for non-3GPP access, and its satellite NG-RAN capability. -/
abbrev onDataCentric : Rule (Step becomesDataCentric) where
  sources := [⟨"24.501", "4.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onDataCentricCases
  demands x := x.done = true
  respected := { facts := [(n1OffFor3gppVoice, true)], deed := enablesN1For3gpp, done := true }
  broken := { facts := [(n1OffFor3gppVoice, true)], deed := enablesN1For3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onDataCentric.watch : Watch onDataCentric where read := fun es => onlyAbout (onDataCentricCases.flatMap (·.2.2)) (ueSteps becomesDataCentric .whole es)

def onVoiceAvailabilityCases : List StepCase :=
  [([singleRegistration, voiceCentric, noVoiceNgran, only3gpp], [noVoiceNon], [disablesN1Gpp]),
   ([singleRegistration, voiceCentric, noVoiceSatellite], [], [disablesSatellite]),
   ([singleRegistration, voiceCentric, noVoiceNon, onlyNon], [noVoiceNgran], [disableN1Non]),
   ([singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, bothAccesses], [persistentSession], [disablesN1Gpp, disableN1Non]),
   ([singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, bothAccesses, persistentEnded], [], [disablesN1Gpp, disableN1Non]),
   ([singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, only3gpp], [persistentSession], [disablesN1Gpp]),
   ([singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, only3gpp, persistentEnded], [], [disablesN1Gpp]),
   ([singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, onlyNon], [], [disableN1Non])]

/-- When the IMS voice availability of a voice centric UE in single-registration mode is determined or changes, the UE disables, by the table, its N1 mode capability for the accesses where voice is missing and it is registered, and its satellite NG-RAN capability when voice is missing there. With a persistent PDU session it waits for the release of its radio bearer before it acts on 3GPP access in the case where voice is missing over both accesses. -/
abbrev onVoiceAvailability : Rule (Step voiceAvailabilitySet) where
  sources := [⟨"24.501", "4.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onVoiceAvailabilityCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (voiceCentric, true), (noVoiceNgran, true), (only3gpp, true), (noVoiceNon, false)], deed := disablesN1Gpp, done := true }
  broken := { facts := [(singleRegistration, true), (voiceCentric, true), (noVoiceNgran, true), (only3gpp, true), (noVoiceNon, false)], deed := disablesN1Gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onVoiceAvailability.watch : Watch onVoiceAvailability where read := fun es => onlyAbout (onVoiceAvailabilityCases.flatMap (·.2.2)) (ueSteps voiceAvailabilitySet .whole es)

def onVoiceAvailabilityWaitsCases : List StepCase :=
  [([singleRegistration, voiceCentric, noVoiceNgran, noVoiceNon, persistentSession], [persistentEnded], [disablesN1Gpp])]

/-- A voice centric UE in single-registration mode, registered over 3GPP access and without IMS voice over both accesses, does not disable its N1 mode capability for 3GPP access before the radio bearer of its persistent PDU session is released. -/
abbrev onVoiceAvailabilityWaits : Rule (Step voiceAvailabilitySet) where
  sources := [⟨"24.501", "4.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onVoiceAvailabilityWaitsCases
  demands x := x.done = false
  respected := { facts := [(singleRegistration, true), (voiceCentric, true), (noVoiceNgran, true), (noVoiceNon, true), (persistentSession, true), (persistentEnded, false)], deed := disablesN1Gpp, done := false }
  broken := { facts := [(singleRegistration, true), (voiceCentric, true), (noVoiceNgran, true), (noVoiceNon, true), (persistentSession, true), (persistentEnded, false)], deed := disablesN1Gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onVoiceAvailabilityWaits.watch : Watch onVoiceAvailabilityWaits where read := fun es => onlyAbout (onVoiceAvailabilityWaitsCases.flatMap (·.2.2)) (ueSteps voiceAvailabilitySet .whole es)

def afterRejectInS1Cases : List StepCase :=
  [([noRetryInS1], [], [follows4324])]

/-- A UE that found IMS voice not available by a 5GSM reject with a back-off timer value, and that may not attempt the procedure again in S1 mode, proceeds on its change to S1 mode as 24.301 4.3.2.4 says. -/
abbrev afterRejectInS1 : Rule (Step toS1AfterReject) where
  sources := [⟨"24.501", "4.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase afterRejectInS1Cases
  demands x := x.done = true
  respected := { facts := [(noRetryInS1, true)], deed := follows4324, done := true }
  broken := { facts := [(noRetryInS1, true)], deed := follows4324, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterRejectInS1.watch : Watch afterRejectInS1 where read := fun es => onlyAbout (afterRejectInS1Cases.flatMap (·.2.2)) (ueSteps toS1AfterReject .whole es)

def oneCommonRegistrationCases : List StepCase :=
  [([], [], [oneRegistration])]

/-- A UE in single-registration mode with 5GMM and EMM enabled maintains one common registration for 5GMM for 3GPP access and EMM. -/
abbrev oneCommonRegistration : Rule (Step isCapableOfBoth) where
  sources := [⟨"24.501", "5.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneCommonRegistrationCases
  demands x := x.done = true
  respected := { facts := [], deed := oneRegistration, done := true }
  broken := { facts := [], deed := oneRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneCommonRegistration.watch : Watch oneCommonRegistration where read := fun es => onlyAbout (oneCommonRegistrationCases.flatMap (·.2.2)) (ueSteps isCapableOfBoth .whole es)

def unregisteredInBothCases : List StepCase :=
  [([], [], [entersEmm emmDeregistered, enters deregistered])]

/-- A UE in single-registration mode that is not registered over 3GPP access is in EMM-DEREGISTERED and, for 3GPP access, in 5GMM-DEREGISTERED. -/
abbrev unregisteredInBoth : Rule (Step notRegisteredGpp) where
  sources := [⟨"24.501", "5.1.4.2"⟩, ⟨"24.501", "5.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unregisteredInBothCases
  demands x := x.done = true
  respected := { facts := [], deed := entersEmm emmDeregistered, done := true }
  broken := { facts := [], deed := entersEmm emmDeregistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unregisteredInBoth.watch : Watch unregisteredInBoth where read := fun es => onlyAbout (unregisteredInBothCases.flatMap (·.2.2)) (ueSteps notRegisteredGpp .whole es)

def registeredInN1Cases : List StepCase :=
  [([areaAllowsService], [areaDeniesService], [enters registeredNormal]),
   ([areaDeniesService], [areaAllowsService], [enters registeredNonAllowed]),
   ([], [], [entersEmm "EMM-REGISTERED.NO-CELL-AVAILABLE"]),
   ([networkSupportsN26], [], [resetsGppCounter, resetsAttachCounter])]

/-- After a registration over 3GPP access in N1 mode the UE enters 5GMM-REGISTERED.NORMAL-SERVICE or NON-ALLOWED-SERVICE, as 5.3.5.2 says, and EMM-REGISTERED.NO-CELL-AVAILABLE; with the N26 interface it resets the registration attempt counter for 3GPP access and the attach attempt counter. -/
abbrev registeredInN1 : Rule (Step registersInN1) where
  sources := [⟨"24.501", "5.1.4.2"⟩, ⟨"24.501", "5.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registeredInN1Cases
  demands x := x.done = true
  respected := { facts := [(areaAllowsService, true), (areaDeniesService, false)], deed := enters registeredNormal, done := true }
  broken := { facts := [(areaAllowsService, true), (areaDeniesService, false)], deed := enters registeredNormal, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredInN1.watch : Watch registeredInN1 where read := fun es => onlyAbout (registeredInN1Cases.flatMap (·.2.2)) (ueSteps registersInN1 .whole es)

def registeredInS1Cases : List StepCase :=
  [([], [], [enters noCellAvailable, entersEmm "EMM-REGISTERED.NORMAL-SERVICE"]),
   ([networkSupportsN26], [], [resetsGppCounter]),
   ([networkSupportsN26, afterAttach], [], [resetsAttachCounter]),
   ([networkSupportsN26, afterTau], [], [resetsTauCounter])]

/-- After an attach or a tracking area updating in S1 mode the UE enters 5GMM-REGISTERED.NO-CELL-AVAILABLE for 3GPP access and EMM-REGISTERED.NORMAL-SERVICE; with the N26 interface it resets the registration attempt counter for 3GPP access and the attempt counter of the attach or of the tracking area updating. -/
abbrev registeredInS1 : Rule (Step registersInS1) where
  sources := [⟨"24.501", "5.1.4.2"⟩, ⟨"24.501", "5.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registeredInS1Cases
  demands x := x.done = true
  respected := { facts := [], deed := enters noCellAvailable, done := true }
  broken := { facts := [], deed := enters noCellAvailable, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredInS1.watch : Watch registeredInS1 where read := fun es => onlyAbout (registeredInS1Cases.flatMap (·.2.2)) (ueSteps registersInS1 .whole es)

def fromS1ToN1Cases : List StepCase :=
  [([networkSupportsN26, areaAllowsService], [areaDeniesService], [enters registeredNormal]),
   ([networkSupportsN26, areaDeniesService], [areaAllowsService], [enters registeredNonAllowed]),
   ([networkSupportsN26], [], [entersEmm "EMM-REGISTERED.NO-CELL-AVAILABLE", updatesMobilityGpp]),
   ([movesIdle, registeredNormalS1], [networkSupportsN26], [enters registeredNormal, entersEmm "EMM-REGISTERED.NO-CELL-AVAILABLE", updatesMobilityGpp]),
   ([movesIdle, registeredEmergencyS1], [networkSupportsN26], [registersEmergencyN1])]

/-- At the change from S1 mode to N1 mode the UE with the N26 interface enters the substate of 5.3.5.2 and EMM-REGISTERED.NO-CELL-AVAILABLE, and initiates over 3GPP access a registration update of type mobility registration updating. Without N26, in 5GMM-IDLE, a UE registered for normal service does the same, in NORMAL-SERVICE; one that is registered for emergency bearer services initiates the initial registration for emergency services. -/
abbrev fromS1ToN1 : Rule (Step movesToN1) where
  sources := [⟨"24.501", "5.1.4.2"⟩, ⟨"24.501", "5.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fromS1ToN1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (areaAllowsService, true), (areaDeniesService, false)], deed := enters registeredNormal, done := true }
  broken := { facts := [(networkSupportsN26, true), (areaAllowsService, true), (areaDeniesService, false)], deed := enters registeredNormal, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fromS1ToN1.watch : Watch fromS1ToN1 where read := fun es => onlyAbout (fromS1ToN1Cases.flatMap (·.2.2)) (ueSteps movesToN1 .whole es)

def fromN1ToS1Cases : List StepCase :=
  [([networkSupportsN26], [epsSessionActive, emmWithoutPdn], [enters deregistered, entersEmm emmDeregistered, attachesEps]),
   ([networkSupportsN26, emmWithoutPdn], [epsSessionActive], [entersEmm "EMM-REGISTERED.NORMAL-SERVICE", enters noCellAvailable, startsTau]),
   ([networkSupportsN26, epsSessionActive], [], [entersEmm "EMM-REGISTERED.NORMAL-SERVICE", enters noCellAvailable, startsTau]),
   ([movesIdle], [networkSupportsN26], [follows4823])]

/-- At the change from N1 mode to S1 mode with the N26 interface, a UE without active PDU session that interworks with EPS, when it or the MME does not support EMM-REGISTERED without PDN connection, enters 5GMM-DEREGISTERED for 3GPP access and EMM-DEREGISTERED and then initiates the EPS attach; otherwise it enters EMM-REGISTERED.NORMAL-SERVICE and 5GMM-REGISTERED.NO-CELL-AVAILABLE and initiates a tracking area updating. Without N26, in 5GMM-IDLE, it behaves as 4.8.2.3 says. -/
abbrev fromN1ToS1 : Rule (Step movesToS1) where
  sources := [⟨"24.501", "5.1.4.2"⟩, ⟨"24.501", "5.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fromN1ToS1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (epsSessionActive, false), (emmWithoutPdn, false)], deed := enters deregistered, done := true }
  broken := { facts := [(networkSupportsN26, true), (epsSessionActive, false), (emmWithoutPdn, false)], deed := enters deregistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fromN1ToS1.watch : Watch fromN1ToS1 where read := fun es => onlyAbout (fromN1ToS1Cases.flatMap (·.2.2)) (ueSteps movesToS1 .whole es)

end FiveG.Nas
