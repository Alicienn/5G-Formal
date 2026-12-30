import FiveG.NrIdle.Events

/-! What can happen to a UE, and to the NG-RAN that serves it, as NR RRC (38.331) sees it, and how to write it down.
Every rule about NR RRC reads its situations from this vocabulary and from nothing else. All the slices of 38.331 share it: they add acts, names and facts, at the end of this file or in a file of their own, and change none of those that exist.

## Writing a course of events

A course of events is a `List Event`, written with the words of `FiveG/Nas/Events.lean`: `happens`, `does`, `omits`, `holds`, `ceases`, `settles`, and `story`. What is said is an `Act`. The acts of NAS and of 38.304 (`FiveG/NrIdle/Events.lean`) keep their meaning and may be mixed with those of RRC in one course about the same UE.

    holds 1 0 "UE" isUe,
    holds 2 0 "UE" rrcIdle,
    holds 3 0 "UE" (givenByUpper fiveGSTmsi),
    happens 4 10 "UE" (askedByUpper establishmentRequest),
    does 5 10 "UE" (applying defaultMacCellGroup),
    does 6 10 "UE" (starts t300),
    does 7 10 "UE" (submitsRrc { name := rrcSetupRequest, fields := [(ueIdentity, ng5GSTmsiPart1), (establishmentCause, "mo-Signalling")] }),
    happens 8 30000 "UE" (receivesRrc { name := rrcSetup }),
    does 9 30000 "UE" (stops t300),
    does 10 30000 "UE" (entersRrc connectedState),
    does 11 30000 "UE" (submitsRrc { name := rrcSetupComplete }),
    settles 12 40000 "UE"

Each event concerns **one node**: a UE, or the NG-RAN as it serves one UE. Say `holds _ _ node isUe` or `holds _ _ node isNetwork` first: a node without it is never judged.
Numbers increase. The time is in microseconds; it counts only where a rule says so (the 60 ms of an RRCRelease, the 48 hours of a failure report, one second before a failure).

* `happens`: a **cause**: an RRC message arrives (`receivesRrc`), upper layers ask something (`askedByUpper`), lower layers indicate something (`toldByLower`), a timer expires (`expires`), or the UE meets something in RRC (`meetsInRrc`): a radio link failure, a cell selection, the end of a delay.
* `does`: a **deed**, done because of the last cause. `omits`: the UE had an occasion for it, did *not* do it, and somebody checked.
* `holds`: a **fact**, true from now on. `ceases`: false from now on.
* `settles`: the node has had all the time that it needs.

## Order

**Deeds are written after their cause, in the order in which they are done, and before the next cause of the same node.** The steps of a clause that another clause calls, such as the actions upon going to RRC_IDLE, follow the deed that calls them (`actsAs`), in the same turn.
Facts are written before the cause for which they matter: the rules read the facts as they were when the cause came.

## What is not written

* **The RRC messages that a UE submits are complete**: what the UE submits because of a cause is written before its next cause, or before `settles`. A message of `ueMessages` that is not written there was not submitted.
* **All other deeds are optional**: what is not written is unknown, and no rule is judged on it. To say that something was not done, use `omits`.
* **Facts are complete**: what is not said to hold is false. A UE supports nothing, is configured with nothing and was given nothing by upper layers until it is said.
* What follows from the events needs no fact, and the reader of `FiveG/NrRrc/Reading.lean` keeps it:
  - the RRC state: `entersRrc s` replaces the one before (`inRrc s`);
  - the timers that run: `starts` makes a timer run, `stops` and its expiry end it (`timerRuns`). A timer of an Access Category, T390, is named with `.of` and the number of the category: `(starts t390).of [3]`; `stops t390` without `.of` stops it for all of them;
  - AS security: `does securityActivated` makes the fact `asSecurityOn` hold; entering RRC_IDLE and discarding the AS security context end it;
  - SDT: `does sdtOver` ends the fact `sdtOngoing`;
  - stored values: `setsValue v x` and the fact `hasValue v x` give the value `x` to `v` (a variable, a stored identity, a field of a variable);
  - the last RRC message that the node submitted before the cause, which a message received answers, and the last one it received, whose actions may come later.

## Messages

An RRC message is an `RrcMessage`: its name, as in clause 6, with the fields that matter, each with its value: an enumerated value, the choice made, or what it was set to, in the words of the text. A field that is not in the list is absent; a field that is only present, such as `idleMeasAvailable`, has the value `present`. A field that holds several entries, such as the PagingRecords of a Paging message, is written once for each entry, in their order. Numbers go in `numbers`.
`receivesRrc m` and `submitsRrc m` carry it. A message that comes from a parent L2 U2N Relay UE in a UuMessageTransferSidelink has `fromRelay` as its way.

## Extending it

An act is a verb and names, not a constructor of a closed list. A procedure adds definitions of acts, names and facts, here at the end or in a file of its own, and changes none of those that exist. Use the words of the text.
The generic forms below cover most of what clause 5 asks: apply a configuration, release one, carry out a step, tell upper or lower layers, start a procedure, consider something, set a variable, discard something, suspend, resume or re-establish an entity, derive a key. -/
namespace FiveG.NrRrc
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part)
open FiveG.Nas (Act fact)
open FiveG.NrIdle (inRrc entersRrc)

/-! ## Messages -/

/-- An RRC message, by its name and the fields that matter. `fields`: each field with its value, an enumerated value, the choice made, or what it was set to; a field that holds several entries is written once for each. `numbers`: fields with a number as value.
From: 38.331 6.2.1, 38.331 6.2.2
Also: RRC message -/
structure RrcMessage where
  name : String := ""
  fields : List (String × String) := []
  numbers : List (String × Nat) := []
deriving DecidableEq

instance : Packs RrcMessage where
  pack m := join [pack m.name, pack m.fields, pack m.numbers]
  unpack o := let l := partsOf o; ⟨part l 0, part l 1, part l 2⟩

/-- The field is there. -/
def RrcMessage.has (m : RrcMessage) (f : String) : Bool := m.fields.any (·.1 == f) || m.numbers.any (·.1 == f)
/-- The value of the field, if it is there; for a field with several entries, the first. -/
def RrcMessage.get (m : RrcMessage) (f : String) : Option String := m.fields.lookup f
/-- The field has this value, in one of its entries. -/
def RrcMessage.says (m : RrcMessage) (f v : String) : Bool := m.fields.contains (f, v)
/-- All the values of a field with several entries. -/
def RrcMessage.all (m : RrcMessage) (f : String) : List String := (m.fields.filter (·.1 == f)).map (·.2)
def RrcMessage.number (m : RrcMessage) (f : String) : Option Nat := m.numbers.lookup f
def present := "present"

/-- Cause: the node receives this RRC message. `way`: empty, or `fromRelay` for a PagingRecord that a parent L2 U2N Relay UE forwards in a UuMessageTransferSidelink. -/
def receivesRrc (m : RrcMessage) (way : String := "") : Act := { verb := "receives the RRC message", name := m.name, value := way, about := pack m }
def fromRelay := "from the parent L2 U2N Relay UE"
/-- Deed: the node submits this RRC message to lower layers for transmission. -/
def submitsRrc (m : RrcMessage) : Act := { verb := "submits the RRC message", name := m.name, about := pack m }
/-- The submission of a message of this name, whatever its fields: what the reader writes when it finds that the message was not submitted. -/
def submitsNamed (name : String) : Act := { verb := "submits the RRC message", name := name, about := pack ({ name := name } : RrcMessage) }

/-! ### Names of messages, from clause 6 -/

def paging := "Paging"
def uuMessageTransferSidelink := "UuMessageTransferSidelink"
def rrcSetupRequest := "RRCSetupRequest"
def rrcSetup := "RRCSetup"
def rrcSetupComplete := "RRCSetupComplete"
def rrcReject := "RRCReject"
def rrcReestablishmentRequest := "RRCReestablishmentRequest"
def rrcReestablishment := "RRCReestablishment"
def rrcReestablishmentComplete := "RRCReestablishmentComplete"
def rrcResumeRequest := "RRCResumeRequest"
def rrcResumeRequest1 := "RRCResumeRequest1"
def rrcResume := "RRCResume"
def rrcResumeComplete := "RRCResumeComplete"
def rrcRelease := "RRCRelease"
def rrcReconfiguration := "RRCReconfiguration"
def rrcReconfigurationComplete := "RRCReconfigurationComplete"
def securityModeCommand := "SecurityModeCommand"
def securityModeComplete := "SecurityModeComplete"
def securityModeFailure := "SecurityModeFailure"
def counterCheck := "CounterCheck"
def counterCheckResponse := "CounterCheckResponse"
def measurementReport := "MeasurementReport"
def mbsInterestIndication := "MBSInterestIndication"
def mobilityFromNRCommand := "MobilityFromNRCommand"
def notificationMessageSidelink := "NotificationMessageSidelink"
def remoteUEInformationSidelink := "RemoteUEInformationSidelink"
def ueCapabilityInformation := "UECapabilityInformation"
def ueAssistanceInformation := "UEAssistanceInformation"
def ueInformationResponse := "UEInformationResponse"
def ulInformationTransfer := "ULInformationTransfer"
def failureInformation := "FailureInformation"
def mcgFailureInformation := "MCGFailureInformation"
def scgFailureInformation := "SCGFailureInformation"
def rrcSystemInfoRequest := "RRCSystemInfoRequest"
def ulDedicatedMessageSegment := "ULDedicatedMessageSegment"
def dedicatedSibRequest := "DedicatedSIBRequest"
def locationMeasurementIndication := "LocationMeasurementIndication"
def iabOtherInformation := "IABOtherInformation"

/-- The messages that a UE submits on Uu: when one of them is not written after a cause, the UE did not submit it. A slice that needs another one adds it here. -/
def ueMessages : List String := [rrcSetupRequest, rrcSetupComplete, rrcReestablishmentRequest, rrcReestablishmentComplete, rrcResumeRequest, rrcResumeRequest1, rrcResumeComplete,
  rrcReconfigurationComplete, securityModeComplete, securityModeFailure, counterCheckResponse, measurementReport, mbsInterestIndication, ueCapabilityInformation, ueAssistanceInformation,
  ueInformationResponse, ulInformationTransfer, failureInformation, mcgFailureInformation, scgFailureInformation, rrcSystemInfoRequest, ulDedicatedMessageSegment, dedicatedSibRequest,
  locationMeasurementIndication, iabOtherInformation]

/-! ### Names of fields and values -/

def rrcTransactionIdentifier := "rrc-TransactionIdentifier"
def ueIdentity := "ue-Identity"
def accessType := "accessType"
def pagingCauseField := "pagingCause"
def tmgiField := "tmgi"
def pagingGroupList := "pagingGroupList"
def pagingRecordList := "pagingRecordList"
def mtSdtIndication := "mt-SDT"
def establishmentCause := "establishmentCause"
def resumeCause := "resumeCause"
def reestablishmentCause := "reestablishmentCause"
def ng5GSTmsiPart1 := "ng-5G-S-TMSI-Part1"
def ng5GSTmsiPart2 := "ng-5G-S-TMSI-Part2"
def ng5GSTmsi := "ng-5G-S-TMSI"
def randomValue := "randomValue"
def ng5GSTmsiValue := "ng-5G-S-TMSI-Value"
def waitTime := "waitTime"
def suspendConfig := "suspendConfig"
def cellReselectionPriorities := "cellReselectionPriorities"
def t320Field := "t320"
def t380Field := "t380"
def redirectedCarrierInfo := "redirectedCarrierInfo"
def cnTypeField := "cnType"
def voiceFallbackIndication := "voiceFallbackIndication"
def deprioritisationReq := "deprioritisationReq"
def measIdleConfig := "measIdleConfig"
def resumeIndication := "resumeIndication"
def multicastConfigInactive := "multicastConfigInactive"
def nextHopChainingCount := "nextHopChainingCount"
def integrityProtAlgorithm := "integrityProtAlgorithm"
def cipheringAlgorithm := "cipheringAlgorithm"
def drbCountMsbInfoList := "drb-CountMSB-InfoList"
def drbCountInfoList := "drb-CountInfoList"
def setupValue := "setup"
def releaseValue := "release"

/-! ## Causes -/

/-- Cause: upper layers ask the RRC layer for this, with what they give (`detail`). -/
def askedByUpper (what : String) (detail : String := "") : Act := { verb := "is asked by upper layers", name := what, value := detail }
def establishmentRequest := "establishment of an RRC connection"
def releaseRequest := "release of the RRC connection"
def establishmentAbort := "abort of the RRC connection establishment"
def accessCheckRequest := "access barring check"
/-- Cause: lower layers indicate this to the RRC layer, with what concerns it (`detail`). -/
def toldByLower (what : String) (detail : String := "") : Act := { verb := "is told by lower layers", name := what, value := detail }
def integrityFailure := "integrity check failure"
def pucchReleaseRequest := "PUCCH release request"
def srsReleaseRequest := "SRS release request"
def posSrsInactiveReleaseRequest := "release request of the positioning SRS configuration for RRC_INACTIVE"
def dataInactivityExpiry := "expiry of DataInactivityTimer"
def releaseAcknowledged := "successful acknowledgement of the receipt of RRCRelease"
/-- Cause: something that the RRC layer meets itself or that comes from another clause. -/
def meetsInRrc (what : String) (detail : String := "") : Act := { verb := "meets in RRC", name := what, value := detail }
def releaseDelayOver := "60 ms since the reception of RRCRelease"

/-! ## Deeds -/

/-- Deed: the UE applies this configuration, or these values. -/
def applying (what : String) : Act := { verb := "applies", name := what }
/-- Deed: the UE releases this configuration, or these resources, or this entity. -/
def releasing (what : String) : Act := { verb := "releases", name := what }
/-- Deed: the UE carries out this step, named in the words of the text. -/
def carriesOut (what : String) : Act := { verb := "carries out", name := what }
/-- Deed: the UE informs upper layers of this, with this detail, such as a release cause or an Access Category. -/
def informsUpper (what : String) (detail : String := "") : Act := { verb := "informs upper layers of", name := what, value := detail }
/-- Deed: the UE forwards this to upper layers. -/
def forwardsUpper (what : String) : Act := { verb := "forwards to upper layers", name := what }
/-- Deed: the UE initiates this procedure, with this cause when it has one. -/
def initiates (procedure : String) (cause : String := "") : Act := { verb := "initiates the procedure", name := procedure, value := cause }
/-- Deed: the UE performs the actions of this clause, with this value when the clause takes one (the release cause of 5.3.11). -/
def actsAs (clause : String) (value : String := "") : Act := { verb := "performs the actions of", name := clause, value := value }
/-- Deed: the UE considers this to be so. -/
def considering (what : String) (value : String := "") : Act := { verb := "considers", name := what, value := value }
/-- Deed: the UE sets this variable, or this field of a variable, to this value. -/
def setsValue (var : String) (value : String) : Act := { verb := "sets the value", name := var, value := value }
/-- Deed: the UE discards this. -/
def discarding (what : String) : Act := { verb := "discards", name := what }
/-- Deed: the UE stores this. -/
def storing (what : String) : Act := { verb := "stores", name := what }
/-- Deed: the UE suspends, resumes, re-establishes or establishes this entity or bearer. -/
def suspending (what : String) : Act := { verb := "suspends", name := what }
def resuming (what : String) : Act := { verb := "resumes", name := what }
def reestablishing (what : String) : Act := { verb := "re-establishes", name := what }
def establishing (what : String) : Act := { verb := "establishes", name := what }
/-- Deed: the UE derives this key. -/
def derives (key : String) : Act := { verb := "derives the key", name := key }
/-- Deed: the UE configures or requests lower layers to do this; indicates it to lower layers; instructs the MAC entity to do it; indicates it to NCR-Fwd. -/
def asksLower (what : String) : Act := { verb := "asks lower layers to", name := what }
def tellsMac (what : String) : Act := { verb := "instructs the MAC entity to", name := what }
def tellsFwd (what : String) : Act := { verb := "indicates to NCR-Fwd", name := what }
/-! Deed: the UE ignores these fields of the message (the NAS `ignores`); indicates it to lower layers (the NAS `tellsLower`). -/
export FiveG.Nas (ignores tellsLower)

/-! ### Names of states, timers and common deeds -/

def idleState := "RRC_IDLE"
def inactiveState := "RRC_INACTIVE"
def connectedState := "RRC_CONNECTED"
def inConnected := inRrc connectedState

def t300 := "T300"
def t301 := "T301"
def t302 := "T302"
def t304 := "T304"
def t310 := "T310"
def t311 := "T311"
def t312 := "T312"
def t316 := "T316"
def t319 := "T319"
def t319a := "T319a"
def t320 := "T320"
def t325 := "T325"
def t330 := "T330"
def t331 := "T331"
def t342 := "T342"
def t345 := "T345"
def t346g := "T346g"
def t348 := "T348"
def t350 := "T350"
def t380 := "T380"
def t390 := "T390"
def t400 := "T400"
def t421 := "T421"
def t430 := "T430"

/-- The actions upon going to RRC_IDLE, with the release cause. -/
def goesToIdle (releaseCause : String) : Act := actsAs "5.3.11" releaseCause
def causeOther := "other"
def causeFailure := "RRC connection failure"
/-- The barring alleviation of 5.3.14.4. -/
def alleviationActions := actsAs "5.3.14.4"
def macReset := carriesOut "reset of MAC"
def cellSelection := carriesOut "cell selection as in 38.304"
def relaySelection := carriesOut "relay selection as in 5.8.15.3"
def securityActivated := considering "AS security" "activated"
def sdtOver := considering "SDT procedure" "not ongoing"
def currentCellIsPCell := considering "the current cell" "the PCell"


/-! ## Facts -/

/-- Fact: the UE is configured with this, as RRC configured it, with this value when it matters. -/
def configuredWith (what : String) (value : String := "") : Act := { verb := "is configured with", name := what, value := value }
/-- Fact: the UE supports this. -/
def supporting (what : String) : Act := { verb := "supports in RRC", name := what }
/-- Fact: this system information block of the cell has this field. -/
def sibHas (sib field : String) : Act := { verb := "has in its system information", name := field, value := sib }
/-- Fact: upper layers have given this, with this value when it matters. -/
def givenByUpper (what : String) (value : String := "") : Act := { verb := "is given by upper layers", name := what, value := value }
/-- Fact: the UE has information available in this variable, of this kind when it matters. -/
def hasInfoIn (var : String) (what : String := "") : Act := { verb := "has information in", name := var, value := what }
/-- Fact: this value is stored for this name. Kept by the reader with the values that the UE sets. -/
def hasValue (name value : String) : Act := { verb := "has the value", name := name, value := value }
/-- Fact, kept by the reader: this timer runs. -/
def timerRuns (timer : String) : Act := { verb := "has running the timer", name := timer }
/-- Fact, kept by the reader: AS security is activated. -/
def asSecurityOn := fact "with AS security activated"
/-- Fact, kept by the reader until `sdtOver`: the SDT procedure is ongoing. -/
def sdtOngoing := fact "in the SDT procedure"
/-- Fact: this is established: `srb2`, `aDrb` (a DRB or a multicast MRB). -/
def established (what : String) : Act := { verb := "has established", name := what }
def srb2Up := established "SRB2"
def drbUp := established "a DRB or a multicast MRB"
/-! Fact: the UE is an NCR-MT, the one of NR idle mode. -/
export FiveG.NrIdle (ncrMt)
/-- Fact: the UE is an IAB-MT; it is configured with MP. -/
def iabMt := fact "an IAB-MT"
def mpConfigured := configuredWith "MP"
/-- Fact: the UE acts as an L2 U2N Remote UE; as an L2 Intermediate U2N Relay UE; as an L2 U2N Relay UE in single hop, or an L2 Last U2N Relay UE; it is capable of L2 U2N Remote UE. -/
def remoteUe := fact "acting as L2 U2N Remote UE"
def intermediateRelay := fact "acting as L2 Intermediate U2N Relay UE"
def relayUe := fact "acting as L2 U2N Relay UE in single hop or as L2 Last U2N Relay UE"
def remoteCapable := fact "capable of L2 U2N Remote UE"
/-- Fact: the network node is in this state with the UE, in the words of the text. -/
def networkSees (what : String) : Act := { verb := "sees of the UE", name := what }

/-! ### Words that several clauses share

Keys, steps and facts that more than one clause of 38.331 names. A slice that needs one of them uses it from here rather than defining it again. -/

def kgnb := "KgNB"
def kRrcInt := "KRRCint"
def kRrcEnc := "KRRCenc"
def kUpInt := "KUPint"
def kUpEnc := "KUPenc"
/-- Fact, said before the cause: lower layers find that the message received passes its integrity check. Without it, the check fails. -/
def checkPasses := fact "seeing the integrity check of the message received pass"

/-- The common configuration that a UE applies before it sends a message on CCCH: default L1 values except those of SIB1, the default MAC Cell Group configuration of 9.2.2, the CCCH configuration of 9.1.1.2, timeAlignmentTimerCommon of SIB1. -/
def defaultL1 := applying "default L1 parameter values, except those that SIB1 provides"
def defaultMacCellGroup := applying "default MAC Cell Group configuration of 9.2.2"
def ccchConfiguration := applying "CCCH configuration of 9.1.1.2"
def timeAlignmentCommon := applying "timeAlignmentTimerCommon of SIB1"
/-- What an L2 U2N Remote UE, or an L2 Intermediate U2N Relay UE, sets up instead: a SRAP entity if it has none, SL-RLC0 as 9.1.1.4 specifies it, the SDAP and PDCP configuration of 9.1.1.2 for SRB0. -/
def srapIfNone := establishing "SRAP entity of 38.351, if none is established"
def slRlc0Specified := applying "specified configuration of SL-RLC0 of 9.1.1.4"
def srb0SdapPdcp := applying "SDAP and PDCP configuration of 9.1.1.2 for SRB0"
/-- Reset MAC, release the MAC configuration and re-establish RLC for all established RBs except broadcast MRBs. -/
def macResetAndRlcReestablishment := carriesOut "reset of MAC, release of the MAC configuration and re-establishment of RLC for all established RBs except broadcast MRBs"
/-- The LTM configuration release procedure of 5.3.5.18.7 for the MCG and the SCG. -/
def ltmRelease := actsAs "5.3.5.18.7"
/-- Remove the servingSecurityCellSetId of VarServingSecurityCellSetID; remove from VarMeasConfig the measIds whose reportConfig has reportType condTriggerConfig, with their reportConfigs, and the measObjects associated only to such reportConfigs. -/
def removesSecurityCellSet := discarding "servingSecurityCellSetId of VarServingSecurityCellSetID"
def removesCondTriggerMeasurements := discarding "measIds of condTriggerConfig reports with their reportConfigs, and measObjects used only by such reports, from VarMeasConfig"
/-- Tell NCR-Fwd to stop forwarding. Ask upper layers to trigger the release of the PC5 unicast link. -/
def ceaseForwarding := tellsFwd "cease forwarding"
def pc5Release := informsUpper "trigger of PC5 unicast link release"
/-- What a UE with an SL indirect path, an N3C indirect path, or acting as N3C relay UE, releases. -/
def releasesSlIndirectIds := releasing "cell identity and relay UE ID of sl-IndirectPathAddChange"
def pc5ReleaseOfIndirectPath := informsUpper "trigger of PC5 unicast link release of the SL indirect path"
def nonGppUnused := considering "the non-3GPP connection" "not used"
def slIndirectPath := configuredWith "SL indirect path"
def n3cIndirectPath := configuredWith "N3C indirect path"
def n3cRelay := fact "acting as N3C relay UE"
/-- Access barring is to be applicable, for upper layers, to all Access Categories but 0 and 2; but 0. -/
def barringExceptZeroAndTwo := informsUpper "access barring applicable to all access categories except 0 and 2"
def barringExceptZero := informsUpper "access barring applicable to all access categories except 0"
/-- An application layer measurement configuration: what the UE does when it ends, and when its RAN visible part ends. -/
def appLayerForward := carriesOut "forward measConfigAppLayerId and inform upper layers of the release of the application layer measurement configuration"
def appLayerRelease := releasing "application layer measurement configuration"
def appLayerReleaseWithVariables := releasing "application layer measurement configuration with its fields in VarAppLayerIdleConfig and VarAppLayerPLMN-ListConfig"
def appLayerDiscardReports := discarding "application layer measurement reports not fully submitted to lower layers"
def appLayerNotReporting := considering "configured to send application layer measurement reports for the measConfigAppLayerId" "not"
def ranVisibleForward := carriesOut "forward measConfigAppLayerId and inform upper layers of the release of the RAN visible application layer measurement configuration"
def ranVisibleDiscard := discarding "RAN visible application layer measurement reports from upper layers"
def ranVisibleProcedure := initiates "5.5b.1.2"
def appLayerWithIdle := configuredWith "application layer measurement configuration with appLayerIdleInactiveConfig"
def appLayerWithoutIdle := configuredWith "application layer measurement configuration without appLayerIdleInactiveConfig"
/-- Discard the logged entries of VarCSI-LogMeasReport, and those about its configuration and cell information. -/
def discardsCsiLogs := discarding "logged measurement entries, and entries of configuration and cell information, of VarCSI-LogMeasReport"


/-! ## Values of the reader

The reader keeps, for each node, the facts and the values below. -/

/-- A fact becomes true: there is one RRC state at a time. -/
def putFact (facts : List Act) (a : Act) : List Act :=
  let one := a.verb == (inRrc "").verb
  a :: facts.filter fun b => b != a && !(one && b.verb == a.verb)

/-- What a deed changes in the facts: the RRC state, the timers, AS security, SDT. -/
def afterDeed (facts : List Act) (a : Act) : List Act :=
  if a.verb == (entersRrc "").verb then
    let f := putFact facts (inRrc a.value)
    if a.value == idleState then f.filter (· != asSecurityOn) else f
  else if a.verb == "starts" then putFact facts (timerRuns a.name |>.of a.about)
  else if a.verb == "stops" then facts.filter fun b => !(b.verb == (timerRuns "").verb && b.name == a.name && (a.about.isEmpty || b.about == a.about))
  else if a == securityActivated then putFact facts asSecurityOn
  else if a == discarding "current AS security context" then facts.filter (· != asSecurityOn)
  else if a == sdtOver then facts.filter (· != sdtOngoing)
  else facts

/-- What a cause changes in the facts: the expiry of a timer ends it. -/
def afterCause (facts : List Act) (a : Act) : List Act :=
  if a.verb == "expires" then facts.filter fun b => !(b.verb == (timerRuns "").verb && b.name == a.name && (a.about.isEmpty || b.about == a.about)) else facts

/-- The value that a deed or a fact gives. -/
def setValue (values : List (String × String)) (name value : String) : List (String × String) := (name, value) :: values.filter (·.1 != name)

/-! What is said is read back as it was said. -/

example : (unpack (pack ({ name := paging, fields := [(ueIdentity, "a"), (ueIdentity, "b")], numbers := [("x", 300)] } : RrcMessage)) : RrcMessage)
    = { name := paging, fields := [(ueIdentity, "a"), (ueIdentity, "b")], numbers := [("x", 300)] } := by decide +kernel

end FiveG.NrRrc
