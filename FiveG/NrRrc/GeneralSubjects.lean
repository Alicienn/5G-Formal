import FiveG.NrRrc.General
import FiveG.NrRrc.UpperRelease
import FiveG.NrRrc.Story

/-! Rules of 38.331 clause 4, 5.1, 5.3.1, 5.3.9 and 5.3.12 that hold together, each subject with a scenario. -/
namespace FiveG.NrRrc
open FiveG.Nas (story)

/-- A UE configured for multicast and logged measurements: paging occasions in RRC_IDLE, then in RRC_INACTIVE, an SDT procedure in which it neither asks for system information nor logs, then RRC_CONNECTED in NR-DC. -/
def generalStatesScenario : List Event :=
  story 1 "UE" (aUe ++ knowing [FiveG.NrIdle.inRrc idleState, generalMulticastByUpper, configuredWith "logged measurement configuration"] ++
    uponCause (meetsInRrc "a paging occasion") [generalShortMessages, generalCnPaging, generalTmgiPaging, generalLogging] ++
    knowing [FiveG.NrIdle.inRrc inactiveState] ++
    uponCause (meetsInRrc "a paging occasion") [generalShortMessages, generalCnPaging, generalRanPaging, generalTmgiPaging, generalLogging] ++
    knowing [sdtOngoing] ++ uponCause (meetsInRrc "need of system information") [generalShortMessages] [generalLogging] ++
    ceasing [sdtOngoing] ++ knowing [inConnected, generalNrScg] ++
    uponCause (meetsInRrc "a monitoring occasion") [generalDataMonitoring, generalConsidersMode "NR-DC", generalConsidersMode "MR-DC"] ++ settling)

def generalStatesSubject : Subject where
  title := "What a UE monitors and logs in each RRC state"
  members := [⟨generalMonitorsShortMessages.watch⟩, ⟨generalMonitorsPaging.watch⟩, ⟨generalMonitorsTmgiPaging.watch⟩, ⟨generalMonitorsData.watch⟩, ⟨generalNoSiRequestInSdt.watch⟩,
    ⟨generalLogsWhenConfigured.watch⟩, ⟨generalNoLoggingInSdt.watch⟩, ⟨generalDcModes.watch⟩]
  scenario := generalStatesScenario
  together := Or.inr (by decide +kernel)

/-- In shared spectrum: the network answers a setup request unprotected, activates AS security and sets up SRB2 with a DRB; the UE reports only once security is on, and refuses a reconfiguration with sync before. -/
def generalProtectionScenario : List Event :=
  story 1 "NW" (aNetwork ++ knowing [inConnected, generalSharedFr1] ++
    uponCause (receivesRrc { name := rrcSetupRequest }) [generalProtects { name := rrcSetup } generalUnprotected, generalCapc "SRB0" "1"] ++
    uponCause (receivesRrc { name := rrcSetupComplete }) [submitsRrc { name := securityModeCommand }, generalProtects { name := securityModeCommand } generalIntegrityOnly, generalCapc "SRB1" "1",
      generalProtects { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1")] } generalBoth, generalGivesBearer 2 2] ++ settling) ++
  story 10 "UE" (aUe ++ knowing [generalSharedFr1] ++
    uponCause (meetsInRrc "a report triggered") [generalProtects { name := rrcSetupRequest } generalUnprotected] ++
    uponCause (receivesRrc { name := rrcReconfiguration, fields := [(generalWithSync, present)] }) [] ++
    uponCause (receivesRrc { name := securityModeCommand }) [integrityAtOnce, cipheringAfter, securityActivated, generalProtects { name := securityModeComplete } generalIntegrityOnly] ++
    uponCause (meetsInRrc "a report triggered") [submitsRrc { name := measurementReport }, generalProtects { name := measurementReport } generalBoth, generalCapc "SRB1" "1"] [generalDeactivates] ++
    settling)

def generalProtectionSubject : Subject where
  title := "Protection of RRC messages before and after AS security"
  members := [⟨generalProtectedOnceActive.watch⟩, ⟨generalActivationIntegrityOnly.watch⟩, ⟨generalSrb0Unprotected.watch⟩, ⟨generalNetworkProtectsSetup.watch⟩, ⟨generalCapcOne.watch⟩,
    ⟨generalBearerIsSrbIdentity.watch⟩, ⟨generalNeverDeactivated.watch⟩, ⟨generalCipheringWithIntegrity.watch⟩, ⟨generalReportsAfterSecurity.watch⟩, ⟨generalSyncNeedsSecurity.watch⟩]
  scenario := generalProtectionScenario
  together := Or.inr (by decide +kernel)

/-- A network that serves the SCG of a UE in NR-DC adds SRB2 to SRB6 with a DRB, releases another DRB and changes the algorithms with sync. -/
def generalBearersScenario : List Event :=
  story 1 "NW" (aNetwork ++ knowing generalRichFacts ++ uponCause (meetsInRrc "need of new bearers") [submitsRrc { name := securityModeCommand }, submitsRrc generalRichReconfiguration] ++ settling)

def generalBearersSubject : Subject where
  title := "Signalling and data radio bearers that the network configures"
  members := [⟨generalSrb4And6AfterSecurity.watch⟩, ⟨generalSrb5BySn.watch⟩, ⟨generalSrb3InDc.watch⟩, ⟨generalSrb2AfterSecurity.watch⟩, ⟨generalNoSplitOfOthers.watch⟩,
    ⟨generalSrb2WithBearer.watch⟩, ⟨generalKeepsABearer.watch⟩, ⟨generalAlgorithmsWithSync.watch⟩, ⟨generalNoDrbIntegrityWithNia0.watch⟩, ⟨generalMayGiveSkCounter.watch⟩]
  scenario := generalBearersScenario
  together := Or.inr (by decide +kernel)

/-- A network that activates security with the NULL algorithms for a UE in limited service mode, sets up bearers with a NAS message at once, releases the connection when the activation fails, and resumes another. -/
def generalNetworkScenario : List Event :=
  story 1 "NW" (aNetwork ++ knowing [inConnected, generalLimitedService] ++
    uponCause (receivesRrc { name := rrcSetupComplete }) [submitsRrc { name := securityModeCommand, fields := [(integrityProtAlgorithm, "nia0"), (cipheringAlgorithm, "nea0")] },
      submitsRrc { name := rrcReconfiguration, fields := [(generalSrbAdd, "2"), (generalDrbAdd, "1"), (generalNasList, present), (generalBearerConfig, present)] }] ++
    uponCause (receivesRrc { name := securityModeFailure }) [submitsRrc { name := rrcRelease }] ++
    uponCause (receivesRrc { name := rrcResumeRequest }) [submitsRrc { name := rrcResume }] ++ settling)

def generalNetworkSubject : Subject where
  title := "What the network does around AS security activation and resume"
  members := [⟨generalDownlinkPiggyback.watch⟩, ⟨generalMaySetUpBeforeConfirmation.watch⟩, ⟨generalReleaseOnFailure.watch⟩, ⟨generalResumeAnswers.watch⟩, ⟨generalNia0Limited.watch⟩]
  scenario := generalNetworkScenario
  together := Or.inr (by decide +kernel)

/-- A UE that takes a reconfiguration with fields set up and released and a list with its extension, echoes the transaction, derives a new KgNB on re-establishment, and keeps NAS messages out of a capability answer. -/
def generalReceptionScenario : List Event :=
  story 10 "UE" (aUe ++
    uponCause (receivesRrc { name := rrcReconfiguration, fields := [(rrcTransactionIdentifier, "1"), ("measGapConfig", setupValue), ("otherConfig", releaseValue), ("list", "a"), ("listExt", "b")] })
      [generalTakesField "measGapConfig", generalClearsField "otherConfig", generalUsesList "list" "listExt" ["a", "b"], submitsRrc { name := rrcReconfigurationComplete, fields := [(rrcTransactionIdentifier, "1")] }] ++
    uponCause (receivesRrc { name := rrcReestablishment }) [derives kgnb] ++
    uponCause (receivesRrc { name := "UECapabilityEnquiry" }) [submitsRrc { name := ueCapabilityInformation }] [submitsRrc { name := ueCapabilityInformation, fields := [(generalNasMessage, present)] }] ++
    settling)

def generalReceptionSubject : Subject where
  title := "How a UE takes in a message of the network"
  members := [⟨generalEchoesTransaction.watch⟩, ⟨generalAppliesSetup.watch⟩, ⟨generalClearsRelease.watch⟩, ⟨generalCombinesLists.watch⟩, ⟨generalUplinkPiggyback.watch⟩, ⟨generalKeysChange.watch⟩]
  scenario := generalReceptionScenario
  together := Or.inr (by decide +kernel)

/-- A UE that releases PUCCH and SRS resources at the request of lower layers, does not release its connection to save power, then releases it at the request of upper layers, with barring of the PCell. -/
def upperScenario : List Event :=
  story 10 "UE" (aUe ++ knowing [inConnected, upperPucchCell, configuredWith "srs-PosTx-Hopping"] ++
    uponCause (toldByLower pucchReleaseRequest) [upperCsiResources, upperLtmCsiResources, upperSrResources, upperInitiatedReport] ++
    uponCause (toldByLower srsReleaseRequest) [upperSrsResources] ++
    uponCause (toldByLower posSrsInactiveReleaseRequest) [upperPosInactive, upperHopping] ++
    knowing [upperForPowerSaving] ++ uponCause (meetsInRrc "a quiet moment") [] [upperInitiation] ++ ceasing [upperForPowerSaving] ++
    uponCause (askedByUpper releaseRequest upperBarringDetail) [upperInitiation, upperTreatsBarred, goesToIdle causeOther] ++ settling)

def upperSubject : Subject where
  title := "Release asked by upper layers, and PUCCH and SRS release asked by lower layers"
  members := [⟨upperInitiatesOnRequest.watch⟩, ⟨upperOnlyOnRequest.watch⟩, ⟨upperNotForPowerSaving.watch⟩, ⟨upperBarsPCell.watch⟩, ⟨upperGoesToIdle.watch⟩,
    ⟨upperReleasesPucch.watch⟩, ⟨upperReleasesSrs.watch⟩]
  scenario := upperScenario
  together := Or.inr (by decide +kernel)


end FiveG.NrRrc
