import FiveG.Nas.Session.Services
import FiveG.Nas.Story

/-! The subjects of small data rate control, serving PLMN rate control, Reliable Data Service, header compression for control plane CIoT, edge computing, redundant PDU sessions, maximum group data rate and UL PDU set based handling (24.501 6.2.13 to 6.2.20). -/
namespace FiveG.Nas

def smServices1aScenario : List Event :=
  story 1000 "S0ar0x0" (know [isUe, rateControlGiven, nbN1] ++ on hasUplinkData [keepsRateLimit] ++ ends)
  ++   story 1100 "S0ar0x1" (know [isUe, rateControlGiven, wbN1] ++ on hasUplinkData [keepsRateLimit] ++ ends)
  ++   story 2000 "S0ar1x0" (know [isUe] ++ on getsRateControl [givesRatesUp] ++ ends)
  ++   story 3000 "S0ar2x0" (know [isNetwork, indicatedCiot] ++ on givesSessionParameters [givesRateControl] ++ ends)
  ++   story 3100 "S0ar2x1" (know [isNetwork, indicatedCiot, alsoGivesRateControl] ++ on givesSessionParameters [givesExceptionRateControl] ++ ends)
  ++   story 4000 "S0ar3x0" (know [isNetwork] ++ lack [indicatedCiot] ++ on givesSessionParameters [] [givesRateControl, givesExceptionRateControl] ++ ends)
  ++   story 4100 "S0ar3x1" (know [isNetwork] ++ lack [alsoGivesRateControl] ++ on givesSessionParameters [] [givesExceptionRateControl] ++ ends)
  ++   story 5000 "S0ar4x0" (know [isUe, rateLimitReached, additionalAllowed, additionalParameters] ++ lack [additionalLimitReached] ++ on hasExceptionReport [sendsExceptionReport] ++ ends)
  ++   story 5100 "S0ar4x1" (know [isUe, rateLimitReached, additionalAllowed] ++ lack [additionalParameters] ++ on hasExceptionReport [sendsExceptionReport] ++ ends)
  ++   story 6000 "S0ar5x0" (know [isUe, rateLimitReached] ++ lack [additionalAllowed] ++ on hasExceptionReport [] [sendsExceptionReport] ++ ends)
  ++   story 6100 "S0ar5x1" (know [isUe, rateLimitReached, additionalAllowed, additionalParameters, additionalLimitReached] ++ on hasExceptionReport [] [sendsExceptionReport] ++ ends)
  ++   story 7000 "S0ar6x0" (know [isNetwork, rateControlApplied] ++ on releasesSession [storesRateStatus] ++ ends)
  ++   story 8000 "S0ar7x0" (know [isNetwork] ++ lack [rateControlApplied] ++ on releasesSession [] [storesRateStatus] ++ ends)
  ++   story 9000 "S0ar8x0" (know [isNetwork, indicatedCiot, rateStatusStored] ++ on acceptsSession [givesInitialRateControl] ++ ends)
  ++   story 10000 "S0ar9x0" (know [isNetwork] ++ lack [indicatedCiot] ++ on acceptsSession [] [givesInitialRateControl] ++ ends)
  ++   story 10100 "S0ar9x1" (know [isNetwork] ++ lack [rateStatusStored] ++ on acceptsSession [] [givesInitialRateControl] ++ ends)

def smServices1aSubject : Subject where
  title := "5GSM: rate controls and services, part 1"
  members := [⟨keepsSmallDataRate.watch⟩, ⟨givesSmallDataRatesUp.watch⟩, ⟨mayGiveSmallDataRate.watch⟩, ⟨noSmallDataRateOtherwise.watch⟩, ⟨mayReportExceptionBeyondLimit.watch⟩, ⟨noExceptionBeyondLimitOtherwise.watch⟩, ⟨mayStoreRateStatus.watch⟩, ⟨noRateStatusWithoutControl.watch⟩, ⟨mayGiveRemainingRates.watch⟩, ⟨noRemainingRatesOtherwise.watch⟩]
  scenario := smServices1aScenario
  together := Or.inr (by decide +kernel)

def smServices1bScenario : List Event :=
  story 1000 "S0br0x0" (know [isUe] ++ on getsInitialRateControl [appliesInitialRates] ++ ends)
  ++   story 2000 "S0br1x0" (know [isUe] ++ on rateValidityEnds [appliesRates] ++ ends)
  ++   story 3000 "S0br2x0" (know [isUe, (sessionOn .gpp).of (session 5), (toKeepInS1).of (session 5)] ++ on changesToS1 [(storesRateStatusForS1).of (session 5)] ++ ends)
  ++   story 4000 "S0br3x0" (know [isUe, (sessionOn .gpp).of (session 5), (transferredFromS1).of (session 5), (rateStatusStored).of (session 5)] ++ on changesToN1 [(usesStoredRateStatus).of (session 5)] ++ ends)
  ++   story 5000 "S0br4x0" (know [isNetwork, servingRateEnabled, cpCiotSession] ++ on getsFirstCpData [startsServingRate] ++ ends)
  ++   story 6000 "S0br5x0" (know [isNetwork] ++ lack [cpCiotSession] ++ on getsFirstCpData [] [startsServingRate] ++ ends)
  ++   story 7000 "S0br6x0" (know [isNetwork, cpCiotSession] ++ on givesSessionParameters [givesServingRate] ++ ends)
  ++   story 8000 "S0br7x0" (know [isUe, servingRateGiven] ++ on hasCpData [keepsServingRate] ++ ends)
  ++   story 9000 "S0br8x0" (know [isUe] ++ on registersElsewhere [deletes servingRateInfo] ++ ends)
  ++   story 10000 "S0br9x0" (know [isUe, supportsRds, buildsEstablishment] ++ on buildsSmRequest [requestsRds] ++ ends)

def smServices1bSubject : Subject where
  title := "5GSM: rate controls and services, part 2"
  members := [⟨appliesInitialSmallDataRates.watch⟩, ⟨appliesSmallDataRatesAfterValidity.watch⟩, ⟨keepsRateStatusForS1.watch⟩, ⟨usesStoredRateStatusInN1.watch⟩, ⟨startsServingRateControl.watch⟩, ⟨noServingRateOtherwise.watch⟩, ⟨mayGiveServingRate.watch⟩, ⟨keepsServingRateLimit.watch⟩, ⟨dropsServingRateElsewhere.watch⟩, ⟨mayRequestRds.watch⟩]
  scenario := smServices1bScenario
  together := Or.inr (by decide +kernel)

def smServices1cScenario : List Event :=
  story 1000 "S0cr0x0" (know [isUe, buildsEstablishment] ++ lack [supportsRds] ++ on buildsSmRequest [] [requestsRds] ++ ends)
  ++   story 2000 "S0cr1x0" (know [isNetwork] ++ on getsRdsRequest [answersRds] ++ ends)
  ++   story 3000 "S0cr2x0" (know [isUe, rdsData] ++ lack [cpNotMoved] ++ on hasSessionData [] [usesRds] ++ ends)
  ++   story 4000 "S0cr3x0" (know [isUe, rdsAccepted] ++ lack [rdsData] ++ on hasSessionData [] [sendsSessionData] ++ ends)
  ++   story 5000 "S0cr4x0" (know [isUe, rdsData] ++ lack [rdsAccepted] ++ on hasSessionData [] [usesRds] ++ ends)
  ++   story 6000 "S0cr5x0" (know [isUe, ipSession] ++ on compresses [compressesWith "IP header compression with ROHC"] ++ ends)
  ++   story 6100 "S0cr5x1" (know [isUe, sessionType "Ethernet"] ++ lack [ipSession] ++ on compresses [compressesWith "Ethernet header compression with EHC of 38.323"] ++ ends)
  ++   story 7000 "S0cr6x0" (know [isUe] ++ lack [ipSession] ++ on compresses [] [compressesWith "IP header compression with ROHC"] ++ ends)
  ++   story 7100 "S0cr6x1" (know [isUe, ipSession] ++ on compresses [] [compressesWith "Ethernet header compression with EHC of 38.323"] ++ ends)
  ++   story 7200 "S0cr6x2" (know [isUe] ++ lack [sessionType "Ethernet"] ++ on compresses [] [compressesWith "Ethernet header compression with EHC of 38.323"] ++ ends)
  ++   story 8000 "S0cr7x0" (know [isUe, bothSupportCompression] ++ on compresses [negotiatesCompression] ++ ends)
  ++   story 9000 "S0cr8x0" (know [isNetwork, edgeAnchorModel, toEasdf] ++ on acceptsSession [givesEasdfDns] ++ ends)
  ++   story 10000 "S0cr9x0" (know [isNetwork, breakoutModel, toLocalDns] ++ on givesSessionParameters [givesLocalDns] ++ ends)

def smServices1cSubject : Subject where
  title := "5GSM: rate controls and services, part 3"
  members := [⟨noRdsRequestWithoutSupport.watch⟩, ⟨answersRdsRequest.watch⟩, ⟨rdsOnlyOnControlPlane.watch⟩, ⟨rdsWhenAccepted.watch⟩, ⟨noRdsWhenRefused.watch⟩, ⟨mayCompressHeaders.watch⟩, ⟨noCompressionOfOtherKind.watch⟩, ⟨negotiatesCompressionPerSession.watch⟩, ⟨givesEasdfAsDns.watch⟩, ⟨mayGiveLocalDns.watch⟩]
  scenario := smServices1cScenario
  together := Or.inr (by decide +kernel)

def smServices1dScenario : List Event :=
  story 1000 "S0dr0x0" (know [isNetwork, ueSupportsRediscovery] ++ on easRediscovery [startsRediscoveryModification] ++ ends)
  ++   story 2000 "S0dr1x0" (know [isUe] ++ on getsRediscovery [givesRediscoveryUp] ++ ends)
  ++   story 3000 "S0dr2x0" (know [isUe, supportsEcs, buildsEstablishment] ++ on buildsSmRequest [indicatesEcs] ++ ends)
  ++   story 3100 "S0dr2x1" (know [isUe, supportsEdc] ++ on buildsSmRequest [indicatesEdc] ++ ends)
  ++   story 4000 "S0dr3x0" (know [isNetwork, indicatedEcs] ++ on givesSessionParameters [givesEcs] ++ ends)
  ++   story 4100 "S0dr3x1" (know [isNetwork, indicatedEdc] ++ on givesSessionParameters [givesEdcUse] ++ ends)
  ++   story 5000 "S0dr4x0" (know [isNetwork] ++ lack [indicatedEcs] ++ on givesSessionParameters [] [givesEcs] ++ ends)
  ++   story 5100 "S0dr4x1" (know [isNetwork] ++ lack [indicatedEdc] ++ on givesSessionParameters [] [givesEdcUse] ++ ends)
  ++   story 6000 "S0dr5x0" (know [isUe, buildsEstablishment, urspWanted] ++ on buildsSmRequest [includesRedundancyIds] ++ ends)
  ++   story 7000 "S0dr6x0" (know [isNetwork] ++ on getsRedundancyIds [operatesAs23501] ++ ends)
  ++   story 8000 "S0dr7x0" (know [isNetwork] ++ on getsEstablishmentRequest [handlesAsRedundant] ++ ends)
  ++   story 9000 "S0dr8x0" (know [isNetwork, groupRateExceeded] ++ on getsEstablishmentRequest [rejectsForGroup] ++ ends)
  ++   story 10000 "S0dr9x0" (know [isNetwork] ++ lack [groupRateExceeded] ++ on getsEstablishmentRequest [] [rejectsForGroup] ++ ends)

def smServices1dSubject : Subject where
  title := "5GSM: rate controls and services, part 4"
  members := [⟨startsRediscovery.watch⟩, ⟨passesRediscoveryUp.watch⟩, ⟨indicatesEdgeSupport.watch⟩, ⟨mayGiveEdgeConfiguration.watch⟩, ⟨noEdgeConfigurationOtherwise.watch⟩, ⟨mayAskRedundancy.watch⟩, ⟨handlesRedundancyAs23501.watch⟩, ⟨mayTreatAsRedundant.watch⟩, ⟨mayRejectForGroupRate.watch⟩, ⟨noGroupRejectOtherwise.watch⟩]
  scenario := smServices1dScenario
  together := Or.inr (by decide +kernel)

def smServices1eScenario : List Event :=
  story 1000 "S0er0x0" (know [isNetwork, supportsPduSets] ++ on givesSessionParameters [givesProtocolDescription] ++ ends)
  ++   story 2000 "S0er1x0" (know [isNetwork] ++ lack [supportsPduSets] ++ on givesSessionParameters [] [givesProtocolDescription] ++ ends)
  ++   story 3000 "S0er2x0" (know [isUe] ++ on getsProtocolDescription [storesProtocolDescription, usesProtocolDescription] ++ ends)
  ++   story 4000 "S0er3x0" (know [isUe] ++ on getsRateControl [appliesRatesToItsSession] ++ ends)

def smServices1eSubject : Subject where
  title := "5GSM: rate controls and services, part 5"
  members := [⟨mayGivePduSetDescription.watch⟩, ⟨noPduSetDescriptionOtherwise.watch⟩, ⟨mayUsePduSetDescription.watch⟩, ⟨ratesHoldForTheirSession.watch⟩]
  scenario := smServices1eScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
