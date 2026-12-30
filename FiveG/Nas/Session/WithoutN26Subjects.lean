import FiveG.Nas.Session.WithoutN26
import FiveG.Nas.Subjects

/-! The subjects of the coordination of 5GSM with ESM without the N26 interface: what the UE moves between N1 mode and S1 mode in idle mode, the requests that it builds, and what it releases (24.501 6.1.4.2). -/
namespace FiveG.Nas

def smNoN261aScenario : List Event :=
  story 1000 "K0ar0x0" (know [isUe, (sessionOn .gpp).of (session 5), emmIdle, (ladnSession).of (session 5)] ++ lack [networkSupportsN26] ++ on changesToS1 [] [(transfersToEps).of (session 5)] ++ ends)
  ++   story 1100 "K0ar0x1" (know [isUe, (sessionOn .gpp).of (session 5), emmIdle, (multiHomed).of (session 5)] ++ lack [networkSupportsN26] ++ on changesToS1 [] [(transfersToEps).of (session 5)] ++ ends)
  ++   story 1200 "K0ar0x2" (know [isUe, (sessionOn .gpp).of (session 5), emmIdle, (sscMode 2).of (session 5)] ++ lack [networkSupportsN26] ++ on changesToS1 [] [(transfersToEps).of (session 5)] ++ ends)
  ++   story 1300 "K0ar0x3" (know [isUe, (sessionOn .gpp).of (session 5), emmIdle, (sscMode 3).of (session 5)] ++ lack [networkSupportsN26] ++ on changesToS1 [] [(transfersToEps).of (session 5)] ++ ends)
  ++   story 2000 "K0ar1x0" (know [isUe, maOver .gpp] ++ lack [networkSupportsN26] ++ on toEps [includesAtsss] ++ ends)
  ++   story 3000 "K0ar2x0" (know [isUe, (sessionOn .gpp).of (session 5), byAttach] ++ lack [networkSupportsN26, (maOverBoth).of (session 5)] ++ on epsRegistrationDone [(deletesDerivedRules).of (session 5)] ++ ends)
  ++   story 4000 "K0ar3x0" (know [isUe, (sessionOn .gpp).of (session 5), (sessionOn .gpp).of (session 5)] ++ lack [networkSupportsN26, (movedToEps).of (session 5)] ++ on epsRegistrationDone [(releases).of (session 5)] ++ ends)
  ++   story 4100 "K0ar3x1" (know [isUe, (sessionOn .gpp).of (session 5), (movedToEps).of (session 5), (flowLeftBehind).of (session 5)] ++ lack [networkSupportsN26] ++ on epsRegistrationDone [(releasesFlowsLeft).of (session 5)] ++ ends)
  ++   story 4200 "K0ar3x2" (know [isUe, (sessionOn .gpp).of (session 5), (descriptionWithoutRule).of (session 5)] ++ lack [networkSupportsN26] ++ on epsRegistrationDone [(releasesDescriptionsWithoutRule).of (session 5)] ++ ends)
  ++   story 5000 "K0ar4x0" (know [isUe] ++ lack [networkSupportsN26] ++ on getsSliceInEsm [replacesStoredSlice] ++ ends)
  ++   story 6000 "K0ar5x0" (know [isNetwork] ++ lack [networkSupportsN26, pdnIsForEmergency] ++ on mmeActivatesDefaultBearer [givesSliceInPco] ++ ends)
  ++   story 7000 "K0ar6x0" (know [isNetwork] ++ lack [networkSupportsN26] ++ on mmeActivatesDefaultBearer [] [givesMappedSession] ++ ends)

def smNoN261aSubject : Subject where
  title := "5GSM and ESM without N26: from N1 mode to S1 mode"
  members := [⟨noIdleTransferOfSome.watch⟩, ⟨atsssInHandover.watch⟩, ⟨deletesDerivedAfterAttach.watch⟩, ⟨releasesLeftWithoutN26.watch⟩, ⟨storesSliceWithoutN26.watch⟩, ⟨mmeGivesSliceWithoutN26.watch⟩, ⟨mmeGivesNoMappedSession.watch⟩]
  scenario := smNoN261aScenario
  together := Or.inr (by decide +kernel)

def smNoN262aScenario : List Event :=
  story 1000 "K1ar0x0" (know [isUe, gmmIdle, idAllocated, pdnIsForEmergency] ++ lack [networkSupportsN26] ++ on to5gs [setsSm requestItem "existing emergency PDU session"] ++ ends)
  ++   story 1100 "K1ar0x1" (know [isUe, gmmIdle, idAllocated, pdnIsMaResource] ++ lack [networkSupportsN26, pdnIsForEmergency] ++ on to5gs [setsSm requestItem "MA PDU request"] ++ ends)
  ++   story 1200 "K1ar0x2" (know [isUe, gmmIdle, idAllocated] ++ lack [networkSupportsN26, pdnIsForEmergency, pdnIsMaResource] ++ on to5gs [setsSm requestItem "existing PDU session"] ++ ends)
  ++   story 2000 "K1ar1x0" (know [isUe, gmmIdle, idAllocated, pdnType "non-IP", localInfo "Ethernet"] ++ lack [networkSupportsN26] ++ on to5gs [setsSm sessionTypeField "Ethernet"] ++ ends)
  ++   story 2100 "K1ar1x1" (know [isUe, gmmIdle, idAllocated, pdnType "non-IP", localInfo "Unstructured"] ++ lack [networkSupportsN26] ++ on to5gs [setsSm sessionTypeField "Unstructured"] ++ ends)
  ++   story 2200 "K1ar1x2" (know [isUe, gmmIdle, idAllocated, pdnType "non-IP"] ++ lack [networkSupportsN26, localInfo "Ethernet", localInfo "Unstructured"] ++ on to5gs [setsSm sessionTypeField "Unstructured"] ++ ends)
  ++   story 2300 "K1ar1x3" (know [isUe, gmmIdle, idAllocated, pdnType "IPv4"] ++ lack [networkSupportsN26] ++ on to5gs [setsSm sessionTypeField "IPv4"] ++ ends)
  ++   story 2400 "K1ar1x4" (know [isUe, gmmIdle, idAllocated, pdnType "IPv6"] ++ lack [networkSupportsN26] ++ on to5gs [setsSm sessionTypeField "IPv6"] ++ ends)
  ++   story 2500 "K1ar1x5" (know [isUe, gmmIdle, idAllocated, pdnType "IPv4v6"] ++ lack [networkSupportsN26] ++ on to5gs [setsSm sessionTypeField "IPv4v6"] ++ ends)
  ++   story 2600 "K1ar1x6" (know [isUe, gmmIdle, idAllocated, pdnType "Ethernet"] ++ lack [networkSupportsN26] ++ on to5gs [setsSm sessionTypeField "Ethernet"] ++ ends)
  ++   story 3000 "K1ar2x0" (know [isUe, gmmIdle, idAllocated] ++ lack [networkSupportsN26, pdnIsForEmergency] ++ on to5gs [mapsApnToDnn] ++ ends)
  ++   story 3100 "K1ar2x1" (know [isUe, gmmIdle, idAllocated] ++ lack [networkSupportsN26] ++ on to5gs [setsSm sessionIdIe "the PDU session identity given in the PDN CONNECTIVITY REQUEST, or the one of the default EPS bearer context", setsSm sscModeField "SSC mode 1"] ++ ends)
  ++   story 4000 "K1ar3x0" (know [isUe, gmmIdle, idAllocated, sliceFromNetwork] ++ lack [networkSupportsN26, pdnIsForEmergency] ++ on to5gs [setsSm sliceIe "the S-NSSAI given in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST"] ++ ends)
  ++   story 4100 "K1ar3x1" (know [isUe, gmmIdle, idAllocated, sliceAssociated] ++ lack [networkSupportsN26, pdnIsForEmergency, sliceFromNetwork] ++ on to5gs [setsSm sliceIe "the S-NSSAI of the default EPS bearer context"] ++ ends)
  ++   story 5000 "K1ar4x0" (know [isUe, pdnOn3gpp] ++ lack [networkSupportsN26, transferredTo5gs] ++ on changesToN1 [releasesPdnLocally] ++ ends)
  ++   story 6000 "K1ar5x0" (know [isUe, supportsUrspReporting, reportRequired] ++ lack [networkSupportsN26] ++ on to5gs [includesUrspReports] ++ ends)

def smNoN262aSubject : Subject where
  title := "5GSM and ESM without N26: from S1 mode to N1 mode"
  members := [⟨establishmentRequestType.watch⟩, ⟨establishmentSessionType.watch⟩, ⟨establishmentDnnAndId.watch⟩, ⟨establishmentSlice.watch⟩, ⟨releasesPdnLeftWithoutN26.watch⟩, ⟨urspReportsAtTransfer.watch⟩]
  scenario := smNoN262aScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
