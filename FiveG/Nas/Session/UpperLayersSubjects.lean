import FiveG.Nas.Session.UpperLayers
import FiveG.Nas.Story

/-! The subjects of the interaction of the 5GSM entities with the upper layers, 3GPP PS data off and multi-homed IPv6 PDU sessions (24.501 6.2.9 to 6.2.11). -/
namespace FiveG.Nas

def smUpper1aScenario : List Event :=
  story 1000 "P0ar0x0" (know [isUe] ++ on sessionEstablished [indicatesAttributes] ++ ends)
  ++   story 2000 "P0ar1x0" (know [isUe] ++ on sessionReleased [informsReleasedId] ++ ends)
  ++   story 3000 "P0ar2x0" (know [isUe] ++ on appliesUrsp [asksEstablishment, asksSmRelease, asksBoth] ++ ends)
  ++   story 4000 "P0ar3x0" (know [isUe, relayUe] ++ on appliesProsep [asksEstablishment, asksSmRelease, asksBoth] ++ ends)
  ++   story 5000 "P0ar4x0" (know [isUe, supportsDataOff, inHomePlmn] ++ lack [snpnMode] ++ on choosesExemptList [uses homeList] ++ ends)
  ++   story 5100 "P0ar4x1" (know [isUe, supportsDataOff, hasVisitedList] ++ lack [snpnMode, inHomePlmn] ++ on choosesExemptList [uses visitedList] ++ ends)
  ++   story 5200 "P0ar4x2" (know [isUe, supportsDataOff] ++ lack [snpnMode, inHomePlmn, hasVisitedList] ++ on choosesExemptList [uses homeList] ++ ends)
  ++   story 5300 "P0ar4x3" (know [isUe, supportsDataOff, snpnMode, inSubscribedSnpn] ++ on choosesExemptList [uses subscribedList] ++ ends)
  ++   story 5400 "P0ar4x4" (know [isUe, supportsDataOff, snpnMode, hasEntryList] ++ lack [inSubscribedSnpn, usesPlmnSubscription] ++ on choosesExemptList [uses entryList] ++ ends)
  ++   story 5500 "P0ar4x5" (know [isUe, supportsDataOff, snpnMode] ++ lack [inSubscribedSnpn, usesPlmnSubscription, hasEntryList] ++ on choosesExemptList [uses subscribedList] ++ ends)
  ++   story 5600 "P0ar4x6" (know [isUe, supportsDataOff, snpnMode, usesPlmnSubscription] ++ lack [inSubscribedSnpn] ++ on choosesExemptList [uses plmnSubscriptionList] ++ ends)
  ++   story 6000 "P0ar5x0" (know [isUe, supportsDataOff, buildsEstablishment] ++ lack [forTransferTo3gpp, forMaOtherAccess] ++ on buildsSmRequest [givesDataOffStatus] ++ ends)
  ++   story 6100 "P0ar5x1" (know [isUe, supportsDataOff] ++ lack [buildsEstablishment] ++ on buildsSmRequest [givesDataOffStatus] ++ ends)
  ++   story 6200 "P0ar5x2" (know [isUe, supportsDataOff, buildsEstablishment, forTransferTo3gpp, dataOffChanged] ++ on buildsSmRequest [givesDataOffStatus] ++ ends)
  ++   story 6300 "P0ar5x3" (know [isUe, supportsDataOff, buildsEstablishment, forMaOtherAccess, dataOffChanged] ++ on buildsSmRequest [givesDataOffStatus] ++ ends)
  ++   story 7000 "P0ar6x0" (know [isUe, supportsDataOff, buildsEstablishment, forTransferTo3gpp] ++ lack [dataOffChanged] ++ on buildsSmRequest [leavesOutDataOffStatus] ++ ends)
  ++   story 7100 "P0ar6x1" (know [isUe, supportsDataOff, buildsEstablishment, forMaOtherAccess] ++ lack [dataOffChanged] ++ on buildsSmRequest [leavesOutDataOffStatus] ++ ends)
  ++   story 8000 "P0ar7x0" (know [isNetwork] ++ on getsDataOffStatus [handlesDataOff] ++ ends)
  ++   story 9000 "P0ar8x0" (know [isUe, (sessionOn .gpp).of (session 5)] ++ on dataOffChanges [(initiates ueModificationProc).of (session 5)] ++ ends)
  ++   story 10000 "P0ar9x0" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs homeList] ++ lack [listedIn homeList, listedIn usimList, imsTraffic, xcapTraffic] ++ on getsUplinkPacket [] [sendsUplink] ++ ends)
  ++   story 10100 "P0ar9x1" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs visitedList] ++ lack [listedIn visitedList, listedIn usimList, imsTraffic, xcapTraffic] ++ on getsUplinkPacket [] [sendsUplink] ++ ends)
  ++   story 10200 "P0ar9x2" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs subscribedList] ++ lack [listedIn subscribedList, listedIn usimList, imsTraffic, xcapTraffic] ++ on getsUplinkPacket [] [sendsUplink] ++ ends)
  ++   story 10250 "P0ar9x7" (know [isUe, dataOffActive, viaGpp, packetKind "IP"] ++ lack [exemptListIs homeList, exemptListIs visitedList, exemptListIs subscribedList, exemptListIs entryList, exemptListIs plmnSubscriptionList, listedIn usimList, imsTraffic, xcapTraffic] ++ on getsUplinkPacket [] [sendsUplink] ++ ends)
  ++   story 10300 "P0ar9x3" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs entryList] ++ lack [listedIn entryList, listedIn usimList, imsTraffic, xcapTraffic] ++ on getsUplinkPacket [] [sendsUplink] ++ ends)
  ++   story 10400 "P0ar9x4" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs plmnSubscriptionList] ++ lack [listedIn plmnSubscriptionList, listedIn usimList, imsTraffic, xcapTraffic] ++ on getsUplinkPacket [] [sendsUplink] ++ ends)
  ++   story 10500 "P0ar9x5" (know [isUe, dataOffActive, viaGpp, packetKind "Ethernet"] ++ lack [packetKind "IP"] ++ on getsUplinkPacket [] [sendsUplink] ++ ends)
  ++   story 10600 "P0ar9x6" (know [isUe, dataOffActive, viaGpp, packetKind "Unstructured"] ++ lack [packetKind "IP"] ++ on getsUplinkPacket [] [sendsUplink] ++ ends)

def smUpper1aSubject : Subject where
  title := "5GSM: upper layers, PS data off, multi-homing, part 1"
  members := [⟨givesNewSessionAttributes.watch⟩, ⟨givesReleasedSessionId.watch⟩, ⟨urspMayAskSessions.watch⟩, ⟨prosepMayAskSessions.watch⟩, ⟨choosesExemptListWhereItIs.watch⟩, ⟨givesDataOffStatusInRequests.watch⟩, ⟨mayLeaveOutUnchangedStatus.watch⟩, ⟨networkHandlesDataOff.watch⟩, ⟨dataOffChangeByModification.watch⟩, ⟨dataOffHoldsUplink.watch⟩]
  scenario := smUpper1aScenario
  together := Or.inr (by decide +kernel)

def smUpper1bScenario : List Event :=
  story 1000 "P0br0x0" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs homeList, listedIn homeList] ++ lack [exemptListIs visitedList, exemptListIs subscribedList, exemptListIs entryList, exemptListIs plmnSubscriptionList] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 1100 "P0br0x1" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs visitedList, listedIn visitedList] ++ lack [exemptListIs homeList, exemptListIs subscribedList, exemptListIs entryList, exemptListIs plmnSubscriptionList] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 1200 "P0br0x2" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs subscribedList, listedIn subscribedList] ++ lack [exemptListIs homeList, exemptListIs visitedList, exemptListIs entryList, exemptListIs plmnSubscriptionList] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 1300 "P0br0x3" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs entryList, listedIn entryList] ++ lack [exemptListIs homeList, exemptListIs visitedList, exemptListIs subscribedList, exemptListIs plmnSubscriptionList] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 1400 "P0br0x4" (know [isUe, dataOffActive, viaGpp, packetKind "IP", exemptListIs plmnSubscriptionList, listedIn plmnSubscriptionList] ++ lack [exemptListIs homeList, exemptListIs visitedList, exemptListIs subscribedList, exemptListIs entryList] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 1500 "P0br0x5" (know [isUe, dataOffActive, viaGpp, packetKind "IP", listedIn usimList] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 1600 "P0br0x6" (know [isUe, dataOffActive, viaGpp, packetKind "IP", imsTraffic] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 1700 "P0br0x7" (know [isUe, dataOffActive, viaGpp, packetKind "IP", xcapTraffic] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 2000 "P0br1x0" (know [isUe] ++ lack [dataOffActive] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 2100 "P0br1x1" (know [isUe, dataOffActive] ++ lack [viaGpp] ++ on getsUplinkPacket [sendsUplink] ++ ends)
  ++   story 3000 "P0br2x0" (know [isUe, supportsMultiHomed, sessionType "IPv6"] ++ on sessionEstablished [actsAsTypeC] ++ ends)
  ++   story 3100 "P0br2x1" (know [isUe, supportsMultiHomed, sessionType "IPv4v6"] ++ on sessionEstablished [actsAsTypeC] ++ ends)
  ++   story 4000 "P0br3x0" (know [isUe, supportsMultiHomed, buildsEstablishment, sessionType "IPv6"] ++ on buildsSmRequest [indicatesMultiHomed] ++ ends)
  ++   story 4100 "P0br3x1" (know [isUe, supportsMultiHomed, buildsEstablishment, sessionType "IPv4v6"] ++ on buildsSmRequest [indicatesMultiHomed] ++ ends)
  ++   story 4200 "P0br3x2" (know [isUe, supportsMultiHomed, afterChangeToN1, establishedInS1, singleRegistration, networkSupportsN26, sessionType "IPv6"] ++ lack [buildsEstablishment, multiHomedGiven] ++ on buildsSmRequest [indicatesMultiHomed] ++ ends)
  ++   story 4300 "P0br3x3" (know [isUe, supportsMultiHomed, afterChangeToN1, establishedInS1, singleRegistration, networkSupportsN26, sessionType "IPv4v6"] ++ lack [buildsEstablishment, multiHomedGiven] ++ on buildsSmRequest [indicatesMultiHomed] ++ ends)

def smUpper1bSubject : Subject where
  title := "5GSM: upper layers, PS data off, multi-homing, part 2"
  members := [⟨dataOffLetsExemptGo.watch⟩, ⟨noDataOffOtherwise.watch⟩, ⟨multiHomedAsTypeC.watch⟩, ⟨indicatesMultiHoming.watch⟩]
  scenario := smUpper1bScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
