import FiveG.UserPlane.UpfFeatures

/-! The rules of `UpfFeatures.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def upfFeaturesCourse1 : List Event := [
  planeSays 1 "smf" .deploysIpups [] true,
  planeSays 2 "smf" .placesIpups [.interPlmnSession] true,
  planeSays 3 "smf" .setsL2tpUp [.l2tpAsked] true,
  planeSays 4 "smf" .givesL2tpInformation [.l2tpWanted] true,
  planeSays 5 "smf" .givesPapChap [.l2tpWanted, .papChapFromUe] true,
  planeSays 6 "smf" .selectsUpfByL2tp [.l2tpWanted] true,
  planeSays 7 "smf" .takesAddressFromLns [.l2tpAsked, .addressAskedOfUpf] true,
  planeSays 8 "smf" .asksLnsForDns [.l2tpAsked, .dnsAskedOfUpf] true,
  planeSays 9 "smf" .reportsDnsOfLns [.dnsOfLnsReceived] true,
  planeSays 10 "smf" .setsL2tpUp [.l2tpNotAsked] false,
  planeSays 11 "smf" .givesPapChap [.l2tpWanted, .noPapChapFromUe] false,
  planeSays 12 "upf" .supportsOperatorFeatures [] true,
  planeSays 13 "upf" .selectsUpfByCapabilities [.capabilitiesKnown] true,
  planeSays 14 "upf" .tellsOperatorCapabilities [.hasOperatorFeatures] true,
  planeSays 15 "smf" .triggersN6Delay [] true,
  planeSays 16 "smf" .triggersN6DelayByItself [.assistanceProvided] true,
  planeSays 17 "smf" .reselectsByN6Delay [.n6DelayReported] true,
  planeSays 18 "smf" .givesN6DelayByEdi [.givesDelayInformation] true,
  planeSays 19 "smf" .retrievesEdi [.n6DelayWanted] true,
  planeSays 20 "smf" .asksN6DelayOfCandidates [.n6DelayWanted] true,
  planeWrites 21 "smf" .n6DelayRequest [.n6DelayWanted] [] [(.endpointAddress, [343]), (.n6Instance, [345]), (.measurementProtocol, [347]), (.protocolParameters, [349])] true,
  planeWrites 22 "upf" .n6DelayReport [.n6DelayWanted] [(.measuredDelay, [351]), (.askedEndpoint, [343])] [(.n6Delay, [351]), (.endpointAddress, [343])] true
]

def upfFeaturesSubject1 : Subject where
  title := "23.501: features of a UPF"
  members := [⟨ipupsMayBePlaced.watch⟩, ⟨l2tpOptions.watch⟩, ⟨l2tpOptionsNeedTheirCause.watch⟩, ⟨operatorFeaturesMayBeUsed.watch⟩, ⟨operatorFeaturesAreTold.watch⟩, ⟨n6DelayOptions.watch⟩, ⟨n6DelayIsArranged.watch⟩, ⟨n6DelayRequestIsWhole.watch⟩, ⟨n6DelayReportNamesItsEndpoint.watch⟩]
  scenario := upfFeaturesCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
