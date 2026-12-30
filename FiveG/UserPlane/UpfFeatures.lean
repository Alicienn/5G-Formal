import FiveG.UserPlane.PlaneEvents

/-! The rules of 23.501 5.8.2.14, 5.8.2.16, 5.8.2.21 and 5.8.2.23: where IPUPS is placed, L2TP on N6, the features that an operator defines, and the N6 delay measurement. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def ipupsMayBePlaced.table : List (Line PlaneDeed PlaneCase) := [(.deploysIpups, [], []), (.placesIpups, [.interPlmnSession], [])]
/-- An operator may deploy UPFs with IPUPS at the border of its network, and the SMF may activate IPUPS beside other functions of a UPF or insert a separate UPF for it. -/
abbrev ipupsMayBePlaced : Rule (Conduct PlaneDeed PlaneCase [.deploysIpups, .placesIpups]) where
  sources := [⟨"23.501", "5.8.2.14"⟩]
  strength := .may
  actors := ["SMF", "operator"]
  applies x := x.called ipupsMayBePlaced.table = true
  demands x := x.done = true
  respected := ⟨.deploysIpups, [], true⟩
  broken := ⟨.deploysIpups, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipupsMayBePlaced.watch : Watch ipupsMayBePlaced where read := planeConducts [.deploysIpups, .placesIpups]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def l2tpOptions.table : List (Line PlaneDeed PlaneCase) := [(.setsL2tpUp, [.l2tpAsked], [.l2tpNotAsked]), (.givesL2tpInformation, [.l2tpWanted], []), (.givesPapChap, [.l2tpWanted, .papChapFromUe], [.noPapChapFromUe]), (.selectsUpfByL2tp, [.l2tpWanted], []), (.takesAddressFromLns, [.l2tpAsked, .addressAskedOfUpf], []), (.asksLnsForDns, [.l2tpAsked, .dnsAskedOfUpf], []), (.reportsDnsOfLns, [.dnsOfLnsReceived], [])]
/-- Asked by the SMF, the UPF may tunnel the traffic of the PDU session in L2TP. The SMF may give L2TP information, and the PAP or CHAP information that came from the UE, and may select a UPF by its support. The UPF may take the UE IP address from the LNS when the SMF asked it for one, and, when the SMF asked for DNS addresses, ask the LNS for them and report them to the SMF. -/
abbrev l2tpOptions : Rule (Conduct PlaneDeed PlaneCase [.setsL2tpUp, .givesL2tpInformation, .givesPapChap, .selectsUpfByL2tp, .takesAddressFromLns, .asksLnsForDns, .reportsDnsOfLns]) where
  sources := [⟨"23.501", "5.8.2.16"⟩]
  strength := .may
  actors := ["SMF", "UPF"]
  applies x := x.called l2tpOptions.table = true
  demands x := x.done = true
  respected := ⟨.setsL2tpUp, [.l2tpAsked], true⟩
  broken := ⟨.setsL2tpUp, [.l2tpAsked], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpOptions.watch : Watch l2tpOptions where read := planeConducts [.setsL2tpUp, .givesL2tpInformation, .givesPapChap, .selectsUpfByL2tp, .takesAddressFromLns, .asksLnsForDns, .reportsDnsOfLns]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def l2tpOptionsNeedTheirCause.table : List (Line PlaneDeed PlaneCase) := [(.setsL2tpUp, [.l2tpNotAsked], [.l2tpAsked]), (.givesPapChap, [.l2tpWanted, .noPapChapFromUe], [.papChapFromUe])]
/-- The UPF sets up no L2TP tunnel for which the SMF did not ask, and the SMF gives no PAP or CHAP information that the UE did not give. -/
abbrev l2tpOptionsNeedTheirCause : Rule (Conduct PlaneDeed PlaneCase [.setsL2tpUp, .givesPapChap]) where
  sources := [⟨"23.501", "5.8.2.16"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.called l2tpOptionsNeedTheirCause.table = true
  demands x := x.done = false
  respected := ⟨.setsL2tpUp, [.l2tpNotAsked], false⟩
  broken := ⟨.setsL2tpUp, [.l2tpNotAsked], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l2tpOptionsNeedTheirCause.watch : Watch l2tpOptionsNeedTheirCause where read := planeConducts [.setsL2tpUp, .givesPapChap]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def operatorFeaturesMayBeUsed.table : List (Line PlaneDeed PlaneCase) := [(.supportsOperatorFeatures, [], []), (.selectsUpfByCapabilities, [.capabilitiesKnown], [])]
/-- A UPF may support features that the operator defines, or part of a standard one, and the SMF may consider them when it selects a UPF. -/
abbrev operatorFeaturesMayBeUsed : Rule (Conduct PlaneDeed PlaneCase [.supportsOperatorFeatures, .selectsUpfByCapabilities]) where
  sources := [⟨"23.501", "5.8.2.21"⟩]
  strength := .may
  actors := ["UPF", "SMF"]
  applies x := x.called operatorFeaturesMayBeUsed.table = true
  demands x := x.done = true
  respected := ⟨.supportsOperatorFeatures, [], true⟩
  broken := ⟨.supportsOperatorFeatures, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operatorFeaturesMayBeUsed.watch : Watch operatorFeaturesMayBeUsed where read := planeConducts [.supportsOperatorFeatures, .selectsUpfByCapabilities]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def operatorFeaturesAreTold.table : List (Line PlaneDeed PlaneCase) := [(.tellsOperatorCapabilities, [.hasOperatorFeatures], [])]
/-- A UPF with such features tells them to the SMF in the N4 association setup or update, or to the NRF when it registers or updates its profile. -/
abbrev operatorFeaturesAreTold : Rule (Conduct PlaneDeed PlaneCase [.tellsOperatorCapabilities]) where
  sources := [⟨"23.501", "5.8.2.21"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called operatorFeaturesAreTold.table = true
  demands x := x.done = true
  respected := ⟨.tellsOperatorCapabilities, [.hasOperatorFeatures], true⟩
  broken := ⟨.tellsOperatorCapabilities, [.hasOperatorFeatures], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operatorFeaturesAreTold.watch : Watch operatorFeaturesAreTold where read := planeConducts [.tellsOperatorCapabilities]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def n6DelayOptions.table : List (Line PlaneDeed PlaneCase) := [(.triggersN6Delay, [], []), (.triggersN6DelayByItself, [.assistanceProvided], []), (.reselectsByN6Delay, [.n6DelayReported], [])]
/-- The AF may ask that the N6 delay be considered. The SMF may trigger the measurement by its configuration when it has the assistance information, and may select the PSA UPF or have the EAS discovered again by the results. -/
abbrev n6DelayOptions : Rule (Conduct PlaneDeed PlaneCase [.triggersN6Delay, .triggersN6DelayByItself, .reselectsByN6Delay]) where
  sources := [⟨"23.501", "5.8.2.23"⟩]
  strength := .may
  actors := ["SMF", "AF"]
  applies x := x.called n6DelayOptions.table = true
  demands x := x.done = true
  respected := ⟨.triggersN6Delay, [], true⟩
  broken := ⟨.triggersN6Delay, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n6DelayOptions.watch : Watch n6DelayOptions where read := planeConducts [.triggersN6Delay, .triggersN6DelayByItself, .reselectsByN6Delay]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def n6DelayIsArranged.table : List (Line PlaneDeed PlaneCase) := [(.givesN6DelayByEdi, [.givesDelayInformation], []), (.retrievesEdi, [.n6DelayWanted], []), (.asksN6DelayOfCandidates, [.n6DelayWanted], [])]
/-- The AF gives the information for the N6 delay measurement through the EAS Deployment Information Management. The SMF retrieves this information, and asks the candidate UPFs to measure and to report to it. -/
abbrev n6DelayIsArranged : Rule (Conduct PlaneDeed PlaneCase [.givesN6DelayByEdi, .retrievesEdi, .asksN6DelayOfCandidates]) where
  sources := [⟨"23.501", "5.8.2.23"⟩]
  strength := .must
  actors := ["SMF", "AF"]
  applies x := x.called n6DelayIsArranged.table = true
  demands x := x.done = true
  respected := ⟨.givesN6DelayByEdi, [.givesDelayInformation], true⟩
  broken := ⟨.givesN6DelayByEdi, [.givesDelayInformation], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n6DelayIsArranged.watch : Watch n6DelayIsArranged where read := planeConducts [.givesN6DelayByEdi, .retrievesEdi, .asksN6DelayOfCandidates]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def n6DelayRequestIsWhole.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.n6DelayRequest, [.n6DelayWanted], [], [.has .endpointAddress, .has .n6Instance, .has .measurementProtocol, .has .protocolParameters])]
/-- The request has the address of the endpoint, the Network Instance for N6, the measurement protocol and its parameters. -/
abbrev n6DelayRequestIsWhole : Rule (Writing PlaneMessage PlaneItem PlaneCase [.n6DelayRequest]) where
  sources := [⟨"23.501", "5.8.2.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.called n6DelayRequestIsWhole.table = true ∧ x.sent = true
  demands x := x.fits n6DelayRequestIsWhole.table = true
  respected := ⟨.n6DelayRequest, [.n6DelayWanted], [], [(.endpointAddress, [343]), (.n6Instance, [345]), (.measurementProtocol, [347]), (.protocolParameters, [349])], true⟩
  broken := ⟨.n6DelayRequest, [.n6DelayWanted], [], [(.n6Instance, [345]), (.measurementProtocol, [347]), (.protocolParameters, [349])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n6DelayRequestIsWhole.watch : Watch n6DelayRequestIsWhole where read := planeWritings [.n6DelayRequest]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def n6DelayReportNamesItsEndpoint.table : List (Entry PlaneMessage PlaneItem PlaneCase) := [(.n6DelayReport, [.n6DelayWanted], [], [.copies .n6Delay .measuredDelay, .copies .endpointAddress .askedEndpoint])]
/-- The report has the delay measured and the address of its endpoint. -/
abbrev n6DelayReportNamesItsEndpoint : Rule (Writing PlaneMessage PlaneItem PlaneCase [.n6DelayReport]) where
  sources := [⟨"23.501", "5.8.2.23"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.called n6DelayReportNamesItsEndpoint.table = true ∧ x.sent = true
  demands x := x.fits n6DelayReportNamesItsEndpoint.table = true
  respected := ⟨.n6DelayReport, [.n6DelayWanted], [(.measuredDelay, [351]), (.askedEndpoint, [343])], [(.n6Delay, [351]), (.endpointAddress, [343])], true⟩
  broken := ⟨.n6DelayReport, [.n6DelayWanted], [(.measuredDelay, [351]), (.askedEndpoint, [343])], [(.n6Delay, [352]), (.endpointAddress, [343])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n6DelayReportNamesItsEndpoint.watch : Watch n6DelayReportNamesItsEndpoint where read := planeWritings [.n6DelayReport]

end FiveG.UserPlane
