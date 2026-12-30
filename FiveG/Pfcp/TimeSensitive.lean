import FiveG.Pfcp.ServiceReading

/-! Time sensitive communication, the TSN talker and listener, and the security between PLMNs (5.26, 5.26A, 5.27). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5GS bridges and routers -/

/-- The request is about a 5GS bridge or router: a Create Bridge/Router Info, TSC Management Information or Clock Drift Control Information. -/
def usesABridge (l : Elements) : Bool := [194, 199, 203].any l.has
/-- The UPF supports a Time Sensitive Network, or time synchronization and time sensitive communication. -/
def Asked.bridged {n : Nat} (x : Asked n) : Bool := x.allows .timeSensitiveNetwork || x.allows .timeSensitiveCommunication
/-- The SMF asks for bridge information only of a UPF that announced TSN or TSCTS, for router information only if it announced DETNET, sends TSC Management Information only if it announced one of the three, and asks for the clock drift in an association update only if it announced TSN or TSCTS. -/
abbrev bridgeFeaturesAreNeeded : Rule (Asked 194) where
  sources := [⟨"29.244", "5.26.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := (x.asked.bit 194 1 = true → x.bridged = true) ∧ (x.asked.bit 194 2 = true → x.allows .deterministicNetwork = true) ∧ (x.asked.has 199 = true → x.bridged = true ∨ x.allows .deterministicNetwork = true) ∧ (x.request = .associationUpdateRequest ∧ x.asked.has 203 = true → x.bridged = true)
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 64], asked := [(194, [1])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 0, 0, 64], asked := [(194, [1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bridgeFeaturesAreNeeded.watch : Watch bridgeFeaturesAreNeeded where read := observe (asked 194 usesABridge)

/-- For time sensitive communication between UEs, the SMF may configure the UPF for local switching, as for Ethernet traffic or 5G VN group communication. -/
abbrev localSwitchingMayServeTsc : Rule (Service [.asksForLocalSwitching]) where
  sources := [⟨"29.244", "5.26.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor [(.asksForLocalSwitching, [[.ueToUeTsc]])] = true
  demands x := x.done = true
  respected := ⟨.asksForLocalSwitching, [.ueToUeTsc], true⟩
  broken := ⟨.asksForLocalSwitching, [.ueToUeTsc], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localSwitchingMayServeTsc.watch : Watch localSwitchingMayServeTsc where read := observe (services [.asksForLocalSwitching])

/-- For a PDU session for time sensitive communication, the PFCP Session Establishment Request has a Network Instance, and a Create Bridge/Router Info with BII for TSN and TSCTS, or with RII for DetNet, which asks the UPF for a port number and the user plane node ID. -/
abbrev timeSensitiveSessionIsSetUp : Rule (AimSeen [.timeSensitiveSession]) where
  sources := [⟨"29.244", "5.26.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message = .sessionEstablishmentRequest ∧ x.request.bit 194 (number x.value) = true ∧ (x.request.has 22 || (pdrsIn x.after).any (fun p => (detection x.after p).has 22) || x.after.any fun f => f.kind == 3 && (forwardingOf f).has 22) = true
  respected := { aim := .timeSensitiveSession, value := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 64, 0, 0, 0, 64], request := [(194, [1]), (159, [3, 97, 98, 99]), (257, [1])], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .timeSensitiveSession, value := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 64, 0, 0, 0, 64], request := [(194, [2])], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeSensitiveSessionIsSetUp.watch : Watch timeSensitiveSessionIsSetUp where read := observe (aimsSeen [.timeSensitiveSession])

/-- This request may also have the APN/DNN and the S-NSSAI, so that the UPF finds the right user plane node ID. -/
abbrev nameOfTheNetworkMayBeGiven : Rule (AimSeen [.timeSensitiveSession]) where
  sources := [⟨"29.244", "5.26.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.request.has 159 = true ∧ x.request.has 257 = true
  respected := { aim := .timeSensitiveSession, value := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 64, 0, 0, 0, 64], request := [(194, [1]), (159, [3, 97, 98, 99]), (257, [1])], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .timeSensitiveSession, value := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 64, 0, 0, 0, 64], request := [(194, [1])], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nameOfTheNetworkMayBeGiven.watch : Watch nameOfTheNetworkMayBeGiven where read := observe (aimsSeen [.timeSensitiveSession])

/-- A UPF that is asked for it returns the port number and the user plane node ID in a Created Bridge/Router Info; when it is a bridge for TSN, and not for TSCTS, this ID has the Bridge ID. -/
abbrev bridgeInformationIsReturned : Rule (Answered 194) where
  sources := [⟨"29.244", "5.26.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.asked.bit 194 1 = true ∨ x.asked.bit 194 2 = true
  demands x := (x.given.inside 195).has 196 = true ∧ (x.given.inside 195).has 198 = true ∧ (x.asked.bit 194 1 = true ∧ x.allows .timeSensitiveCommunication = false → (x.given.inside 195).bit 198 1 = true)
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 64], asked := [(194, [1])], given := [(195, ie 196 [0, 0, 0, 1] ++ ie 198 [1, 0, 0, 0, 0, 0, 0, 0, 0])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 64], asked := [(194, [1])], given := [(195, ie 196 [0, 0, 0, 1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bridgeInformationIsReturned.watch : Watch bridgeInformationIsReturned where read := observe (answered 194 (·.has 194))

/-- For DetNet, the user plane node ID that the UPF returns may be the Router ID. -/
abbrev routerIdMayBeGiven : Rule (Service [.givesTheRouterId]) where
  sources := [⟨"29.244", "5.26.2"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.calledFor [(.givesTheRouterId, [[.forADeterministicNetwork]])] = true
  demands x := x.done = true
  respected := ⟨.givesTheRouterId, [.forADeterministicNetwork], true⟩
  broken := ⟨.givesTheRouterId, [.forADeterministicNetwork], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routerIdMayBeGiven.watch : Watch routerIdMayBeGiven where read := observe (services [.givesTheRouterId])

/-- The identities of the 5GS user plane node and of the ports of the UPF or the NW-TT may be configured in the UPF beforehand. -/
abbrev identitiesMayBeConfigured : Rule (Service [.usesConfiguredIdentities]) where
  sources := [⟨"29.244", "5.26.2"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.calledFor [(.usesConfiguredIdentities, [[.identitiesConfigured]])] = true
  demands x := x.done = true
  respected := ⟨.usesConfiguredIdentities, [.identitiesConfigured], true⟩
  broken := ⟨.usesConfiguredIdentities, [.identitiesConfigured], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identitiesMayBeConfigured.watch : Watch identitiesMayBeConfigured where read := observe (services [.usesConfiguredIdentities])

/-- The TSC Management Information of a PFCP Session Modification Request, of its response, and of a PFCP Session Report Request. -/
def managementIn (l : Elements) : List Elements := (l.contents 199 ++ l.contents 200 ++ l.contents 201).map elementsOf
/-- Port management information goes between the SMF and the UPF in Port Management Information Containers, a separate one for each port; that of the user plane node goes in a User Plane Node Management Information Container. -/
abbrev managementHasItsContainers : Rule (AimSeen [.managementTransferred]) where
  sources := [⟨"29.244", "5.26.3.1"⟩]
  strength := .must
  actors := ["SMF", "CP function", "UPF", "UP function"]
  applies _ := True
  demands x := (∀ i ∈ x.ids, ((managementIn x.request).filter fun t => (t.first 197).map number == some i && t.has 202).length = 1) ∧ (∀ t ∈ managementIn x.request, (t.contents 202).length ≤ 1) ∧ (x.value = [1] → (managementIn x.request).any (·.has 266) = true)
  respected := { aim := .managementTransferred, ids := [1, 2], value := [1], message := .sessionModificationRequest, request := [(199, ie 202 [7] ++ ie 197 [0, 0, 0, 1]), (199, ie 202 [7] ++ ie 197 [0, 0, 0, 2]), (199, ie 266 [7])], before := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .managementTransferred, ids := [1, 2], value := [1], message := .sessionModificationRequest, request := [(199, ie 202 [7] ++ ie 202 [8])], before := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managementHasItsContainers.watch : Watch managementHasItsContainers where read := observe (aimsSeen [.managementTransferred])

/-- Each deed with the circumstances that call for it. -/
def managementMayUseAnySessionCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.sendsManagementInformation, [[.fromTheSmf, .sessionOfTheNwTt], [.fromTheUpf, .sessionOfTheNwTt, .noDirectReports]])]
/-- The SMF and the UPF may send a PMIC, a UMIC and port numbers over any PFCP session associated with the NW-TT; the UPF does so if direct reporting does not apply. -/
abbrev managementMayUseAnySession : Rule (Service [.sendsManagementInformation]) where
  sources := [⟨"29.244", "5.26.3.1"⟩]
  strength := .may
  actors := ["SMF", "CP function", "UPF", "UP function"]
  applies x := x.calledFor managementMayUseAnySessionCases = true
  demands x := x.done = true
  respected := ⟨.sendsManagementInformation, [.fromTheSmf, .sessionOfTheNwTt], true⟩
  broken := ⟨.sendsManagementInformation, [.fromTheSmf, .sessionOfTheNwTt], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managementMayUseAnySession.watch : Watch managementMayUseAnySession where read := observe (services [.sendsManagementInformation])

/-- Management information goes only over a PFCP session associated with the NW-TT, and the UPF no longer sends it to the SMF once it was asked to report directly. -/
abbrev managementStaysWithItsNwTt : Rule (Service [.sendsManagementInformation]) where
  sources := [⟨"29.244", "5.26.3.1"⟩, ⟨"29.244", "5.26.3.2"⟩]
  strength := .must
  actors := ["SMF", "CP function", "UPF", "UP function"]
  applies x := x.done = true
  demands x := x.calledFor managementMayUseAnySessionCases = true
  respected := ⟨.sendsManagementInformation, [.fromTheSmf, .sessionOfTheNwTt], true⟩
  broken := ⟨.sendsManagementInformation, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managementStaysWithItsNwTt.watch : Watch managementStaysWithItsNwTt where read := observe (services [.sendsManagementInformation])

/-- To have the events of TSC management information reported directly to a TSN AF or TSCTSF, the SMF gives a UPF that announced DRTSC, in the TSC Management Information of a PFCP Session Modification Request, a Direct Reporting Information with the Event Notification URI and, if there is one, the Notification Correlation ID. -/
abbrev directReportingHasItsAddress : Rule (AimSeen [.directManagementReports]) where
  sources := [⟨"29.244", "5.26.3.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message = .sessionModificationRequest ∧ x.supports .directTscReporting = true ∧ (managementIn x.request).any (fun t => (t.inside 295).has 296 && (x.value.isEmpty || (t.inside 295).first 297 == some x.value)) = true
  respected := { aim := .directManagementReports, value := [99], message := .sessionModificationRequest, up := [0, 0, 0, 64, 0, 0, 0, 8], request := [(199, group 295 [ie 296 [97, 98], ie 297 [99]])], before := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .directManagementReports, value := [99], message := .sessionModificationRequest, up := [0, 0, 0, 64, 0, 0, 0, 8], request := [(199, group 295 [ie 296 [97, 98]])], before := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directReportingHasItsAddress.watch : Watch directReportingHasItsAddress where read := observe (aimsSeen [.directManagementReports])

/-- Each deed with the circumstances that call for it. -/
def managementEventsGoWhereAskedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.reportsEventsDirectly, [[.managementEvent, .directReportsAsked]]), (.reportsEventsToTheSmf, [[.managementEvent, .noDirectReports]])]
/-- A UPF that received the Direct Reporting Information in a TSC Management Information sends the management information of nodes and ports directly to the TSN AF or TSCTSF, with the UPF Event Exposure service and the notification URI received; otherwise it sends it to the SMF over PFCP. -/
abbrev managementEventsGoWhereAsked : Rule (Service [.reportsEventsDirectly, .reportsEventsToTheSmf]) where
  sources := [⟨"29.244", "5.26.3.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor managementEventsGoWhereAskedCases = true
  demands x := x.done = true
  respected := ⟨.reportsEventsDirectly, [.managementEvent, .directReportsAsked], true⟩
  broken := ⟨.reportsEventsDirectly, [.managementEvent, .directReportsAsked], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managementEventsGoWhereAsked.watch : Watch managementEventsGoWhereAsked where read := observe (services [.reportsEventsDirectly, .reportsEventsToTheSmf])


/-! ## Clock drift -/

/-- The SMF may have a UPF that supports TSN or TSCTS measure and report the clock drift between the 5GS time and external time domains. -/
abbrev clockDriftMayBeAsked : Rule (Service [.asksForTheClockDrift]) where
  sources := [⟨"29.244", "5.26.1"⟩, ⟨"29.244", "5.26.4"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor [(.asksForTheClockDrift, [[.timeFeatures]])] = true
  demands x := x.done = true
  respected := ⟨.asksForTheClockDrift, [.timeFeatures], true⟩
  broken := ⟨.asksForTheClockDrift, [.timeFeatures], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clockDriftMayBeAsked.watch : Watch clockDriftMayBeAsked where read := observe (services [.asksForTheClockDrift])

/-- It asks for at least one of the two reports, with the threshold for each, and names its time domains in one way at most. -/
def driftControlFits (c : Elements) : Bool := (c.bit 204 1 || c.bit 204 2) && (!c.bit 204 1 || c.has 207) && (!c.bit 204 2 || c.has 208) && !(c.has 206 && c.has 321)
/-- A Clock Drift Control Information says what is to be reported, with the Time Offset Threshold when time offset reporting is asked for and the Cumulative rateRatio Threshold when that of the rateRatio is; it does not have both Time Domain Numbers and the Configured Time Domain. -/
abbrev clockDriftControlIsComplete : Rule (Asked 203) where
  sources := [⟨"29.244", "5.26.4"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := ∀ c ∈ (x.asked.contents 203).filter (!·.isEmpty), driftControlFits (elementsOf c) = true
  respected := { request := .associationUpdateRequest, up := some [0, 0, 0, 64], asked := [(203, ie 204 [3] ++ ie 206 [5] ++ ie 207 [0, 0, 0, 0, 0, 0, 0, 100] ++ ie 208 [0, 0, 0, 9])] }
  broken := { request := .associationUpdateRequest, up := some [0, 0, 0, 64], asked := [(203, ie 204 [3] ++ ie 207 [0, 0, 0, 0, 0, 0, 0, 100])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clockDriftControlIsComplete.watch : Watch clockDriftControlIsComplete where read := observe (asked 203 (·.has 203))

/-- A Clock Drift Control Information may name the time domains by one or more Time Domain Numbers, or by the Configured Time Domain; the SMF may also leave both out. -/
abbrev timeDomainsMayBeNamed : Rule (Asked 203) where
  sources := [⟨"29.244", "5.26.4"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := ((x.asked.contents 203).any fun o => (elementsOf o).has 206 || (elementsOf o).has 321) = true
  respected := { request := .associationUpdateRequest, up := some [0, 0, 0, 64], asked := [(203, ie 204 [3] ++ ie 206 [5] ++ ie 207 [0, 0, 0, 0, 0, 0, 0, 100] ++ ie 208 [0, 0, 0, 9])] }
  broken := { request := .associationUpdateRequest, up := some [0, 0, 0, 64], asked := [(203, ie 204 [1] ++ ie 207 [0, 0, 0, 0, 0, 0, 0, 100])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeDomainsMayBeNamed.watch : Watch timeDomainsMayBeNamed where read := observe (asked 203 (·.has 203))

/-- Each deed with the circumstances that call for it. -/
def clockDriftIsReportedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.measuresEveryTimeDomain, [[.noTimeDomainNamed]]), (.measuresTheConfiguredDomain, [[.configuredDomainAsked]]), (.reportsTheClockDrift, [[.driftBeyondItsThreshold]])]
/-- The UPF measures the clock drift for the time domains named; for all those that it is connected to when none is named, and for the one configured in the NW-TT when CTDI is set. When a threshold is exceeded, it sends a PFCP Node Report Request with Clock Drift Reports. -/
abbrev clockDriftIsReported : Rule (Service [.measuresEveryTimeDomain, .measuresTheConfiguredDomain, .reportsTheClockDrift]) where
  sources := [⟨"29.244", "5.26.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor clockDriftIsReportedCases = true
  demands x := x.done = true
  respected := ⟨.measuresEveryTimeDomain, [.noTimeDomainNamed], true⟩
  broken := ⟨.measuresEveryTimeDomain, [.noTimeDomainNamed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clockDriftIsReported.watch : Watch clockDriftIsReported where read := observe (services [.measuresEveryTimeDomain, .measuresTheConfiguredDomain, .reportsTheClockDrift])

/-- A Clock Drift Report has the Time Domain Number and the measurement: the time offset, the cumulative rateRatio, or both. -/
abbrev driftReportHasItsDomain : Rule (AimSeen [.driftReported]) where
  sources := [⟨"29.244", "5.26.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.message = .nodeReportRequest ∧ x.request.bit 101 3 = true ∧ ((x.request.contents 205).map elementsOf).any (fun r => (r.contents 206).contains x.value && (r.has 209 || r.has 210)) = true
  respected := { aim := .driftReported, value := [5], message := .nodeReportRequest, request := [(60, [0, 10, 0, 0, 2]), (101, [4]), (205, ie 206 [5] ++ ie 209 [0, 0, 0, 0, 0, 0, 0, 120])], after := [] }
  broken := { aim := .driftReported, value := [5], message := .nodeReportRequest, request := [(60, [0, 10, 0, 0, 2]), (101, [4]), (205, ie 206 [5])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def driftReportHasItsDomain.watch : Watch driftReportHasItsDomain where read := observe (aimsSeen [.driftReported])

/-- A Clock Drift Report has the Network Instance, the DNN and the S-NSSAI when they are available. -/
abbrev driftReportNamesItsNetwork : Rule (GroupSent) where
  sources := [⟨"29.244", "5.26.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.type = 205
  demands x := ∀ t ∈ [22, 159, 257], t ∈ x.available → t ∈ x.elements
  respected := ⟨205, [206, 22, 209], false, [22], []⟩
  broken := ⟨205, [206, 209], false, [22], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def driftReportNamesItsNetwork.watch : Watch driftReportNamesItsNetwork where read := observe groupsSent


/-! ## The TSN talker and listener of a UPF -/

/-- The SMF/CUC may communicate by TL-Containers with a UPF that announced CN-TL. -/
abbrev talkerMayBeAddressed : Rule (Service [.speaksWithTheTalker]) where
  sources := [⟨"29.244", "5.26A.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor [(.speaksWithTheTalker, [[.talkerAnnounced]])] = true
  demands x := x.done = true
  respected := ⟨.speaksWithTheTalker, [.talkerAnnounced], true⟩
  broken := ⟨.speaksWithTheTalker, [.talkerAnnounced], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def talkerMayBeAddressed.watch : Watch talkerMayBeAddressed where read := observe (services [.speaksWithTheTalker])

/-- The SMF/CUC sends TL-Containers only to a UPF that announced CN-TL: one, with a Get Request, in a PFCP Session Establishment Request, and one or more, each with a Set Request for a stream, in a PFCP Session Modification or Deletion Request. -/
abbrev talkerContainersAreSent : Rule (Asked 336) where
  sources := [⟨"29.244", "5.26A.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.allows .tsnTalker = true ∧ (x.request = .sessionEstablishmentRequest → (x.asked.contents 336).length = 1)
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 0, 0, 0, 2], asked := [(336, [7])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 0, 0, 0, 2], asked := [(336, [7]), (336, [8])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def talkerContainersAreSent.watch : Watch talkerContainersAreSent where read := observe (asked 336 (·.has 336))

/-- The UPF answers them with TL-Containers in the response: one, with a Get Response, in the PFCP Session Establishment Response, and one or more, each with a Set Response for a stream, in that of a modification or deletion. -/
abbrev talkerContainersAreAnswered : Rule (Answered 336) where
  sources := [⟨"29.244", "5.26A.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.given.has 336 = true ∧ (x.request = .sessionEstablishmentRequest → (x.given.contents 336).length = 1)
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 0, 0, 0, 2], asked := [(336, [7])], given := [(336, [8])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 0, 0, 0, 2], asked := [(336, [7])], given := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def talkerContainersAreAnswered.watch : Watch talkerContainersAreAnswered where read := observe (answered 336 (·.has 336))


/-! ## IPUPS between PLMNs -/

/-- The IPUPS functionality is activated for user plane traffic received over N9 between PLMNs, as the policy of the operator says. -/
abbrev ipupsIsActivated : Rule (Service [.appliesIpups]) where
  sources := [⟨"29.244", "5.27"⟩]
  strength := .must
  actors := ["SMF", "CP function", "UPF", "UP function"]
  applies x := x.calledFor [(.appliesIpups, [[.overN9BetweenPlmns, .policyAsksForIpups]])] = true
  demands x := x.done = true
  respected := ⟨.appliesIpups, [.overN9BetweenPlmns, .policyAsksForIpups], true⟩
  broken := ⟨.appliesIpups, [.overN9BetweenPlmns, .policyAsksForIpups], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipupsIsActivated.watch : Watch ipupsIsActivated where read := observe (services [.appliesIpups])

/-- For IPUPS, the SMF provisions uplink and downlink PDRs that identify the traffic by the local F-TEID in the UPF, with FARs that forward it to the remote F-TEID of the GTP-U peer. -/
abbrev ipupsForwardsBetweenTunnels : Rule (AimSeen [.trafficBetweenPlmns]) where
  sources := [⟨"29.244", "5.27"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (detection x.after p).has 21 && (farsOf x.after p).any fun f => acts f 1 2 && (forwardingOf f).has 84) = true
  respected := { aim := .trafficBetweenPlmns, ids := [1, 2], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  broken := { aim := .trafficBetweenPlmns, ids := [1, 2], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (108, [0, 0, 0, 2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipupsForwardsBetweenTunnels.watch : Watch ipupsForwardsBetweenTunnels where read := observe (aimsSeen [.trafficBetweenPlmns])

end FiveG.Pfcp
