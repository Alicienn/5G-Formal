import FiveG.Pfcp.SessionScenarios
import FiveG.Pfcp.FeatureReading

/-! What the notes under the tables of the session related messages, and some cells of these tables, ask of the CP and UP functions beyond the elements (29.244 7.5): one rule for each strength, over a table of what is done and when. -/
namespace FiveG.Pfcp

/-- What the rule below is about, and when. -/
def tableNotesAreFollowed.table : List (RuleDeed × List Circumstance) := [(.acceptsTheRestoredAllocation, [.restorationResourcesFree]), (.refusesTheRestoration, [.restorationResourcesTaken]), (.acceptsTheRestoredAllocation, [.mbsAddressesFree]), (.refusesTheRestoration, [.mbsAddressesTaken]), (.marksEveryFlowByPpi, [.ppiWithoutQfi]), (.activatesAtOnce, [.noActivationTimes]), (.keepsTheActivationStatus, [.updateWithoutActivationTimes]), (.matchesAddressOrRoute, [.addressAndFramedRoutes]), (.announcesFramedRoutes, [.framedRoutesGiven]), (.tunnelsAfterThePolicy, [.headerAndPolicy]), (.overwritesThePreconfigured, [.headerControlReference]), (.detectsBeforeTheAction, [.headerActionAsked]), (.appliesTheDefaultAtTheQuota, [.quotaFarRemoved]), (.holdsADefaultWindow, [.guaranteedFlow]), (.sendsFiveGInformationOnlyThere, [.maAcrossEpcAnd5gc]), (.leavesOutTheStandby, [.noStandbyAccess]), (.givesOtherUrrs, [.urrsForEachAccess]), (.reportsTheMonitoringFailure, [.noTimestampInPeriod]), (.handlesTheOldCpFseid, [.cpFseidChanged]), (.keepsTheAtsssResources, [.atsssAllocatedBefore]), (.usesTheSessionAlternative, [.smfFailedWithSessionAlternative]), (.usesTheAssociationAlternative, [.smfFailedWithoutSessionAlternative]), (.relatesTheInstanceToTheAddress, [.instanceProvisioned]), (.givesTypesOfTheFormat, [.payloadFormatGiven]), (.replacesWhatItHad, [.atsssControlGiven]), (.replacesWhatItHad, [.groupIdGiven]), (.replacesWhatItHad, [.dscpToPpiGiven]), (.replacesWhatItHad, [.fqCsidGiven]), (.ignoresTheTraceAddress, [.traceUriGiven])]
/-- The UP function accepts what the CP function allocated in a restoration if it is available and rejects the request otherwise; it inserts the PPI for all QoS flows without QFI; it activates a PDR at once without times, and keeps its status in an update without them; it matches the UE IP address or a framed route; it announces the framed routes; it enforces the forwarding policy before the outer header; a header control reference brings attributes that override its configuration, and an insertion, replacement or removal implies the detection; a removed FAR for the quota action leaves the default behaviour; it has a default averaging window; it sends 5G information only towards 5GC; it reports a failed delay measurement; it keeps the ATSSS resources; it restores towards the alternative of the session, else of the association; it replaces the ATSSS control, Group Id, DSCP to PPI control and FQ-CSID received; it ignores the trace address with a collection URI. The SMF sets No Standby or leaves out the access, gives other URRs for an access, and the CP function handles the old CP F-SEID, relates the Network Instance to the address and gives payload types of the format. -/
abbrev tableNotesAreFollowed : Rule (Handling [.acceptsTheRestoredAllocation, .refusesTheRestoration, .marksEveryFlowByPpi, .activatesAtOnce, .keepsTheActivationStatus, .matchesAddressOrRoute, .announcesFramedRoutes, .tunnelsAfterThePolicy, .overwritesThePreconfigured, .detectsBeforeTheAction, .appliesTheDefaultAtTheQuota, .holdsADefaultWindow, .sendsFiveGInformationOnlyThere, .leavesOutTheStandby, .givesOtherUrrs, .reportsTheMonitoringFailure, .handlesTheOldCpFseid, .keepsTheAtsssResources, .usesTheSessionAlternative, .usesTheAssociationAlternative, .relatesTheInstanceToTheAddress, .givesTypesOfTheFormat, .replacesWhatItHad, .ignoresTheTraceAddress]) where
  sources := [⟨"29.244", "7.5.2.1"⟩, ⟨"29.244", "7.5.2.2"⟩, ⟨"29.244", "7.5.2.3"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.2.5"⟩, ⟨"29.244", "7.5.2.7"⟩, ⟨"29.244", "7.5.2.8"⟩, ⟨"29.244", "7.5.2.9"⟩, ⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.4.2"⟩, ⟨"29.244", "7.5.4.3"⟩, ⟨"29.244", "7.5.4.4"⟩, ⟨"29.244", "7.5.4.5"⟩, ⟨"29.244", "7.5.4.13"⟩, ⟨"29.244", "7.5.9.1"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF", "UPF", "MB-UPF", "V-SMF"]
  applies x := x.due tableNotesAreFollowed.table = true
  demands x := x.done = true
  respected := ⟨.acceptsTheRestoredAllocation, [.restorationResourcesFree], true⟩
  broken := ⟨.acceptsTheRestoredAllocation, [.restorationResourcesFree], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tableNotesAreFollowed.watch : Watch tableNotesAreFollowed where read := observe (handlings [.acceptsTheRestoredAllocation, .refusesTheRestoration, .marksEveryFlowByPpi, .activatesAtOnce, .keepsTheActivationStatus, .matchesAddressOrRoute, .announcesFramedRoutes, .tunnelsAfterThePolicy, .overwritesThePreconfigured, .detectsBeforeTheAction, .appliesTheDefaultAtTheQuota, .holdsADefaultWindow, .sendsFiveGInformationOnlyThere, .leavesOutTheStandby, .givesOtherUrrs, .reportsTheMonitoringFailure, .handlesTheOldCpFseid, .keepsTheAtsssResources, .usesTheSessionAlternative, .usesTheAssociationAlternative, .relatesTheInstanceToTheAddress, .givesTypesOfTheFormat, .replacesWhatItHad, .ignoresTheTraceAddress])

/-- What the rule below is about, and when. -/
def tableAdviceIsFollowed.table : List (RuleDeed × List Circumstance) := [(.parsesAllRtp, [.noPayloadTypes]), (.putsTheMarkingExtensionFirst, [.severalHeaderExtensions])]
/-- Without payload types the UPF parses all the RTP packets; with several RTP header extensions, the SMF gives first the one for PDU set identification or end of data burst marking. -/
abbrev tableAdviceIsFollowed : Rule (Handling [.parsesAllRtp, .putsTheMarkingExtensionFirst]) where
  sources := [⟨"29.244", "7.5.2.2"⟩]
  strength := .should
  actors := ["CP function", "UP function", "SMF", "UPF", "MB-UPF", "V-SMF"]
  applies x := x.due tableAdviceIsFollowed.table = true
  demands x := x.done = true
  respected := ⟨.parsesAllRtp, [.noPayloadTypes], true⟩
  broken := ⟨.parsesAllRtp, [.noPayloadTypes], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tableAdviceIsFollowed.watch : Watch tableAdviceIsFollowed where read := observe (handlings [.parsesAllRtp, .putsTheMarkingExtensionFirst])

/-- What the rule below is about, and when. -/
def tableOptionsMayBeTaken.table : List (RuleDeed × List Circumstance) := [(.parsesOnlyTheTypes, [.payloadTypesGiven]), (.setsNonIpForEthernet, [.ethernetPdnForLegacy]), (.setsOneReport, [.pauseOfChargingUrr]), (.asksToDropTheBuffer, [.ddnThrottled])]
/-- With payload types the UPF may parse only those RTP packets; an SGW-C may set Non-IP for an Ethernet PDN; a URR for the Pause of Charging may have one report; the CP function may have the buffer dropped when it throttles a notification. -/
abbrev tableOptionsMayBeTaken : Rule (Handling [.parsesOnlyTheTypes, .setsNonIpForEthernet, .setsOneReport, .asksToDropTheBuffer]) where
  sources := [⟨"29.244", "7.5.2.1"⟩, ⟨"29.244", "7.5.2.2"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.9.1"⟩]
  strength := .may
  actors := ["CP function", "UP function", "SMF", "UPF", "MB-UPF", "V-SMF"]
  applies x := x.due tableOptionsMayBeTaken.table = true
  demands x := x.done = true
  respected := ⟨.parsesOnlyTheTypes, [.payloadTypesGiven], true⟩
  broken := ⟨.parsesOnlyTheTypes, [.payloadTypesGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tableOptionsMayBeTaken.watch : Watch tableOptionsMayBeTaken where read := observe (handlings [.parsesOnlyTheTypes, .setsNonIpForEthernet, .setsOneReport, .asksToDropTheBuffer])

/-- The functions do what the notes ask, and take some of the options. -/
def tableNoteScenario : List Event := course (together ++ [
  does "upf" (.handles .acceptsTheRestoredAllocation [.restorationResourcesFree] true),
  does "upf" (.handles .refusesTheRestoration [.restorationResourcesTaken] true),
  does "upf" (.handles .acceptsTheRestoredAllocation [.mbsAddressesFree] true),
  does "upf" (.handles .refusesTheRestoration [.mbsAddressesTaken] true),
  does "upf" (.handles .marksEveryFlowByPpi [.ppiWithoutQfi] true),
  does "upf" (.handles .activatesAtOnce [.noActivationTimes] true),
  does "upf" (.handles .keepsTheActivationStatus [.updateWithoutActivationTimes] true),
  does "upf" (.handles .matchesAddressOrRoute [.addressAndFramedRoutes] true),
  does "upf" (.handles .announcesFramedRoutes [.framedRoutesGiven] true),
  does "upf" (.handles .tunnelsAfterThePolicy [.headerAndPolicy] true),
  does "upf" (.handles .overwritesThePreconfigured [.headerControlReference] true),
  does "upf" (.handles .detectsBeforeTheAction [.headerActionAsked] true),
  does "upf" (.handles .appliesTheDefaultAtTheQuota [.quotaFarRemoved] true),
  does "upf" (.handles .holdsADefaultWindow [.guaranteedFlow] true),
  does "upf" (.handles .sendsFiveGInformationOnlyThere [.maAcrossEpcAnd5gc] true),
  does "upf" (.handles .leavesOutTheStandby [.noStandbyAccess] true),
  does "upf" (.handles .givesOtherUrrs [.urrsForEachAccess] true),
  does "upf" (.handles .reportsTheMonitoringFailure [.noTimestampInPeriod] true),
  does "upf" (.handles .handlesTheOldCpFseid [.cpFseidChanged] true),
  does "upf" (.handles .keepsTheAtsssResources [.atsssAllocatedBefore] true),
  does "upf" (.handles .usesTheSessionAlternative [.smfFailedWithSessionAlternative] true),
  does "upf" (.handles .usesTheAssociationAlternative [.smfFailedWithoutSessionAlternative] true),
  does "upf" (.handles .relatesTheInstanceToTheAddress [.instanceProvisioned] true),
  does "upf" (.handles .givesTypesOfTheFormat [.payloadFormatGiven] true),
  does "upf" (.handles .replacesWhatItHad [.atsssControlGiven] true),
  does "upf" (.handles .replacesWhatItHad [.groupIdGiven] true),
  does "upf" (.handles .replacesWhatItHad [.dscpToPpiGiven] true),
  does "upf" (.handles .replacesWhatItHad [.fqCsidGiven] true),
  does "upf" (.handles .ignoresTheTraceAddress [.traceUriGiven] true),
  does "upf" (.handles .parsesAllRtp [.noPayloadTypes] true),
  does "upf" (.handles .putsTheMarkingExtensionFirst [.severalHeaderExtensions] true),
  does "upf" (.handles .parsesOnlyTheTypes [.payloadTypesGiven] true),
  does "upf" (.handles .setsNonIpForEthernet [.ethernetPdnForLegacy] true),
  does "upf" (.handles .setsOneReport [.pauseOfChargingUrr] true),
  does "upf" (.handles .asksToDropTheBuffer [.ddnThrottled] true)])

def tableNotesSubject : Subject where
  title := "PFCP sessions: what the notes of the tables ask"
  members := [⟨tableNotesAreFollowed.watch⟩, ⟨tableAdviceIsFollowed.watch⟩, ⟨tableOptionsMayBeTaken.watch⟩]
  scenario := tableNoteScenario
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
