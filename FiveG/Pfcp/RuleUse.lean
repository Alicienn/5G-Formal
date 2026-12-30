import FiveG.Pfcp.ForwardingRules
import FiveG.Pfcp.PolicyControl

/-! Policy and charging control, continued: predefined PCC and ADC rules, charging, application reporting, transport level marking, deferred PDRs, packet rate enforcement, and QoS differentiation for IPsec child SAs (29.244 5.4.9 to 5.4.11, 5.4.13 to 5.4.17). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Predefined rules -/

/-- The CP function may have a predefined PCC or ADC rule that the PCRF or PCF activated enforced in the UP function: by PDRs with the service data filters or application IDs of this rule, associated with a FAR, existing or new, with the URRs created for each monitoring key, charging key or combination with other identities, and with the QERs that are necessary. -/
abbrev predefinedPccRuleMayBeEnforced : Rule (GoalSeen [.predefinedPccRule]) where
  sources := [⟨"29.244", "5.4.9"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => describesTraffic (detection x.after p) && !(farsOf x.after p).isEmpty && (List.range (x.value.length / 4)).all fun k => (urrsOf x.after p).any (·.id == number ((x.value.drop (4 * k)).take 4))) = true
  respected := { goal := .predefinedPccRule, ids := [1], value := [0, 0, 0, 1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩, ⟨6, 1, [(62, [2])]⟩] }
  broken := { goal := .predefinedPccRule, ids := [1], value := [0, 0, 0, 1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩, ⟨6, 1, [(62, [2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedPccRuleMayBeEnforced.watch : Watch predefinedPccRuleMayBeEnforced where read := observe (goalsSeen [.predefinedPccRule])

/-- The predefined FARs, URRs and QERs that a PDR names, by the kind of the rule and its ID. -/
def predefinedIn (pdr : Elements) : List (Nat × Nat) := [(3, 108), (6, 81), (7, 109)].flatMap fun (k, t) => ((pdr.contents t).filter isPredefined).map fun o => (k, number o)

/-- The CP function may activate traffic handling policies configured in the UP function with predefined FAR, URR or QER IDs, whose most significant bit is 1, in a Create PDR or an Update PDR. -/
abbrev predefinedMayBeNamedByTheirIds : Rule (RuleAsked 1) where
  sources := [⟨"29.244", "5.4.9"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := predefinedIn x.given.sent ≠ []
  respected := ⟨{ up := some [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], sent := [(2, ie 20 [1] ++ ie 131 [4] ++ ie 24 [97]), (108, [128, 0, 0, 1]), (163, [0, 0, 0, 9])], rule := [(2, ie 20 [1] ++ ie 131 [4] ++ ie 24 [97]), (108, [128, 0, 0, 1]), (163, [0, 0, 0, 9])], session := [⟨127, 4, [(93, [2, 10, 45, 0, 2])]⟩] }⟩
  broken := ⟨{ sent := [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1])], rule := [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedMayBeNamedByTheirIds.watch : Watch predefinedMayBeNamedByTheirIds where read := observe (rulesAsked 1)

/-- The rules of a request with the predefined IDs that its PDRs name. -/
def givenInRequest (request : Elements) : List SessionRule := rulesBy (·.create) request ++ rulesBy (·.update) request
def namedPredefined (request : Elements) : List (Nat × Nat) := ((givenInRequest request).filter (·.kind == 1)).flatMap fun p => predefinedIn p.elements

/-- When the CP function activates traffic handling policies by predefined FAR, URR or QER IDs, the request has no Create or Update of a FAR, URR or QER with the same ID. -/
abbrev predefinedIdsAreNotProvisioned : Rule SessionAsked where
  sources := [⟨"29.244", "5.4.9"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := namedPredefined x.request ≠ []
  demands x := ∀ r ∈ givenInRequest x.request, (r.kind, r.id) ∉ namedPredefined x.request
  respected := { establishes := true, request := [(1, ie 56 [0, 1] ++ ie 108 [128, 0, 0, 1])], after := [⟨1, 1, [(2, ie 20 [1]), (108, [128, 0, 0, 1])]⟩] }
  broken := { establishes := true, request := [(1, ie 56 [0, 1] ++ ie 108 [128, 0, 0, 1]), (3, ie 108 [128, 0, 0, 1] ++ ie 44 [2, 0])], after := [⟨1, 1, [(2, ie 20 [1]), (108, [128, 0, 0, 1])]⟩, ⟨3, 2147483649, [(44, [2, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedIdsAreNotProvisioned.watch : Watch predefinedIdsAreNotProvisioned where read := observe sessionsAsked

/-- The answer to a request in which a Create PDR or Update PDR has both an Activate Predefined Rules IE and a predefined FAR, URR or QER ID. `failedRule`: the response has a Failed Rule ID.
From: 29.244 5.4.9 -/
structure TwiceActivated where
  cause : Nat
  failedRule : Bool := false
deriving DecidableEq
def twiceActivated (s : PfcpStep) : List TwiceActivated := match s.happens with
  | .passes m (some q) => if !isRequest q.message then [] else match m.message.cause with
    | some c => if (givenInRequest q.message.all).any fun p => p.kind == 1 && p.elements.has 106 && !(predefinedIn p.elements).isEmpty then [⟨c, (m.message.element 114).isSome⟩] else []
    | none => []
  | _ => []

/-- When a Create PDR or Update PDR has both an Activate Predefined Rules IE and a predefined FAR, URR or QER ID, the UP function either takes the rules with these IDs instead of those of the predefined rule, and so accepts the message, or rejects it with the cause "Rule creation/modification Failure" and the Failed Rule ID. -/
abbrev twoActivationsAreMergedOrRefused : Rule TwiceActivated where
  sources := [⟨"29.244", "5.4.9"⟩, ⟨"29.244", "7.5.2.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.cause ≤ 63 ∨ x.cause = 73 ∧ x.failedRule = true
  respected := ⟨73, true⟩
  broken := ⟨73, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoActivationsAreMergedOrRefused.watch : Watch twoActivationsAreMergedOrRefused where read := observe twiceActivated

/-- For traffic that matches PDRs associated with activated predefined rules, the UP function enforces these rules: for a URR, it generates usage reports and sends them to the CP function. -/
abbrev predefinedRulesAreEnforced : Rule (Handling [.enforcesThePredefined]) where
  sources := [⟨"29.244", "5.4.9"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.enforcesThePredefined, [], true⟩
  broken := ⟨.enforcesThePredefined, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedRulesAreEnforced.watch : Watch predefinedRulesAreEnforced where read := observe (handlings [.enforcesThePredefined])

/-- The CP function is able to handle the usage reports that come from predefined rules, as for any other URR. -/
abbrev predefinedReportsAreHandled : Rule (Handling [.takesTheReport]) where
  sources := [⟨"29.244", "5.4.9"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.takesTheReport, [], true⟩
  broken := ⟨.takesTheReport, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedReportsAreHandled.watch : Watch predefinedReportsAreHandled where read := observe (handlings [.takesTheReport])

/-- The URR ID in a usage report may be a predefined one, or one that the CP function provisioned dynamically. -/
abbrev reportMayHaveAPredefinedUrr : Rule UsageReported where
  sources := [⟨"29.244", "5.4.9"⟩]
  strength := .may
  actors := ["UP function"]
  applies _ := True
  demands x := (x.report.first 81).any isPredefined = true
  respected := { report := [(81, [128, 0, 0, 1]), (104, [0, 0, 0, 0]), (63, [2, 0, 0])], sequence := some 0 }
  broken := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 0]), (63, [2, 0, 0])], sequence := some 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportMayHaveAPredefinedUrr.watch : Watch reportMayHaveAPredefinedUrr where read := observe usageReported

/-- To deactivate predefined rules that were activated by a Predefined Rule Name, the CP function has the Deactivate Predefined Rules IE in the Update PDR of the PDR concerned, in a PFCP Session Modification Request. -/
abbrev namedRulesAreTurnedOffByName : Rule (GoalSeen [.namedRulesOff]) where
  sources := [⟨"29.244", "5.4.9"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ ∀ i ∈ x.ids, (rulesBy (·.update) x.request).any (fun p => p.kind == 1 && p.id == i && (p.elements.contents 107).contains x.value) = true
  respected := { goal := .namedRulesOff, ids := [1], value := [97], request := [(9, ie 56 [0, 1] ++ ie 107 [97])], after := [⟨1, 1, []⟩] }
  broken := { goal := .namedRulesOff, ids := [1], value := [97], request := [(9, ie 56 [0, 1])], after := [⟨1, 1, [(106, [97])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namedRulesAreTurnedOffByName.watch : Watch namedRulesAreTurnedOffByName where read := observe (goalsSeen [.namedRulesOff])

/-- To deactivate predefined FARs, URRs or QERs that were activated by their IDs, the CP function may include Remove FAR, Remove URR or Remove QER IEs with these IDs in a PFCP Session Modification Request. -/
abbrev numberedRulesMayBeRemoved : Rule (GoalSeen [.numberedRulesOff]) where
  sources := [⟨"29.244", "5.4.9"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ ∀ p ∈ x.ids.zip x.value, (rulesBy (·.remove) x.request).any (fun r => r.kind == p.2.toNat && r.id == p.1) = true
  respected := { goal := .numberedRulesOff, ids := [2147483649], value := [3], request := [(16, ie 108 [128, 0, 0, 1])], after := [⟨1, 1, []⟩] }
  broken := { goal := .numberedRulesOff, ids := [2147483649], value := [3], after := [⟨1, 1, [(108, [128, 0, 0, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numberedRulesMayBeRemoved.watch : Watch numberedRulesMayBeRemoved where read := observe (goalsSeen [.numberedRulesOff])

/-! ## Charging -/

/-- For EPC, the requirements for online and offline charging in the PS domain are preserved with a split SGW, PGW and TDF. -/
abbrev chargingRequirementsAreKept : Rule (Handling [.keepsTheChargingRequirements]) where
  sources := [⟨"29.244", "5.4.10"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.keepsTheChargingRequirements, [], true⟩
  broken := ⟨.keepsTheChargingRequirements, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingRequirementsAreKept.watch : Watch chargingRequirementsAreKept where read := observe (handlings [.keepsTheChargingRequirements])

/-- For online charging, or converged charging with quotas, the CP function provisions the URR with the Volume Quota or Time Quota, and with the Volume Threshold or Time Threshold too if it received a quota threshold. -/
abbrev quotaIsProvisioned : Rule (GoalSeen [.quotaCharging]) where
  sources := [⟨"29.244", "5.4.10"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachUrr (fun u => (!bitOf x.value 1 1 || u.has 73 && (!bitOf x.value 1 3 || u.has 31)) && (!bitOf x.value 1 2 || u.has 74 && (!bitOf x.value 1 3 || u.has 32))) = true
  respected := { goal := .quotaCharging, ids := [1], value := [5], after := [⟨1, 1, [(81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2]), (37, [2, 1, 0]), (73, [1, 0, 0, 0, 0, 0, 0, 1, 0]), (31, [1, 0, 0, 0, 0, 0, 0, 0, 200])]⟩] }
  broken := { goal := .quotaCharging, ids := [1], value := [2], after := [⟨1, 1, [(81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [1]), (37, [4, 0, 0]), (32, [0, 0, 0, 9])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quotaIsProvisioned.watch : Watch quotaIsProvisioned where read := observe (goalsSeen [.quotaCharging])

/-- When the OCS gave a final quota and asked to redirect the traffic once it is exhausted, the CP function redirects the traffic towards a redirect destination, by the procedure for traffic redirection, when it is notified that the final quota was reached. -/
abbrev finalQuotaRedirects : Rule (Handling [.redirectsTheTraffic]) where
  sources := [⟨"29.244", "5.4.10"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := .finalQuotaReached ∈ x.known
  demands x := x.done = true
  respected := ⟨.redirectsTheTraffic, [.finalQuotaReached], true⟩
  broken := ⟨.redirectsTheTraffic, [.finalQuotaReached], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def finalQuotaRedirects.watch : Watch finalQuotaRedirects where read := observe (handlings [.redirectsTheTraffic])

/-- To permit the redirection of HTTP traffic, the UP function has at least one HTTP packet, for example one that it stores when the Volume or Time Quota is reached. -/
abbrev httpPacketShouldBeKept : Rule (Handling [.keepsAnHttpPacket]) where
  sources := [⟨"29.244", "5.4.10"⟩]
  strength := .should
  actors := ["UP function"]
  applies x := .httpAtTheQuota ∈ x.known
  demands x := x.done = true
  respected := ⟨.keepsAnHttpPacket, [.httpAtTheQuota], true⟩
  broken := ⟨.keepsAnHttpPacket, [.httpAtTheQuota], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def httpPacketShouldBeKept.watch : Watch httpPacketShouldBeKept where read := observe (handlings [.keepsAnHttpPacket])

/-- To have the usage before and after a change of tariff reported apart, the CP function may set the Monitoring Time of the URR, and any Additional Monitoring Times, to the time of the change. -/
abbrev tariffChangeMayUseTheMonitoringTime : Rule (GoalSeen [.tariffChange]) where
  sources := [⟨"29.244", "5.4.10"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachUrr (fun u => u.first 33 == some x.value || (u.contents 147).any fun o => (elementsOf o).first 33 == some x.value) = true
  respected := { goal := .tariffChange, ids := [1], value := [1, 2, 3, 4], after := [⟨1, 1, [(81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2]), (33, [1, 2, 3, 4])]⟩] }
  broken := { goal := .tariffChange, ids := [1], value := [1, 2, 3, 4], after := [⟨1, 1, [(81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tariffChangeMayUseTheMonitoringTime.watch : Watch tariffChangeMayUseTheMonitoringTime where read := observe (goalsSeen [.tariffChange])

/-! ## Application reporting -/

/-- To have the start or stop of applications reported, the CP function creates PDRs that represent these applications, and associates to them a URR whose reporting triggers have Start of Traffic, Stop of Traffic, or both. -/
abbrev applicationReportingHasItsTriggers : Rule (GoalSeen [.applicationReporting]) where
  sources := [⟨"29.244", "5.4.11"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => (detection x.after p).has 24 && (urrsOf x.after p).any fun u => (!bitOf x.value 1 1 || armed u.elements 1 5) && (!bitOf x.value 1 2 || armed u.elements 1 6)) = true
  respected := { goal := .applicationReporting, ids := [1], value := [3], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [4]), (37, [48, 0, 0]), (148, [0, 0, 0, 0]), (108, [0, 0, 0, 2])]⟩] }
  broken := { goal := .applicationReporting, ids := [1], value := [2], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [4]), (37, [16, 0, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationReportingHasItsTriggers.watch : Watch applicationReportingHasItsTriggers where read := observe (goalsSeen [.applicationReporting])

/-- A quota of volume, time or events that is zero. -/
def hasZeroQuota (urr : Elements) : Bool := (urr.first 73).any (fun o => (o.drop 1).all (· == 0)) || [74, 148].any fun t => (urr.first t).any (·.all (· == 0))

/-- The CP function may give this URR a quota of zero and a FAR ID for Quota Action, so that the UP function drops or buffers the packets of the application until a quota is granted. -/
abbrev applicationMayWaitForItsQuota : Rule (GoalSeen [.applicationReporting]) where
  sources := [⟨"29.244", "5.4.11"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachUrr (fun u => hasZeroQuota u && u.has 108) = true
  respected := { goal := .applicationReporting, ids := [1], value := [3], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [4]), (37, [48, 0, 0]), (148, [0, 0, 0, 0]), (108, [0, 0, 0, 2])]⟩] }
  broken := { goal := .applicationReporting, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [4]), (37, [16, 0, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationMayWaitForItsQuota.watch : Watch applicationMayWaitForItsQuota where read := observe (goalsSeen [.applicationReporting])

/-- The FAR that the FAR ID for Quota Action names is provisioned by the "sdfHandl" instruction that came from the PCF, or by the local policies. -/
abbrev quotaActionFollowsTheSdfHandling : Rule (Handling [.followsTheSdfHandling]) where
  sources := [⟨"29.244", "5.4.11"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.followsTheSdfHandling, [], true⟩
  broken := ⟨.followsTheSdfHandling, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def quotaActionFollowsTheSdfHandling.watch : Watch quotaActionFollowsTheSdfHandling where read := observe (handlings [.followsTheSdfHandling])

/-- Unsolicited application reporting is for EPC only, not for 5GC, and the PDI of its PDRs has the application but no UE IP address. -/
abbrev unsolicitedReportingHasNoUeAddress : Rule (GoalSeen [.unsolicitedReporting]) where
  sources := [⟨"29.244", "5.4.11"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.epc = true ∧ x.eachPdr (fun p => let d := detection x.after p; d.has 24 && !d.has 93) = true
  respected := { goal := .unsolicitedReporting, ids := [1], on := [.sxc], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 24 [97])]⟩] }
  broken := { goal := .unsolicitedReporting, ids := [1], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 24 [97])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsolicitedReportingHasNoUeAddress.watch : Watch unsolicitedReportingHasNoUeAddress where read := observe (goalsSeen [.unsolicitedReporting])

/-- For unsolicited application reporting, a PFCP session that is not linked to any specific TDF session may be established. -/
abbrev unsolicitedReportingMayHaveItsSession : Rule (GoalSeen [.unsolicitedReporting]) where
  sources := [⟨"29.244", "5.4.11"⟩]
  strength := .may
  actors := ["CP function"]
  applies _ := True
  demands x := x.establishes = true
  respected := { goal := .unsolicitedReporting, ids := [1], establishes := true, on := [.sxc], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 24 [97])]⟩] }
  broken := { goal := .unsolicitedReporting, ids := [1], on := [.sxc], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 24 [97])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsolicitedReportingMayHaveItsSession.watch : Watch unsolicitedReportingMayHaveItsSession where read := observe (goalsSeen [.unsolicitedReporting])

def applicationReports (s : PfcpStep) : List ApplicationReport := match s.happens with
  | .acts _ (.reportsApplication x) => [x]
  | _ => []
/-- The Application Detection Information of the report. -/
def ApplicationReport.told (x : ApplicationReport) : Elements := (elementsOf x.report).inside 68

/-- When it detects the start or stop of an application, the UP function sends a Usage Report with the trigger Start of Traffic or Stop of Traffic and an Application Detection Information that has the Application ID. For the start, it also has the Flow Information and the Application Instance ID if the traffic flow information is deducible; for the stop, the Application Instance ID if one was given with the start. If the PDI has no UE IP address, the report has the one of the UE, and the Network Instance when several PDNs with overlapping addresses are used. With the flag for Reduced Application Detection Information, only the Application ID is reported. -/
abbrev applicationReportSaysWhatWasDetected : Rule ApplicationReport where
  sources := [⟨"29.244", "5.4.11"⟩, ⟨"29.244", "8.2.68"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := ((elementsOf x.report).first 63).any (fun o => bitOf o 1 (if x.start then 5 else 6)) = true ∧ x.told.has 24 = true ∧ (if x.reduced = true then x.told.all (·.1 == 24) = true else (x.start = true ∧ x.deducible = true → x.told.has 91 = true ∧ x.told.has 92 = true) ∧ (x.start = false ∧ x.instanceTold = true → x.told.has 91 = true) ∧ (x.addressKnown = false → (elementsOf x.report ++ x.told).has 93 = true ∧ (x.overlapping = true → (elementsOf x.report ++ x.told).has 22 = true)))
  respected := { start := true, report := ie 81 [0, 0, 0, 1] ++ ie 63 [16, 0, 0] ++ ie 68 (ie 24 [97] ++ ie 91 [49] ++ ie 92 [1, 0, 1, 97]) }
  broken := { start := false, report := ie 81 [0, 0, 0, 1] ++ ie 63 [32, 0, 0] ++ ie 68 (ie 24 [97]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationReportSaysWhatWasDetected.watch : Watch applicationReportSaysWhatWasDetected where read := observe applicationReports

/-! ## Transport level marking -/

/-- The CP function controls transport level marking with the DSCP in the Transport Level Marking of the FAR that is associated to the PDR for the traffic to be marked. -/
abbrev transportMarkingIsInTheFar : Rule (GoalSeen [.transportMarking]) where
  sources := [⟨"29.244", "5.4.13"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachFar (fun f => (forwardingOf f).first 30 == some x.value) = true
  respected := { goal := .transportMarking, ids := [1], value := [40, 252], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 30 [40, 252])]⟩] }
  broken := { goal := .transportMarking, ids := [1], value := [40, 252], after := [⟨1, 1, [(108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportMarkingIsInTheFar.watch : Watch transportMarkingIsInTheFar where read := observe (goalsSeen [.transportMarking])

/-- The CP function may change transport level marking by changing the Transport Level Marking in the FAR. -/
abbrev transportMarkingMayChange : Rule SessionAsked where
  sources := [⟨"29.244", "5.4.13"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.before.any (fun f => f.kind == 3 && (forwardingOf f).has 30) = true
  demands x := x.before.any (fun f => f.kind == 3 && (forwardingOf f).has 30 && (ruleWith x.after 3 f.id).any fun g => (forwardingOf g).first 30 != (forwardingOf f).first 30) = true
  respected := { before := [⟨3, 1, [(44, [2, 0]), (4, ie 30 [40, 252])]⟩], after := [⟨3, 1, [(44, [2, 0]), (4, ie 30 [48, 252])]⟩] }
  broken := { before := [⟨3, 1, [(44, [2, 0]), (4, ie 30 [40, 252])]⟩], after := [⟨3, 1, [(44, [2, 0]), (4, ie 30 [40, 252])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportMarkingMayChange.watch : Watch transportMarkingMayChange where read := observe sessionsAsked

/-- What a FAR may have for transport level marking. `byImportance`: Extended Transport Level Marking, a DSCP for PDU Set Importance values; `byIncoming`: the flag TLMIP; `given`: a Transport Level Marking.
From: 29.244 5.4.13 -/
inductive MarkingOption where
  | given
  | byImportance
  | byIncoming
deriving DecidableEq
def MarkingOption.taken (o : MarkingOption) (g : RuleGiven) : Bool :=
  let forwarding := g.sent.inside 4 ++ g.sent.inside 11
  match o with | .given => forwarding.has 30 | .byImportance => forwarding.has 383 | .byIncoming => forwarding.bit 398 1
/-- The marking by PDU Set Importance is for 5GC, with the PDUSM and PSITLM features. -/
def MarkingOption.isOpen (o : MarkingOption) (g : RuleGiven) : Bool := o == .given || g.fiveG && (o == .byIncoming || g.supports .pduSets && g.supports .importanceMarking)
def markingOptions : PfcpStep → List (OptionTaken MarkingOption) := optionsTaken 3 [.given, .byImportance, .byIncoming] MarkingOption.taken

/-- A FAR may have a Transport Level Marking, also the one that an I-SMF or V-SMF derives by its local policy. In 5GC, it may have Extended Transport Level Markings, each with a DSCP for PDU Set Importance values, if the PSA UPF supports PDUSM and PSITLM; and from an I-SMF or V-SMF the flag TLMIP. An I-SMF or V-SMF may also give neither. -/
abbrev farMayAskForMarking : Rule (OptionTaken MarkingOption) where
  sources := [⟨"29.244", "5.4.13"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.option.isOpen x.given = true
  demands x := x.taken = true
  respected := ⟨.given, true, { sent := [(4, ie 30 [40, 252])], rule := [(4, ie 30 [40, 252])] }⟩
  broken := ⟨.byIncoming, false, { sent := [(4, ie 30 [40, 252])], rule := [(4, ie 30 [40, 252])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farMayAskForMarking.watch : Watch farMayAskForMarking where read := observe markingOptions

/-- The SMF asks for transport level marking by PDU Set Importance only in 5GC and only if the PSA UPF supports the PDUSM and PSITLM features; the flag TLMIP is also for 5GC only. -/
abbrev importanceMarkingNeedsItsFeatures : Rule (OptionTaken MarkingOption) where
  sources := [⟨"29.244", "5.4.13"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.taken = true
  demands x := x.option.isOpen x.given = true
  respected := ⟨.given, true, { sent := [(4, ie 30 [40, 252])], rule := [(4, ie 30 [40, 252])] }⟩
  broken := ⟨.byImportance, true, { sent := [(4, ie 383 [1])], rule := [(4, ie 383 [1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def importanceMarkingNeedsItsFeatures.watch : Watch importanceMarkingNeedsItsFeatures where read := observe markingOptions

/-- When the UP function marks as it is told, and when by its own logic. -/
def markingDuties : List (RuleDeed × List Circumstance) := [(.marksTheTransport, [.markingProvisioned]), (.marksByItsOwnLogic, [.noMarkingInstruction])]

/-- The UP function marks the detected traffic as the FAR says, also for the traffic of an IPsec child SA, and sends the marked packets to the peer entity. If the FARs have no instruction for transport level marking, the UPF marks by its pre-configured logic. -/
abbrev transportIsMarked : Rule (Handling [.marksTheTransport, .marksByItsOwnLogic]) where
  sources := [⟨"29.244", "5.4.13"⟩, ⟨"29.244", "5.4.16.2"⟩, ⟨"29.244", "5.4.16.3"⟩, ⟨"29.244", "5.4.17"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.calledFor markingDuties = true
  demands x := x.done = true
  respected := ⟨.marksTheTransport, [.markingProvisioned], true⟩
  broken := ⟨.marksByItsOwnLogic, [.noMarkingInstruction], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportIsMarked.watch : Watch transportIsMarked where read := observe (handlings [.marksTheTransport, .marksByItsOwnLogic])

/-- When the anchor SMF has told an I-SMF or V-SMF that transport level marking is applied to QoS flows, it may ask the I-UPF or V-UPF to derive the marking of outgoing packets from the one of the incoming packets, with TLMIP set to 1 in the downlink and uplink FARs of these QoS flows. -/
abbrev incomingMarkingMayBeReused : Rule (Handling [.asksForTheIncomingMarking]) where
  sources := [⟨"29.244", "5.4.13"⟩, ⟨"29.244", "7.5.2.3"⟩, ⟨"29.244", "7.5.4.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := .anchorMarks ∈ x.known
  demands x := x.done = true
  respected := ⟨.asksForTheIncomingMarking, [.anchorMarks], true⟩
  broken := ⟨.asksForTheIncomingMarking, [.anchorMarks], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def incomingMarkingMayBeReused.watch : Watch incomingMarkingMayBeReused where read := observe (handlings [.asksForTheIncomingMarking])

/-- An I-SMF or V-SMF asks for this only if the anchor SMF has told it that transport level marking is applied to the QoS flows. -/
abbrev incomingMarkingNeedsTheAnchor : Rule (Handling [.asksForTheIncomingMarking]) where
  sources := [⟨"29.244", "5.4.13"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.done = true
  demands x := .anchorMarks ∈ x.known
  respected := ⟨.asksForTheIncomingMarking, [.anchorMarks], true⟩
  broken := ⟨.asksForTheIncomingMarking, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def incomingMarkingNeedsTheAnchor.watch : Watch incomingMarkingNeedsTheAnchor where read := observe (handlings [.asksForTheIncomingMarking])

/-! ## Deferred activation and deactivation -/

/-- The time that is wanted, `none` for zero. -/
def wantedTime (value : Octets) : Option Octets := if number value = 0 then none else some value

/-- When both functions support DPDRA and a PCC rule is provisioned in deferred mode, the CP function provisions the PDR, in a Create PDR or Update PDR, with an Activation Time and a Deactivation Time that are exactly the Rule-Activation-Time and the Rule-Deactivation-Time of the PCRF, as far as there are any. -/
abbrev deferredRuleHasItsTimes : Rule (GoalSeen [.deferredRule]) where
  sources := [⟨"29.244", "5.4.14"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => p.elements.first 163 == wantedTime (x.value.take 4) && p.elements.first 164 == wantedTime (x.value.drop 4)) = true
  respected := { goal := .deferredRule, ids := [1], value := [0, 0, 0, 9, 0, 0, 0, 0], after := [⟨1, 1, [(163, [0, 0, 0, 9])]⟩] }
  broken := { goal := .deferredRule, ids := [1], value := [0, 0, 0, 9, 0, 0, 0, 0], after := [⟨1, 1, [(164, [0, 0, 0, 9])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredRuleHasItsTimes.watch : Watch deferredRuleHasItsTimes where read := observe (goalsSeen [.deferredRule])

/-- The CP function provisions a PDR with an Activation Time or a Deactivation Time only if the UP function supports DPDRA. -/
abbrev deferredTimesNeedTheFeature : Rule (RuleAsked 1) where
  sources := [⟨"29.244", "5.4.14"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.given.sent.has 163 = true ∨ x.given.sent.has 164 = true
  demands x := x.given.supports .deferredPdrs = true
  respected := ⟨{ up := some [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], sent := [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (163, [0, 0, 0, 9])], rule := [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (163, [0, 0, 0, 9])] }⟩
  broken := ⟨{ sent := [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (163, [0, 0, 0, 9])], rule := [(2, ie 20 [1]), (108, [0, 0, 0, 1]), (163, [0, 0, 0, 9])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredTimesNeedTheFeature.watch : Watch deferredTimesNeedTheFeature where read := observe (rulesAsked 1)

def pdrStatuses (s : PfcpStep) : List PdrStatus := match s.happens with
  | .acts _ (.statusOfPdr x) => [x]
  | _ => []
/-- The status that the times give now. With both: when the activation comes first, the PDR is active between them; when the deactivation comes first, before it and after the activation. -/
def PdrStatus.expected (x : PdrStatus) : Bool := match x.activation, x.deactivation with
  | none, none => true
  | some a, none => a ≤ x.now
  | none, some d => x.now < d
  | some a, some d => if a < d then a ≤ x.now && x.now < d else x.now < d || a ≤ x.now

/-- Without Activation Time and Deactivation Time, a PDR is active as soon as it comes. With an Activation Time only, it is inactive until then and active after it; with a Deactivation Time only, active until then and inactive after it. With both, in the order of the two times: inactive, active and inactive again if the activation comes first, and active, inactive and active again if the deactivation does; when both have passed, the later one counts. -/
abbrev pdrIsActiveByItsTimes : Rule PdrStatus where
  sources := [⟨"29.244", "5.4.14"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.activation = none ∨ x.activation ≠ x.deactivation
  demands x := x.active = x.expected
  respected := ⟨some 10, some 20, 15, true⟩
  broken := ⟨some 10, some 20, 25, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrIsActiveByItsTimes.watch : Watch pdrIsActiveByItsTimes where read := observe pdrStatuses

/-- When a PDR becomes inactive, the UP function keeps it stored with its FAR, URRs and QERs, and behaves as if it were deleted. -/
abbrev inactivePdrIsKeptButNotUsed : Rule (Handling [.keepsTheInactivePdr, .appliesTheInactivePdr]) where
  sources := [⟨"29.244", "5.4.14"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = decide (x.deed = .keepsTheInactivePdr)
  respected := ⟨.keepsTheInactivePdr, [], true⟩
  broken := ⟨.appliesTheInactivePdr, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactivePdrIsKeptButNotUsed.watch : Watch inactivePdrIsKeptButNotUsed where read := observe (handlings [.keepsTheInactivePdr, .appliesTheInactivePdr])

/-! ## Packet rates -/

/-- The flags of a Packet Rate: a maximum uplink rate, a maximum downlink rate, additional maximum rates.
From: 29.244 5.4.15.2 -/
inductive RateOption where
  | uplink
  | downlink
  | additional
deriving DecidableEq
def RateOption.taken (o : RateOption) (g : RuleGiven) : Bool := g.sent.bit 94 (match o with | .uplink => 1 | .downlink => 2 | .additional => 3)

/-- A Packet Rate may have a maximum uplink or downlink packet rate, or both, and additional maximum rates if more packets are allowed beyond them. -/
abbrev packetRateMayHave : Rule (OptionTaken RateOption) where
  sources := [⟨"29.244", "5.4.15.2"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.given.sent.has 94 = true
  demands x := x.taken = true
  respected := ⟨.downlink, true, { sent := [(94, [2, 0, 0, 9])], rule := [(94, [2, 0, 0, 9])] }⟩
  broken := ⟨.uplink, false, { sent := [(94, [2, 0, 0, 9])], rule := [(94, [2, 0, 0, 9])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetRateMayHave.watch : Watch packetRateMayHave where read := observe (optionsTaken 7 [.uplink, .downlink, .additional] RateOption.taken)

/-- The maximum downlink rate of a Packet Rate: a time unit and two octets. -/
def downlinkRate (o : Octets) : Option Octets := if bitOf o 1 2 then some ((o.drop (if bitOf o 1 1 then 4 else 1)).take 3) else none
/-- The PDRs concerned are associated with one QER that satisfies `f`. -/
def GoalSeen.oneQer {goals : List RuleGoal} (x : GoalSeen goals) (f : Elements → Bool) : Bool := x.after.any fun q => q.kind == 7 && f q.elements && x.eachPdr fun p => (p.elements.contents 109).any (number · == q.id)

/-- The PDRs concerned have the QER that their rate control needs. -/
def GoalSeen.rateIsControlled {goals : List RuleGoal} (x : GoalSeen goals) : Bool := match x.goal with
  | .servingPlmnRate => x.eachQer fun q => (q.first 94).any (fun o => downlinkRate o == some x.value) && !q.bit 251 1
  | .smallDataRate => x.oneQer fun q => q.has 94 && q.bit 251 1
  | .apnRate => x.oneQer fun q => q.has 94 && q.bit 251 1 && q.has 28
  | _ => x.eachQer (·.has 94)

/-- The CP function controls packet rate enforcement, which supports APN rate control, Small Data Rate Control and Serving PLMN rate control, with a QER that has a Packet Rate and is associated to the PDRs of the traffic. For Serving PLMN rate control, the maximum downlink rate is the one that its parameters permit, and the status of the usage is not to be reported. For Small Data Rate Control, one QER is associated to all the uplink and downlink PDRs of the PDU session, and the status is to be reported. For APN rate control, the QER is associated to all the PDRs of the PDN connection, has a QER Correlation ID, and the status is to be reported. -/
abbrev packetRateHasItsQer : Rule (GoalSeen [.packetRate, .servingPlmnRate, .smallDataRate, .apnRate]) where
  sources := [⟨"29.244", "5.4.15.1"⟩, ⟨"29.244", "5.4.15.2"⟩, ⟨"29.244", "5.4.15.3"⟩, ⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.rateIsControlled = true
  respected := { goal := .smallDataRate, ids := [1, 2], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨1, 2, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (94, [3, 0, 0, 9, 0, 0, 9]), (251, [1])]⟩] }
  broken := { goal := .servingPlmnRate, ids := [1], value := [0, 0, 9], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (94, [2, 0, 0, 9]), (251, [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetRateHasItsQer.watch : Watch packetRateHasItsQer where read := observe (goalsSeen [.packetRate, .servingPlmnRate, .smallDataRate, .apnRate])

/-- When Serving PLMN rate control is applied together with Small Data Rate Control, or with APN rate control, the CP function may provision one QER, the one of the latter, or a QER for each and associate the downlink PDRs to both. -/
abbrev bothRatesMayBeControlled : Rule (GoalSeen [.bothRates]) where
  sources := [⟨"29.244", "5.4.15.3"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => let l := (qersOf x.after p).filter fun q => q.elements.has 94; l.length == 1 && l.all (·.elements.bit 251 1) || l.length == 2 && l.any (·.elements.bit 251 1) && l.any fun q => !q.elements.bit 251 1) = true
  respected := { goal := .bothRates, ids := [1], after := [⟨1, 1, [(109, [0, 0, 0, 1]), (109, [0, 0, 0, 2])]⟩, ⟨7, 1, [(94, [2, 0, 0, 9])]⟩, ⟨7, 2, [(94, [2, 0, 0, 9]), (251, [1])]⟩] }
  broken := { goal := .bothRates, ids := [1], after := [⟨1, 1, []⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothRatesMayBeControlled.watch : Watch bothRatesMayBeControlled where read := observe (goalsSeen [.bothRates])

def packetsLimited (s : PfcpStep) : List PacketLimited := match s.happens with
  | .acts _ (.limitsPacket x) => [x]
  | _ => []

/-- The UP function counts the uplink and downlink packets within the time period, and once the maximum allowed rate is reached it discards or delays further packets. This maximum is the number of packets per time unit, plus the number of additional packets if additional maximum rates are given. -/
abbrev packetsBeyondTheRateWait : Rule PacketLimited where
  sources := [⟨"29.244", "5.4.15.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.passed = decide (x.place ≤ x.allowed + x.additional.getD 0)
  respected := ⟨10, some 2, 12, true⟩
  broken := ⟨10, none, 11, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetsBeyondTheRateWait.watch : Watch packetsBeyondTheRateWait where read := observe packetsLimited

def rateStatusesUsed (s : PfcpStep) : List RateStatusUsed := match s.happens with
  | .acts _ (.usesRateStatus x) => [x]
  | _ => []

/-- When the CP function gave a Packet Rate Status, the UP function first enforces it, until its limits are reached or its validity time expires, and only then the Packet Rate. -/
abbrev rateStatusComesFirst : Rule RateStatusUsed where
  sources := [⟨"29.244", "5.4.15.2"⟩, ⟨"29.244", "7.5.2.5"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.byStatus = (x.valid && x.remaining.any (0 < ·))
  respected := ⟨some 3, true, true⟩
  broken := ⟨some 3, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateStatusComesFirst.watch : Watch rateStatusComesFirst where read := observe rateStatusesUsed

/-- The response that accepts the deletion of a session with QERs. `asked`: the QERs whose QER Control Indications have RCSR set to 1; `told`: those for which the response has a Packet Rate Status.
From: 29.244 5.4.15.2, 29.244 5.4.15.3 -/
structure RatesAtRelease where
  asked : List Nat
  told : List Nat
deriving DecidableEq
def ratesAtRelease (s : PfcpStep) : List RatesAtRelease := match s.happens with
  | .passes m (some q) => if !(m.message.is .sessionDeletionResponse && m.message.accepts) then [] else
    (s.before.contentFor q).toList.filterMap fun c => if !c.rules.any (·.kind == 7) then none else
      some ⟨(c.rules.filter fun r => r.kind == 7 && r.elements.bit 251 1).map (·.id), ((m.message.all.contents 252).filter fun o => (elementsOf o).has 193).flatMap fun o => ((elementsOf o).contents 109).map number⟩
  | _ => []

/-- When the PFCP session is released, the UP function sends the Packet Rate Status for every QER for which the CP function has asked it in the QER Control Indications, and for no other. -/
abbrev rateStatusIsReportedAtRelease : Rule RatesAtRelease where
  sources := [⟨"29.244", "5.4.15.2"⟩, ⟨"29.244", "5.4.15.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := (∀ i ∈ x.asked, i ∈ x.told) ∧ ∀ i ∈ x.told, i ∈ x.asked
  respected := ⟨[1], [1]⟩
  broken := ⟨[], [1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateStatusIsReportedAtRelease.watch : Watch rateStatusIsReportedAtRelease where read := observe ratesAtRelease

/-- When APN rate control and Small Data Rate Control start and stop: all these circumstances hold. -/
def rateMoves : List (RuleDeed × List Circumstance) := [(.startsApnControl, [.movedToEpc, .apnControlRequired]), (.stopsSmallDataControl, [.movedToEpc, .smallDataControlRan]), (.startsSmallDataControl, [.movedTo5gc, .smallDataControlRequired]), (.stopsApnControl, [.movedTo5gc, .apnControlRan])]

/-- For a PDU session that supports interworking with EPC, upon mobility from 5GS to EPS the SMF/PGW-C starts APN rate control, if the PDN connections of the UE to the APN require it, and stops Small Data Rate Control, if it was performed; upon mobility from EPS to 5GS, it starts Small Data Rate Control, if required, and stops APN rate control, if it was performed. -/
abbrev rateControlFollowsTheMove : Rule (Handling [.startsApnControl, .stopsApnControl, .startsSmallDataControl, .stopsSmallDataControl]) where
  sources := [⟨"29.244", "5.4.15.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := rateMoves.any (fun t => t.1 == x.deed && t.2.all x.known.contains) = true
  demands x := x.done = true
  respected := ⟨.startsApnControl, [.movedToEpc, .apnControlRequired], true⟩
  broken := ⟨.stopsSmallDataControl, [.movedToEpc, .smallDataControlRan], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateControlFollowsTheMove.watch : Watch rateControlFollowsTheMove where read := observe (handlings [.startsApnControl, .stopsApnControl, .startsSmallDataControl, .stopsSmallDataControl])

/-- When the same QER serves in EPC and in 5GC, and the SMF/PGW-C updates it for the rate control of the other system, it also asks the UP function to report the packet rate status at once, with a Query Packet Rate Status in the PFCP Session Modification Request. -/
abbrev rateStatusIsQueriedAtTheMove : Rule (GoalSeen [.sameQerAfterMove]) where
  sources := [⟨"29.244", "5.4.15.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.request.has 263 = true
  respected := { goal := .sameQerAfterMove, ids := [1], request := [(263, ie 109 [0, 0, 0, 1])], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(94, [2, 0, 0, 9])]⟩] }
  broken := { goal := .sameQerAfterMove, ids := [1], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(94, [2, 0, 0, 9])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateStatusIsQueriedAtTheMove.watch : Watch rateStatusIsQueriedAtTheMove where read := observe (goalsSeen [.sameQerAfterMove])

/-- Additional PDRs that the SMF/PGW-C sets up for S5/S8 tunnels, for a PDU session that supports interworking with EPS, are not associated to the QER of the Small Data Rate Control. -/
abbrev interworkingTunnelsAreNotLimited : Rule (GoalSeen [.interworkingTunnels]) where
  sources := [⟨"29.244", "5.4.15.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => !(p.elements.contents 109).any (number · == number x.value)) = true
  respected := { goal := .interworkingTunnels, ids := [2], value := [0, 0, 0, 1], after := [⟨1, 2, []⟩, ⟨7, 1, [(94, [2, 0, 0, 9])]⟩] }
  broken := { goal := .interworkingTunnels, ids := [2], value := [0, 0, 0, 1], after := [⟨1, 2, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(94, [2, 0, 0, 9])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interworkingTunnelsAreNotLimited.watch : Watch interworkingTunnelsAreNotLimited where read := observe (goalsSeen [.interworkingTunnels])

/-! ## QoS differentiation by IPsec child SA -/

/-- For QoS differentiation of the traffic between a UE and an N3IWF in another network, the SMF provides a PDR to the UPF, by the mapping rules between the DSCP markings of the IPsec child SAs and the QoS required, for the downlink traffic. This holds for the access to PLMN services via an SNPN, to SNPN services via a PLMN, and for UEs behind an RG. -/
abbrev childSaHasItsPdr : Rule (GoalSeen [.ipsecTraffic]) where
  sources := [⟨"29.244", "5.4.16.2"⟩, ⟨"29.244", "5.4.16.3"⟩, ⟨"29.244", "5.4.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.eachPdr (fun p => sideOf p != some 0) = true
  respected := { goal := .ipsecTraffic, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1]), (109, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 30 [40, 252])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { goal := .ipsecTraffic, ids := [1], value := [1], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def childSaHasItsPdr.watch : Watch childSaHasItsPdr where read := observe (goalsSeen [.ipsecTraffic])

/-- This PDR may have an Application ID, to detect the downlink packets with the specific DSCP and the IP address of the N3IWF. -/
abbrev childSaMayBeAnApplication : Rule (GoalSeen [.ipsecTraffic]) where
  sources := [⟨"29.244", "5.4.16.2"⟩, ⟨"29.244", "5.4.16.3"⟩, ⟨"29.244", "5.4.17"⟩]
  strength := .may
  actors := ["SMF"]
  applies _ := True
  demands x := x.eachPdrHas 24 = true
  respected := { goal := .ipsecTraffic, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1]), (109, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 30 [40, 252])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { goal := .ipsecTraffic, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def childSaMayBeAnApplication.watch : Watch childSaMayBeAnApplication where read := observe (goalsSeen [.ipsecTraffic])

/-- QoS differentiation is optional. If the QoS flow for this traffic is established, the SMF may associate a QER to the PDR to ensure its QoS; otherwise, a URR, to have the traffic reported when it is detected. -/
abbrev childSaMayHaveItsQer : Rule (GoalSeen [.ipsecTraffic]) where
  sources := [⟨"29.244", "5.4.16.1"⟩, ⟨"29.244", "5.4.16.2"⟩, ⟨"29.244", "5.4.16.3"⟩, ⟨"29.244", "5.4.17"⟩]
  strength := .may
  actors := ["SMF"]
  applies _ := True
  demands x := (if x.value = [1] then x.eachQer (fun _ => true) else x.eachUrr (fun _ => true)) = true
  respected := { goal := .ipsecTraffic, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1]), (109, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 30 [40, 252])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { goal := .ipsecTraffic, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def childSaMayHaveItsQer.watch : Watch childSaMayHaveItsQer where read := observe (goalsSeen [.ipsecTraffic])

/-- This URR may have the reporting trigger Start of Traffic. -/
abbrev childSaMayBeReportedAtItsStart : Rule (GoalSeen [.ipsecTraffic]) where
  sources := [⟨"29.244", "5.4.16.2"⟩, ⟨"29.244", "5.4.16.3"⟩, ⟨"29.244", "5.4.17"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.value ≠ [1] ∧ x.eachUrr (fun _ => true) = true
  demands x := x.eachUrr (armed · 1 5) = true
  respected := { goal := .ipsecTraffic, ids := [1], value := [0], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1]), (81, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 30 [40, 252])]⟩, ⟨6, 1, [(62, [4]), (37, [16, 0, 0])]⟩] }
  broken := { goal := .ipsecTraffic, ids := [1], value := [0], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [4]), (37, [2, 0, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def childSaMayBeReportedAtItsStart.watch : Watch childSaMayBeReportedAtItsStart where read := observe (goalsSeen [.ipsecTraffic])

/-- The SMF may also give a DSCP in the Transport Level Marking of the FAR that is associated to this PDR. -/
abbrev childSaMayBeMarked : Rule (GoalSeen [.ipsecTraffic]) where
  sources := [⟨"29.244", "5.4.16.2"⟩, ⟨"29.244", "5.4.16.3"⟩, ⟨"29.244", "5.4.17"⟩]
  strength := .may
  actors := ["SMF"]
  applies _ := True
  demands x := x.eachFar (fun f => (forwardingOf f).has 30) = true
  respected := { goal := .ipsecTraffic, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 24 [97]), (108, [0, 0, 0, 1]), (109, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 30 [40, 252])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { goal := .ipsecTraffic, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def childSaMayBeMarked.watch : Watch childSaMayBeMarked where read := observe (goalsSeen [.ipsecTraffic])

end FiveG.Pfcp
