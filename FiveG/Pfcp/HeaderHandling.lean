import FiveG.Pfcp.ExtendedReality

/-! The handling of payload headers: 29.244 5.41. That it needs USHPH is in `ForwardingRules.lean`; what a UPF holds after an update, in `N6Delay.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5.41.2, 5.41.3 The Header Handling Control Rules -/

/-- A Header Handling Control Rule that a request gives in a FAR. `created`: in a Create FAR, or with an ID that the FAR did not have. A rule with its ID alone, or without anything, is a deletion.
From: 29.244 5.41.2 -/
structure HeaderRuleGiven where
  created : Bool := true
  rule : Elements
deriving DecidableEq
def headerRulesIn (l : Elements) : List Elements := ((l.inside 4).contents 361 ++ (l.inside 11).contents 361).map elementsOf
def headerRulesGiven (s : PfcpStep) : List HeaderRuleGiven := (sessionsAsked s).flatMap fun x =>
  let held (id : Nat) : List (Option Octets) := (x.before.filter fun r => r.kind == 3 && r.id == id).flatMap fun r => (headerRulesIn r.elements).map (·.first 373)
  (rulesBy (·.create) x.request).flatMap (fun r => if r.kind == 3 then (headerRulesIn r.elements).map (⟨true, ·⟩) else [])
    ++ (rulesBy (·.update) x.request).flatMap fun r => if r.kind == 3 then (headerRulesIn r.elements).map fun h => ⟨!(held r.id).contains (h.first 373), h⟩ else []
def HeaderRuleGiven.deletes (x : HeaderRuleGiven) : Bool := x.rule.all (·.1 == 373)
def HeaderRuleGiven.controls (x : HeaderRuleGiven) : List Elements := (x.rule.contents 363).map elementsOf
def HeaderRuleGiven.reporting (x : HeaderRuleGiven) : List Elements := (x.rule.contents 362).map elementsOf

/-- A new Header Handling Control Rule has its ID, a Header Detection Reference and at least one Header Handling Control Information. -/
abbrev newHeaderRuleIsComplete : Rule HeaderRuleGiven where
  sources := [⟨"29.244", "5.41.2"⟩, ⟨"23.501", "5.8.2.22"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.created = true ∧ x.deletes = false
  demands x := x.rule.has 373 = true ∧ x.rule.has 364 = true ∧ x.controls ≠ []
  respected := ⟨true, [(373, [1]), (364, [97]), (363, ie 372 [1] ++ ie 368 [2] ++ ie 370 [98])]⟩
  broken := ⟨true, [(373, [1]), (364, [97])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newHeaderRuleIsComplete.watch : Watch newHeaderRuleIsComplete where read := observe headerRulesGiven

/-- Each Header Handling Control Information has its ID; when its action is to replace, it has the Header Value. -/
abbrev headerControlIsComplete : Rule HeaderRuleGiven where
  sources := [⟨"29.244", "5.41.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.controls ≠ []
  demands x := ∀ c ∈ x.controls, c.has 372 = true ∧ (((c.first 368).any (lowBits · == 2)) = true → c.has 370 = true)
  respected := ⟨true, [(373, [1]), (364, [97]), (363, ie 372 [1] ++ ie 368 [2] ++ ie 370 [98])]⟩
  broken := ⟨true, [(373, [1]), (364, [97]), (363, ie 372 [1] ++ ie 368 [2])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerControlIsComplete.watch : Watch headerControlIsComplete where read := observe headerRulesGiven

/-- Each Header Handling Reporting Control Info has a Reporting Endpoint ID, the notification URI and the Notification Correlation ID; a Reporting Suggestion Info for a delay tolerant report has the reporting time. -/
abbrev headerReportingIsComplete : Rule HeaderRuleGiven where
  sources := [⟨"29.244", "5.41.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := (∃ c ∈ x.reporting, c.all (·.1 == 366) = false)
  demands x := ∀ c ∈ x.reporting, c.all (·.1 == 366) = true ∨ c.has 366 = true ∧ c.has 296 = true ∧ c.has 297 = true ∧ (∀ o ∈ c.first 335, lowBits o = 0 → 5 ≤ o.length)
  respected := ⟨true, [(373, [1]), (364, [97]), (363, ie 372 [1] ++ ie 368 [2] ++ ie 370 [98]), (362, ie 366 [1] ++ ie 296 [99] ++ ie 297 [5] ++ ie 335 [0, 0, 0, 0, 7])]⟩
  broken := ⟨true, [(373, [1]), (364, [97]), (363, ie 372 [1] ++ ie 368 [2] ++ ie 370 [98]), (362, ie 366 [1] ++ ie 296 [99])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerReportingIsComplete.watch : Watch headerReportingIsComplete where read := observe headerRulesGiven

/-- What a Header Handling Control Rule may have besides. In its control information: `reference`, `action`, `information`, `value`, `condition`, `reporting` of the action, `severalControls`; in its reporting control information: `indication`, `suggestion`; in the rule: `detectionSupport`, `reports`.
From: 29.244 5.41.2, 29.244 5.41.3 -/
inductive HeaderOption where
  | reference
  | action
  | information
  | value
  | condition
  | reporting
  | severalControls
  | indication
  | suggestion
  | detectionSupport
  | reports
deriving DecidableEq
def HeaderOption.all : List HeaderOption := [.reference, .action, .information, .value, .condition, .reporting, .severalControls, .indication, .suggestion, .detectionSupport, .reports]
def HeaderOption.taken (o : HeaderOption) (x : HeaderRuleGiven) : Bool := match o with
  | .reference => x.controls.any (·.has 367) | .action => x.controls.any (·.has 368) | .information => x.controls.any (·.has 369) | .value => x.controls.any (·.has 370)
  | .condition => x.controls.any (·.has 371) | .reporting => x.controls.any (·.has 366) | .severalControls => 2 ≤ x.controls.length
  | .indication => x.reporting.any (·.has 380) | .suggestion => x.reporting.any (·.has 335) | .detectionSupport => x.rule.has 365 | .reports => !x.reporting.isEmpty
/-- One of these options, in a Header Handling Control Rule. `taken`: the rule has it.
From: 29.244 5.41.2, 29.244 5.41.3 -/
structure HeaderOptionTaken where
  option : HeaderOption
  taken : Bool
  given : HeaderRuleGiven
deriving DecidableEq
def headerOptions (s : PfcpStep) : List HeaderOptionTaken := (headerRulesGiven s).flatMap fun g => HeaderOption.all.map fun o => ⟨o, o.taken g, g⟩

/-- A Header Handling Control Rule may have several control informations, each with a reference to an action configured in the UPF, an action, a Header Information, a Header Value, a condition and what is to be reported; the Header Detection Support Information; and Header Handling Reporting Control Infos, each with an indication to report only the first occurrence and with a Reporting Suggestion Info. -/
abbrev headerRuleMayHave : Rule HeaderOptionTaken where
  sources := [⟨"29.244", "5.41.2"⟩, ⟨"29.244", "5.41.3"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.given.deletes = false ∧ (x.option = .indication ∨ x.option = .suggestion → x.given.reporting ≠ [])
  demands x := x.taken = true
  respected := ⟨.action, true, ⟨true, [(373, [1]), (364, [97]), (363, ie 372 [1] ++ ie 368 [2] ++ ie 370 [98])]⟩⟩
  broken := ⟨.condition, false, ⟨true, [(373, [1]), (364, [97]), (363, ie 372 [1] ++ ie 368 [2] ++ ie 370 [98])]⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerRuleMayHave.watch : Watch headerRuleMayHave where read := observe headerOptions

/-! ## 5.41.2 What the SMF wants -/

/-- When the PCC rule has Header Handling Control information, the SMF associates the PDR with a FAR that has Header Handling Control Rules. For each consumer that is to be notified, the SMF itself included when it decides so, there is a Header Handling Reporting Control Info with its URI, and with the Minimum Wait Time if there is one. -/
abbrev pdrHasItsHeaderRules : Rule (GoalSeen [.headerHandling, .headerReports, .headerReportPause]) where
  sources := [⟨"29.244", "5.41.2"⟩, ⟨"29.244", "5.41.3"⟩, ⟨"23.501", "5.8.2.22"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachFar (fun f => (headerRulesIn f.elements).any fun h => if x.goal = .headerHandling then h.has 363 else (h.contents 362).any fun o => (elementsOf o).first (if x.goal = .headerReports then 296 else 246) == some x.value) = true
  respected := wished .headerHandling [1] [] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]]
  broken := wished .headerReports [1] [7] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrHasItsHeaderRules.watch : Watch pdrHasItsHeaderRules where read := observe (goalsSeen [.headerHandling, .headerReports, .headerReportPause])

/-- To delete a Header Handling Control Rule, the SMF sends it with its ID alone; to delete all those of the Forwarding Parameters, it sends one with a null length. -/
abbrev headerRulesAreDeletedByTheirId : Rule (GoalSeen [.headerRuleDeleted, .headerRulesAllDeleted]) where
  sources := [⟨"29.244", "5.41.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ ∀ i ∈ x.ids, (rulesBy (·.update) x.request).any (fun u => u.kind == 3 && u.id == i && (headerRulesIn u.elements).contains (if x.goal = .headerRuleDeleted then [(373, x.value)] else [])) = true
  respected := wished .headerRuleDeleted [1] [1] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]] (some [group 10 [farId 1, group 11 [group 361 [ie 373 [1]]]]])
  broken := wished .headerRulesAllDeleted [1] [] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]] (some [group 10 [farId 1, group 11 [group 361 [ie 373 [1]]]]])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerRulesAreDeletedByTheirId.watch : Watch headerRulesAreDeletedByTheirId where read := observe (goalsSeen [.headerRuleDeleted, .headerRulesAllDeleted])

/-- In an Update FAR, the SMF may change a Header Handling Control Rule, named by its ID, with elements that are new, modified or deleted; and it may provision a rule with a new ID. -/
abbrev headerRulesMayBeUpdated : Rule (GoalSeen [.headerRuleChanged, .headerRuleAdded]) where
  sources := [⟨"29.244", "5.41.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ ∀ i ∈ x.ids, (rulesBy (·.update) x.request).any (fun u => u.kind == 3 && u.id == i && (headerRulesIn u.elements).any fun h => h.first 373 == some x.value && 2 ≤ h.length) = true
  respected := wished .headerRuleChanged [1] [1] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]] (some [group 10 [farId 1, group 11 [group 361 [ie 373 [1], ie 365 []]]]])
  broken := wished .headerRuleChanged [1] [1] [pdr 1 9 [fromSide 0] [farId 1], far 1 2 [group 4 [towards 1, group 361 [ie 373 [1], ie 364 [97], ie 365 [1], group 363 [ie 372 [1], ie 367 [100], ie 368 [2], ie 369 [101], ie 370 [98], ie 371 [1], ie 366 [1]], group 363 [ie 372 [2], ie 367 [100]], group 362 [ie 366 [1], ie 296 [99], ie 297 [5], ie 380 [1], ie 335 [0, 0, 0, 0, 7]]]]]] (some [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerRulesMayBeUpdated.watch : Watch headerRulesMayBeUpdated where read := observe (goalsSeen [.headerRuleChanged, .headerRuleAdded])

/-! ## 5.41.2, 5.41.3 What the UPF does -/

/-- What the rule below is about, and when. -/
def headersAreHandledInOrder.table : List (RuleDeed × List Circumstance) := [(.keepsTheActionOrder, [.severalHeaderActions]), (.prefersTheDataGiven, [.referenceAndData]), (.reportsHeaderActions, [.headerEventsWanted])]
/-- The UPF applies the actions on payload headers in the order detect, remove, replace, insert; the data given with a reference prevail over what is configured for it; and it reports the actions to the notification URI when a Header Handling Reporting Control Info is there. -/
abbrev headersAreHandledInOrder : Rule (Handling [.keepsTheActionOrder, .prefersTheDataGiven, .reportsHeaderActions]) where
  sources := [⟨"29.244", "5.41.2"⟩, ⟨"29.244", "5.41.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due headersAreHandledInOrder.table = true
  demands x := x.done = true
  respected := ⟨.keepsTheActionOrder, [.severalHeaderActions], true⟩
  broken := ⟨.reportsHeaderActions, [.headerEventsWanted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headersAreHandledInOrder.watch : Watch headersAreHandledInOrder where read := observe (handlings [.keepsTheActionOrder, .prefersTheDataGiven, .reportsHeaderActions])

/-- By its local configuration, the UPF may report the actions not yet reported when the N4 session is released. -/
abbrev lastHeaderActionsMayBeReported : Rule (Handling [.reportsTheLastHeaderActions]) where
  sources := [⟨"29.244", "5.41.3"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := .sessionReleased ∈ x.known
  demands x := x.done = true
  respected := ⟨.reportsTheLastHeaderActions, [.sessionReleased], true⟩
  broken := ⟨.reportsTheLastHeaderActions, [.sessionReleased], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastHeaderActionsMayBeReported.watch : Watch lastHeaderActionsMayBeReported where read := observe (handlings [.reportsTheLastHeaderActions])

end FiveG.Pfcp
