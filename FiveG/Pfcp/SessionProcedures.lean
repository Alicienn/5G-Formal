import FiveG.Pfcp.Association

/-! The PFCP procedures of a session: what the CP function asks for, what the UP function stores and answers, and what it reports (29.244 5.6, 6.3). Which procedure serves what, which way the messages go, and what the causes mean is in `NodeExchanges.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## What the CP function sends -/

/-- A PFCP Session Establishment Request. `seid`: the one of its CP F-SEID. `inUse`: the CP function already has a PFCP session with it. `created`: the kinds of the rules to create. `startTime`: it has a Recovery Time Stamp.
From: 29.244 6.3.2.2 -/
structure EstablishmentSent where
  seid : Option Nat
  inUse : Bool := false
  created : List Nat
  startTime : Bool := false
deriving DecidableEq
def establishmentsSent (s : PfcpStep) : List EstablishmentSent := match s.happens with
  | .passes m _ => if !m.message.is .sessionEstablishmentRequest then [] else
    let l := m.message.all
    [⟨m.message.fseid, m.message.fseid.any fun x => (s.before.contentOf m.source x).isSome, typesIn (l.filter fun e => ruleKinds.any fun k => k.create == e.1 && k.ruleIdType.isSome), (l.first 96).isSome⟩]
  | _ => []

/--  -/
abbrev newSessionHasItsSeidAndRules : Rule EstablishmentSent where
  sources := [⟨"29.244", "6.3.2.1"⟩, ⟨"29.244", "6.3.2.2"⟩, ⟨"29.244", "5.6.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies _ := True
  demands x := x.seid.isSome = true ∧ x.inUse = false ∧ x.created ≠ []
  respected := ⟨some 7, false, [1, 3], false⟩
  broken := ⟨some 7, true, [1, 3], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSessionHasItsSeidAndRules.watch : Watch newSessionHasItsSeidAndRules where read := observe establishmentsSent

/-- The CP function may include its current Recovery Time Stamp in a PFCP Session Establishment Request. -/
abbrev startTimeMayBeInAnEstablishment : Rule EstablishmentSent where
  sources := [⟨"29.244", "6.3.2.2"⟩]
  strength := .may
  actors := ["CP function"]
  applies _ := True
  demands x := x.startTime = true
  respected := ⟨some 7, false, [1, 3], true⟩
  broken := ⟨some 7, false, [1, 3], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startTimeMayBeInAnEstablishment.watch : Watch startTimeMayBeInAnEstablishment where read := observe establishmentsSent

/-- A PFCP Session Modification Request. `before`: the rules that the CP function had provisioned for the session. `elements`: those of the request. `wanted`: the rules that it wants the session to have, when known.
From: 29.244 6.3.3.2, 29.244 5.6.3 -/
structure ModificationSent where
  before : List SessionRule
  elements : Elements
  wanted : Option (List SessionRule) := none
deriving DecidableEq
def modificationsSent (s : PfcpStep) : List ModificationSent := match s.happens with
  | .passes m _ => if !m.message.is .sessionModificationRequest then [] else match s.before.contentFor m with
    | some c => [⟨c.rules, m.message.all, (s.before.node m.source).wantedRules.map fun l => rulesBy (·.create) (elementsOf l.flatten)⟩]
    | none => []
  | _ => []
/-- The kind and the ID of each rule that these elements create, update or remove: one entry for each time. -/
def rulesNamed (l : Elements) : List (Nat × Nat) := (rulesBy (·.create) l ++ rulesBy (·.update) l ++ rulesBy (·.remove) l).map fun r => (r.kind, r.id)
def twice {α : Type} [BEq α] : List α → Bool
  | [] => false
  | a :: l => l.contains a || twice l
/-- The element changes something in a rule that has these elements: the content of all elements of its type is another one, and one with a null length removes something. A name to deactivate is an active one, a name to activate is not. Within the Update Forwarding Parameters and the Update Duplicating Parameters, which are not empty, each element changes something, except the PFCPSMReq-Flags, which are a request. -/
def changesSomething (old new : Elements) (e : Nat × Octets) : Bool :=
  let differs (a b : Elements) (t : Nat) := if (b.contents t).all (·.isEmpty) then !(a.contents t).isEmpty else a.contents t != b.contents t
  let inside (t : Nat) := let had := elementsOf ((old.first t).getD []); let l := elementsOf e.2; !l.isEmpty && l.all fun x => x.1 == 49 || differs had l x.1
  if e.1 == 11 then inside 4 else if e.1 == 105 then (if e.2.isEmpty then (old.first 5).isSome else (old.contents 5).length > 1 || inside 5)
  else if e.1 == 106 then !(old.contents 106).contains e.2 else if e.1 == 107 then (old.contents 106).contains e.2 else differs old new e.1

/--  -/
abbrev modificationBringsWhatIsWanted : Rule ModificationSent where
  sources := [⟨"29.244", "5.6.3"⟩, ⟨"29.244", "6.3.3.2"⟩, ⟨"29.244", "7.5.4.2"⟩, ⟨"29.244", "5.2.2.2.1"⟩, ⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.4.3"⟩, ⟨"29.244", "7.5.4.4"⟩, ⟨"29.244", "7.5.4.5"⟩, ⟨"29.244", "7.5.4.11"⟩, ⟨"29.244", "7.5.4.13"⟩, ⟨"29.244", "7.5.4.16"⟩, ⟨"29.244", "7.5.4.20"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.wanted.isSome = true
  demands x := ∃ w ∈ x.wanted, sameRules (rulesAfter x.before x.elements) w = true
  respected := ⟨[⟨1, 1, [(29, [0, 0, 0, 9]), (81, [0, 0, 0, 1])]⟩], [(9, ie 56 [0, 1] ++ ie 81 [])], some [⟨1, 1, [(29, [0, 0, 0, 9])]⟩]⟩
  broken := ⟨[⟨1, 1, [(29, [0, 0, 0, 9]), (81, [0, 0, 0, 1])]⟩], [(9, ie 56 [0, 1])], some [⟨1, 1, [(29, [0, 0, 0, 9])]⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationBringsWhatIsWanted.watch : Watch modificationBringsWhatIsWanted where read := observe modificationsSent

/-- In an updated rule there is only what is changed, added or deleted compared with what was provisioned before. -/
abbrev updatesHaveOnlyChanges : Rule ModificationSent where
  sources := [⟨"29.244", "5.6.3"⟩, ⟨"29.244", "6.3.3.2"⟩, ⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.4.2"⟩, ⟨"29.244", "7.5.4.3"⟩, ⟨"29.244", "7.5.4.4"⟩, ⟨"29.244", "7.5.4.5"⟩, ⟨"29.244", "7.5.4.11"⟩, ⟨"29.244", "7.5.4.13"⟩, ⟨"29.244", "7.5.4.16"⟩, ⟨"29.244", "7.5.4.20"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := ∃ u ∈ rulesBy (·.update) x.elements, ∃ r ∈ x.before, r.kind = u.kind ∧ r.id = u.id
  demands x := ∀ u ∈ rulesBy (·.update) x.elements, ∀ r ∈ x.before, r.kind = u.kind ∧ r.id = u.id → u.elements.all (changesSomething r.elements u.elements) = true
  respected := ⟨[⟨3, 1, [(44, [12, 0]), (88, [1])]⟩], [(10, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0])], none⟩
  broken := ⟨[⟨3, 1, [(44, [12, 0]), (88, [1])]⟩], [(10, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0] ++ ie 88 [1])], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesHaveOnlyChanges.watch : Watch updatesHaveOnlyChanges where read := observe modificationsSent

/--  -/
abbrev oneChangeForEachRule : Rule ModificationSent where
  sources := [⟨"29.244", "6.3.3.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := rulesNamed x.elements ≠ []
  demands x := twice (rulesNamed x.elements) = false
  respected := ⟨[⟨3, 1, [(44, [12, 0])]⟩], [(10, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0])], none⟩
  broken := ⟨[⟨3, 1, [(44, [12, 0])]⟩], [(10, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0]), (16, ie 108 [0, 0, 0, 1])], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneChangeForEachRule.watch : Watch oneChangeForEachRule where read := observe modificationsSent

/-! ## What the two functions store -/

/-- What a node has for a PFCP session once the request about it was answered. `side`: which function the node is. `elements`: those of the request. `accepted`: the cause was "success", or, for a deletion, another acceptance; otherwise it was a rejection. `before`: the rules of the session before the request, `none` when there was none. `held`: those that the node has now, `none` when it has no such session.
From: 29.244 6.3.2.3, 29.244 6.3.3.2, 29.244 6.3.3.3, 29.244 6.3.4.3 -/
structure RulesHeld where
  side : Side
  request : MessageKind
  elements : Elements := []
  accepted : Bool
  before : Option (List SessionRule)
  held : Option (List SessionRule)
deriving DecidableEq
def rulesHeld (s : PfcpStep) : List RulesHeld := match s.happens with
  | .acts n (.holdsRules h) =>
    let me := s.before.node n
    let held := h.map fun l => rulesBy (·.create) (elementsOf l.flatten)
    let of (side : Side) (q r : Travelling) : List RulesHeld :=
      let kind := q.message.kind?.getD .heartbeatRequest; let deletes := q.message.is .sessionDeletionRequest
      let content := if q.message.is .sessionEstablishmentRequest then none else s.before.contentFor q
      let accepted := if deletes then r.message.accepts else r.message.cause == some 1
      let known := q.message.is .sessionEstablishmentRequest || content.isSome || deletes && accepted
      if known && (accepted || r.message.cause.any (64 ≤ ·)) then
        [⟨side, kind, q.message.all, accepted, if accepted then content.map (·.previous) else content.map (·.rules), held⟩] else []
    match me.lastReceived, me.lastSent with
    | some a, some b =>
      if a.message.responseKind.any b.message.is && a.message.sequenceNumber == b.message.sequenceNumber && s.before.side n a.source == some .up then of .up a b
      else if b.message.responseKind.any a.message.is && a.message.sequenceNumber == b.message.sequenceNumber && s.before.side n b.target == some .cp then of .cp b a else []
    | _, _ => []
  | _ => []

/-- When it accepts all the rules of a request, the UP function stores and applies them. A new session has the rules received. In an existing one, it adds, updates and removes what the request says: a rule removed goes, and its Rule ID goes from the PDRs that referred to it; an IE with a null length removes all those of its type; everything that is neither modified nor removed stays as it was. With a Traffic Endpoint that is removed go the PDRs that refer to it, and one that is updated holds for all of them. -/
abbrev requestedRulesAreStored : Rule RulesHeld where
  sources := [⟨"29.244", "5.6.3"⟩, ⟨"29.244", "6.3.2.1"⟩, ⟨"29.244", "6.3.2.3"⟩, ⟨"29.244", "6.3.3.3"⟩, ⟨"29.244", "5.2.1A.2"⟩, ⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.4.2"⟩, ⟨"29.244", "7.5.4.3"⟩, ⟨"29.244", "7.5.4.4"⟩, ⟨"29.244", "7.5.4.5"⟩, ⟨"29.244", "7.5.4.13"⟩, ⟨"29.244", "7.5.4.20"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.side = .up ∧ x.accepted = true ∧ x.request ∈ [.sessionEstablishmentRequest, .sessionModificationRequest]
  demands x := ∃ h ∈ x.held, sameRules h (rulesAfter (x.before.getD []) x.elements) = true
  respected := ⟨.up, .sessionModificationRequest, [(17, ie 81 [0, 0, 0, 1])], true, some [⟨1, 1, [(29, [0, 0, 0, 9]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2])]⟩], some [⟨1, 1, [(29, [0, 0, 0, 9])]⟩]⟩
  broken := ⟨.up, .sessionModificationRequest, [(17, ie 81 [0, 0, 0, 1])], true, some [⟨1, 1, [(29, [0, 0, 0, 9]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [2])]⟩], some [⟨1, 1, [(29, [0, 0, 0, 9]), (81, [0, 0, 0, 1])]⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedRulesAreStored.watch : Watch requestedRulesAreStored where read := observe rulesHeld

/-- When it rejects a request, the UP function discards all that it brought: it creates no context for a session that was to be established, and continues with an existing one as if the modification request had not been received. -/
abbrev refusedRequestChangesNothing : Rule RulesHeld where
  sources := [⟨"29.244", "6.3.2.3"⟩, ⟨"29.244", "6.3.3.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.side = .up ∧ x.accepted = false ∧ x.request ∈ [.sessionEstablishmentRequest, .sessionModificationRequest]
  demands x := x.held.isSome = x.before.isSome ∧ ∀ b ∈ x.before, ∀ h ∈ x.held, sameRules h b = true
  respected := ⟨.up, .sessionEstablishmentRequest, [(3, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0])], false, none, none⟩
  broken := ⟨.up, .sessionEstablishmentRequest, [(3, ie 108 [0, 0, 0, 1] ++ ie 44 [2, 0])], false, none, some [⟨3, 1, [(44, [2, 0])]⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedRequestChangesNothing.watch : Watch refusedRequestChangesNothing where read := observe rulesHeld

/--  -/
abbrev deletionLeavesNothing : Rule RulesHeld where
  sources := [⟨"29.244", "6.3.4.1"⟩, ⟨"29.244", "6.3.4.3"⟩, ⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.side = .up ∧ x.accepted = true ∧ x.request = .sessionDeletionRequest
  demands x := x.held = none
  respected := ⟨.up, .sessionDeletionRequest, [], true, none, none⟩
  broken := ⟨.up, .sessionDeletionRequest, [], true, none, some [⟨3, 1, [(44, [2, 0])]⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletionLeavesNothing.watch : Watch deletionLeavesNothing where read := observe rulesHeld

/-- The rules that a request removes, by kind and ID. -/
def rulesRemoved (l : Elements) : List (RuleKind × Nat) := l.flatMap fun e => match ruleKinds.find? (·.remove == e.1) with | some k => [(k, (ruleOf k e.2).id)] | none => []

/-- When a rule is deleted, the CP function also removes the reference to it in its own PDRs. -/
abbrev cpRemovesTheReferences : Rule RulesHeld where
  sources := [⟨"29.244", "6.3.3.2"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.side = .cp ∧ x.accepted = true ∧ x.request = .sessionModificationRequest ∧ rulesRemoved x.elements ≠ []
  demands x := ∀ h ∈ x.held, ∀ r ∈ h, (rulesRemoved x.elements).all (fun (k, id) => !r.refersTo k id) = true
  respected := ⟨.cp, .sessionModificationRequest, [(17, ie 81 [0, 0, 0, 1])], true, none, some [⟨1, 1, [(29, [0, 0, 0, 9])]⟩]⟩
  broken := ⟨.cp, .sessionModificationRequest, [(17, ie 81 [0, 0, 0, 1])], true, none, some [⟨1, 1, [(29, [0, 0, 0, 9]), (81, [0, 0, 0, 1])]⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpRemovesTheReferences.watch : Watch cpRemovesTheReferences where read := observe rulesHeld

/-! ## What the UP function answers -/

/-- The answer to a request to establish or modify a PFCP session. `failed`: the first rule that the UP function could not store or apply, as Rule ID Type and Rule ID. `unknownRule`: the request updates or removes a rule that the session does not have. `partialAnnounced`: the CP function announced the PSUCC feature. `possible`: the UP function supports it and could accept the request in part.
`cause`: the one of the response; `failedRule`: its Failed Rule ID; `offending`: it has an Offending IE.
From: 29.244 6.3.2.3, 29.244 6.3.3.3 -/
structure SessionAnswer where
  request : MessageKind
  failed : Option (Nat × Nat) := none
  unknownRule : Bool := false
  partialAnnounced : Option Bool := none
  possible : Bool := false
  cause : Nat
  failedRule : Option (Nat × Nat) := none
  offending : Bool := false
deriving DecidableEq
/-- The Rule ID Type, in the low five bits of the first octet, and the Rule ID. -/
def readFailedRule (o : Octets) : Nat × Nat := ((o.getD 0 0).toNat % 32, number (o.drop 1))
def namesUnknownRule (rules : List SessionRule) (l : Elements) : Bool := (rulesBy (·.update) l ++ rulesBy (·.remove) l).any fun u => !rules.any fun r => r.kind == u.kind && r.id == u.id
def sessionAnswers (s : PfcpStep) : List SessionAnswer := match s.happens with
  | .passes r (some q) => match q.message.kind?, r.message.cause with
    | some k, some c => if k != .sessionEstablishmentRequest && k != .sessionModificationRequest then [] else
      let up := s.before.node r.source
      [{ request := k, failed := up.failedRule, cause := c, possible := up.couldAcceptPart
         unknownRule := k == .sessionModificationRequest && (s.before.contentFor q).any fun x => namesUnknownRule x.rules q.message.all
         partialAnnounced := s.before.cpAnnounces q.source q.target .partialSuccess
         failedRule := (r.message.element 114).map readFailedRule, offending := (r.message.element 40).isSome }]
    | _, _ => []
  | _ => []
/-- The cause is a rejection. -/
def SessionAnswer.refused (x : SessionAnswer) : Bool := 64 ≤ x.cause

/-- When at least one rule of an establishment could not be stored or applied, the UP function accepts the request partially, or rejects it with a suitable cause and the Rule ID of the rule that caused the first error. -/
abbrev failedEstablishmentNamesTheRule : Rule SessionAnswer where
  sources := [⟨"29.244", "6.3.2.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.request = .sessionEstablishmentRequest ∧ x.failed.isSome = true
  demands x := x.cause = 3 ∨ x.refused = true ∧ x.failedRule = x.failed
  respected := { request := .sessionEstablishmentRequest, failed := some (0, 2), partialAnnounced := some false, cause := 73, failedRule := some (0, 2) }
  broken := { request := .sessionEstablishmentRequest, failed := some (0, 2), partialAnnounced := some false, cause := 73 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedEstablishmentNamesTheRule.watch : Watch failedEstablishmentNamesTheRule where read := observe sessionAnswers

/-- When it could not do a part of a modification, the UP function accepts the request partially, or rejects it with a suitable cause and additional information, for example the Rule ID of the rule that caused the first error. -/
abbrev failedModificationIsExplained : Rule SessionAnswer where
  sources := [⟨"29.244", "6.3.3.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.request = .sessionModificationRequest ∧ x.failed.isSome = true
  demands x := x.cause = 3 ∨ x.refused = true ∧ (x.failedRule = x.failed ∨ x.failedRule = none ∧ x.offending = true)
  respected := { request := .sessionModificationRequest, failed := some (1, 4), partialAnnounced := some false, cause := 73, failedRule := some (1, 4) }
  broken := { request := .sessionModificationRequest, failed := some (1, 4), partialAnnounced := some false, cause := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedModificationIsExplained.watch : Watch failedModificationIsExplained where read := observe sessionAnswers

/-- The UP function accepts a request partially only if the CP function had announced the PSUCC feature. -/
abbrev partialAcceptanceNeedsTheFeature : Rule SessionAnswer where
  sources := [⟨"29.244", "6.3.2.3"⟩, ⟨"29.244", "6.3.3.3"⟩, ⟨"29.244", "5.2.9"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.partialAnnounced.isSome = true
  demands x := x.cause = 3 → x.partialAnnounced = some true
  respected := { request := .sessionEstablishmentRequest, partialAnnounced := some true, cause := 3 }
  broken := { request := .sessionEstablishmentRequest, partialAnnounced := some false, cause := 3 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialAcceptanceNeedsTheFeature.watch : Watch partialAcceptanceNeedsTheFeature where read := observe sessionAnswers

/-- When a rule of an establishment or modification fails, both functions support partial success, and it is possible, the UP function accepts the request partially. A modification of a rule that is not there is refused. -/
abbrev requestShouldBeAcceptedInPart : Rule SessionAnswer where
  sources := [⟨"29.244", "5.2.9"⟩, ⟨"29.244", "6.3.2.3"⟩, ⟨"29.244", "6.3.3.3"⟩]
  strength := .should
  actors := ["UP function"]
  applies x := x.request ∈ [.sessionEstablishmentRequest, .sessionModificationRequest] ∧ x.failed.isSome = true ∧ x.partialAnnounced = some true ∧ x.possible = true ∧ x.unknownRule = false
  demands x := x.cause = 3
  respected := { request := .sessionEstablishmentRequest, failed := some (0, 2), partialAnnounced := some true, possible := true, cause := 3 }
  broken := { request := .sessionEstablishmentRequest, failed := some (0, 2), partialAnnounced := some true, possible := true, cause := 73, failedRule := some (0, 2) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestShouldBeAcceptedInPart.watch : Watch requestShouldBeAcceptedInPart where read := observe sessionAnswers

/-- The UP function rejects a modification that updates or removes a rule that it does not have. -/
abbrev unknownRuleIsRefused : Rule SessionAnswer where
  sources := [⟨"29.244", "6.3.3.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.request = .sessionModificationRequest ∧ x.unknownRule = true
  demands x := x.refused = true
  respected := { request := .sessionModificationRequest, unknownRule := true, cause := 73, failedRule := some (1, 4) }
  broken := { request := .sessionModificationRequest, unknownRule := true, cause := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownRuleIsRefused.watch : Watch unknownRuleIsRefused where read := observe sessionAnswers

/-- The response that accepts the deletion of a PFCP session. `pending`: the UP function has usage reports for it that were not sent. `reported`: the response has a Usage Report.
From: 29.244 6.3.4.3 -/
structure DeletionAnswer where
  pending : Bool
  reported : Bool
deriving DecidableEq
def deletionAnswers (s : PfcpStep) : List DeletionAnswer := match s.happens with
  | .passes r (some q) => if !(r.message.is .sessionDeletionResponse && r.message.accepts) then [] else
    ((q.message.seid.bind ((s.before.node r.source).sessionWith r.target .up)).toList).map fun y => ⟨y.usageLeft, (r.message.element 79).isSome⟩
  | _ => []

/-- The PFCP Session Deletion Response includes the Usage Reports that are pending. -/
abbrev pendingUsageComesWithTheDeletion : Rule DeletionAnswer where
  sources := [⟨"29.244", "6.3.4.3"⟩, ⟨"29.244", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.pending = true
  demands x := x.reported = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingUsageComesWithTheDeletion.watch : Watch pendingUsageComesWithTheDeletion where read := observe deletionAnswers

/-- Whether the F-SEIDs of a PFCP session that was released are released too.
From: 29.244 5.6.2
Differs: FiveG.Gtpu.MarkerAtMme, about End Markers -/
structure SeidAfterwards where
  released : Bool
deriving DecidableEq
def seidsAfterwards (s : PfcpStep) : List SeidAfterwards := match s.happens with
  | .acts _ (.releasesSeid b) => [⟨b⟩]
  | _ => []

/-- An F-SEID is released after the PFCP session is released. -/
abbrev seidIsReleasedWithTheSession : Rule SeidAfterwards where
  sources := [⟨"29.244", "5.6.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.released = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seidIsReleasedWithTheSession.watch : Watch seidIsReleasedWithTheSession where read := observe seidsAfterwards

/-! ## Reports -/

/-- Something that a UP function has to report for a PFCP session. `sent`: a PFCP Session Report Request for this session came whose Report Type has the bit of the reason. `reports`: the contents of its reports of this kind. `content`: what the report has to have, `[]` when that is not said.
From: 29.244 6.3.5.2, 29.244 5.10, 29.244 5.11.2, 29.244 5.11.3 -/
structure ReportOwed where
  reason : ReportReason
  content : Octets := []
  sent : Bool
  reports : List Octets := []
deriving DecidableEq
def reportsOwed (s : PfcpStep) : List ReportOwed := match s.happens with
  | .passes m _ => if !m.message.is .sessionReportRequest then [] else
    let l := m.message.all
    (s.before.node m.source).owed.filterMap fun (r, seid, o) =>
      if m.message.seid == some seid && l.bit 39 r.place.1 then some ⟨r, o, true, (r.place.2.map l.contents).getD []⟩ else none
  | .acts n .settled => (s.before.node n).owed.map fun (r, _, o) => ⟨r, o, false, []⟩
  | _ => []
/-- A usage report whose trigger is the user plane inactivity: UPINT, bit 6 of the third octet. -/
def saysInactivity (report : Octets) : Bool := ((elementsOf report).first 63).any fun o => bitOf o 3 6
/-- The report has what it has to have: for an error indication, the remote F-TEID; for the inactivity of PDRs, its trigger. -/
def ReportOwed.complete (x : ReportOwed) : Bool := match x.reason with
  | .inactivity => true
  | .errorIndication => x.reports.any fun o => x.content.isEmpty || ((elementsOf o).contents 21).contains x.content
  | .pdrInactivity => x.reports.any saysInactivity
  | _ => if x.content.isEmpty then !x.reports.isEmpty else x.reports.contains x.content

/-- What the UP function has to report for a PFCP session, it sends in a PFCP Session Report Request for this session, which includes the information. For an Error Indication received, it is an Error Indication Report with the remote F-TEID signalled in it; for a session without user plane traffic, a User Plane Inactivity Report; for PDRs without traffic, a usage report that says so. -/
abbrev whatIsRelatedToASessionIsReported : Rule ReportOwed where
  sources := [⟨"29.244", "6.3.5.1"⟩, ⟨"29.244", "6.3.5.2"⟩, ⟨"29.244", "5.10"⟩, ⟨"29.244", "5.11.2"⟩, ⟨"29.244", "5.11.3"⟩, ⟨"29.244", "5.2.2.1"⟩, ⟨"29.244", "5.2.2.3.1"⟩, ⟨"29.244", "5.2.8.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.sent = true ∧ x.complete = true
  respected := { reason := .errorIndication, content := [1, 0, 0, 0, 9, 10, 0, 0, 7], sent := true, reports := [ie 21 [1, 0, 0, 0, 9, 10, 0, 0, 7]] }
  broken := { reason := .errorIndication, content := [1, 0, 0, 0, 9, 10, 0, 0, 7], sent := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def whatIsRelatedToASessionIsReported.watch : Watch whatIsRelatedToASessionIsReported where read := observe reportsOwed

/-- A PFCP Session Report Request, or what the CP function makes of it. `cpSupports`, `upSupports`: that function announced the EPFAR feature. `flag`: PSDBU is 1. `kept`: whether the CP function considers that the session still exists in the UP function.
From: 29.244 6.3.5.2, 29.244 6.3.5.3 -/
structure DeletionTold where
  cpSupports : Bool
  upSupports : Bool
  flag : Bool
  kept : Option Bool := none
deriving DecidableEq
def deletionsTold (s : PfcpStep) : List DeletionTold :=
  let of (m : Travelling) (kept : Option Bool) : List DeletionTold := if !m.message.is .sessionReportRequest then [] else
    match s.before.cpAnnounces m.source m.target .enhancedRelease, s.before.upAnnounces m.source m.target .enhancedRelease with
    | some c, some u => [⟨c, u, m.message.all.bit 161 1, kept⟩]
    | _, _ => []
  match s.happens with
  | .passes m _ => of m none
  | .acts n (.did .keepsSession b) => ((s.before.node n).lastReceived.map (of · (some b))).getD []
  | _ => []

/-- A PFCP Session Report Request with PSDBU at 1. `cpSupports`, `upSupports`: that function announced the EPFAR feature. `asked`: the CP function had sent a PFCP Session Deletion Request for this session before; `none` when it is not known.
From: 29.244 6.3.5.2, 29.244 7.5.8.1
Differs: FiveG.Pfcp.DeletionTold, which is any report and what the CP function makes of it -/
structure DeletionByUp where
  cpSupports : Bool
  upSupports : Bool
  asked : Option Bool := some false
deriving DecidableEq
/-- The deletions that CP functions asked for. `sessions`: by the CP function and its SEID, until this SEID comes in another PFCP Session Establishment Request. `unplaced`: by the CP function and the UP function, when the request is for a session that the course does not show.
From: 29.244 7.5.6 -/
structure DeletionsAsked where
  sessions : Std.TreeMap Nat Unit := ∅
  unplaced : Std.TreeMap Nat Unit := ∅
def DeletionsAsked.after (d : DeletionsAsked) (s : PfcpStep) : DeletionsAsked := match s.happens with
  | .passes m _ =>
    if m.message.is .sessionDeletionRequest then
      let listed := m.message.seid.bind fun seid => ((s.before.node m.source).sessionWith m.target .up seid).or ((s.before.node m.target).sessionWith m.source .up seid)
      match ((s.before.contentFor m).map (·.cpSeid)).or (listed.map (·.cpSeid)) with
      | some seid => { d with sessions := d.sessions.insert (contentKey m.source seid) () }
      | none => { d with unplaced := d.unplaced.insert (oneWay m.source m.target) () }
    else if m.message.is .sessionEstablishmentRequest then match m.message.fseid with
      | some seid => { d with sessions := d.sessions.erase (contentKey m.source seid) }
      | none => d
    else d
  | _ => d
/-- Whether this CP function had asked this UP function to delete the session with this SEID of its own; `none` when it asked for the deletion of a session that the course does not show, since it may be this one. -/
def DeletionsAsked.has (d : DeletionsAsked) (cp up : String) (seid : Nat) : Option Bool :=
  if (d.sessions.get? (contentKey cp seid)).isSome then some true else if (d.unplaced.get? (oneWay cp up)).isSome then none else some false
def DeletionsAsked.told (d : DeletionsAsked) (s : PfcpStep) : List DeletionByUp := match s.happens with
  | .passes m _ => if !m.message.is .sessionReportRequest || !m.message.all.bit 161 1 then [] else
    match s.before.cpAnnounces m.source m.target .enhancedRelease, s.before.upAnnounces m.source m.target .enhancedRelease with
    | some c, some u => [⟨c, u, m.message.seid.bind (d.has m.target m.source)⟩]
    | _, _ => []
  | _ => []
/-- The reports with PSDBU of a course, with what was asked before each. -/
def deletionsByUp (es : List Event) : List (Nat × DeletionByUp) :=
  ((pfcpSteps es).foldl (fun (d, out) s => (d.after s, (d.told s).map (s.number, ·) :: out)) (({} : DeletionsAsked), [])).2.reverse.flatten

/-- The UP function sets PSDBU on its own, to say that it is deleting the PFCP session, only if both functions support the Enhanced PFCP Association Release. After a PFCP Session Deletion Request it sets this flag in its last report with or without the feature, so that such a report is not judged here. -/
abbrev deletionByUpNeedsTheFeature : Rule DeletionByUp where
  sources := [⟨"29.244", "6.3.5.2"⟩, ⟨"29.244", "5.18.1"⟩, ⟨"29.244", "7.5.8.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.asked = some false
  demands x := x.cpSupports = true ∧ x.upSupports = true
  respected := ⟨true, true, some false⟩
  broken := ⟨false, true, some false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletionByUpNeedsTheFeature.watch : Watch deletionByUpNeedsTheFeature where read := deletionsByUp

/-- When both functions support the Enhanced PFCP Association Release, the UP function may say with PSDBU, in a PFCP Session Report Request, that it is deleting the PFCP session. -/
abbrev upMayDeleteASession : Rule DeletionTold where
  sources := [⟨"29.244", "6.3.5.2"⟩, ⟨"29.244", "7.5.8.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies x := x.kept = none ∧ x.cpSupports = true ∧ x.upSupports = true
  demands x := x.flag = true
  respected := ⟨true, true, true, none⟩
  broken := ⟨true, true, false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upMayDeleteASession.watch : Watch upMayDeleteASession where read := observe deletionsTold

/-- When both functions support the Enhanced PFCP Association Release, a CP function that receives PSDBU considers that the PFCP session is deleted in the UP function. -/
abbrev sessionDeletedByUpIsGone : Rule DeletionTold where
  sources := [⟨"29.244", "6.3.5.3"⟩, ⟨"29.244", "5.18.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.kept.isSome = true ∧ x.flag = true ∧ x.cpSupports = true ∧ x.upSupports = true
  demands x := x.kept = some false
  respected := ⟨true, true, true, some false⟩
  broken := ⟨true, true, true, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionDeletedByUpIsGone.watch : Watch sessionDeletedByUpIsGone where read := observe deletionsTold

end FiveG.Pfcp
