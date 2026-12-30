import FiveG.Pfcp.Association

/-! The end of a PFCP association: the UP function asks for it, usage reports are collected, the CP function releases it (29.244 6.2.7, 6.2.8). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## The UP function asks for the release -/

/-- An Association Update Request of a UP function. `asksForRelease`: it requests the release of the association. `gracefulPeriod`: it gives a Graceful Release Period.
From: 29.244 6.2.7.3.1 -/
structure ReleaseWished where
  asksForRelease : Bool
  gracefulPeriod : Bool
deriving DecidableEq
def releasesWished (s : PfcpStep) : List ReleaseWished := match s.happens with
  | .passes m _ => if m.message.is .associationUpdateRequest && s.before.side m.source m.target == some .up then [⟨m.message.all.bit 111 1, (m.message.element 112).isSome⟩] else []
  | _ => []

/-- The UP function may request the CP function to release the association. -/
abbrev upMayAskForTheRelease : Rule ReleaseWished where
  sources := [⟨"29.244", "6.2.7.3.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies _ := True
  demands x := x.asksForRelease = true
  respected := ⟨true, true⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upMayAskForTheRelease.watch : Watch upMayAskForTheRelease where read := observe releasesWished

/-- It may give a Graceful Release Period with this request. -/
abbrev releaseMayBeGraceful : Rule ReleaseWished where
  sources := [⟨"29.244", "6.2.7.3.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies x := x.asksForRelease = true
  demands x := x.gracefulPeriod = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseMayBeGraceful.watch : Watch releaseMayBeGraceful where read := observe releasesWished

/-- An association that is about to be released, and whether the UP function considers it as set up. `releaseRequested`: it has received an Association Release Request. `expired`: the Graceful Release Period, or the configurable timer after the URSS flag, has expired. `held`: it considers the association set up and holds what belongs to it.
From: 29.244 6.2.7.3.1, 29.244 6.2.8.3 -/
structure AssociationKept where
  updateAnswered : Bool
  releaseRequested : Bool
  expired : Bool := false
  held : Bool
deriving DecidableEq
/-- The UP function has received a release request from the peer, and it is the last message that it received. -/
def releaseReceived (s : PfcpNet) (n p : String) : Bool := (s.node n).lastReceived.any fun q => q.source == p && q.message.is .associationReleaseRequest
def updateWaits (s : PfcpNet) (n p : String) : Bool := s.waiting.toList.any fun (_, _, q) => q.source == n && q.target == p && q.message.is .associationUpdateRequest
def associationsKept (s : PfcpStep) : List AssociationKept := match s.happens with
  | .acts n (.associationHeld p b) =>
    if s.before.side n p != some .up then [] else
    if releaseReceived s.before n p then [⟨!updateWaits s.before n p, true, (s.before.release n p).any (·.expired), b⟩]
    else match s.before.release n p with
      | some r => if r.asked then [⟨!updateWaits s.before n p, false, r.expired, b⟩] else []
      | none => []
  | _ => []

/-- After the response to its request, the UP function considers the association set up until it receives an Association Release Request, or the period or the timer expires. -/
abbrev associationStaysUntilTheRelease : Rule AssociationKept where
  sources := [⟨"29.244", "6.2.7.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.updateAnswered = true ∧ x.releaseRequested = false ∧ x.expired = false
  demands x := x.held = true
  respected := ⟨true, false, false, true⟩
  broken := ⟨true, false, false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associationStaysUntilTheRelease.watch : Watch associationStaysUntilTheRelease where read := observe associationsKept

/-- When it receives an Association Release Request, the UP function deletes the association and all related information. -/
abbrev releaseDeletesTheAssociation : Rule AssociationKept where
  sources := [⟨"29.244", "6.2.8.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.releaseRequested = true
  demands x := x.held = false
  respected := ⟨true, true, false, false⟩
  broken := ⟨true, true, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseDeletesTheAssociation.watch : Watch releaseDeletesTheAssociation where read := observe associationsKept

/-- A UP function that asked for the release with a Graceful Release Period or the URSS flag. `expired`: the period, or the configurable timer, has expired and no Association Release Request came. `releasesLocally`: it releases the association by itself, as if the request had come.
From: 29.244 6.2.7.3.1 -/
structure LocalRelease where
  expired : Bool
  releasesLocally : Bool
deriving DecidableEq
def localReleases (s : PfcpStep) : List LocalRelease := match s.happens with
  | .acts n (.releasesLocally p b) => (s.before.release n p).toList.filterMap fun r => if r.period.isSome || r.usageSent then some ⟨r.expired, b⟩ else none
  | _ => []

/-- When no Association Release Request came before the period or the timer expired, the UP function may release the association locally. -/
abbrev mayReleaseLocally : Rule LocalRelease where
  sources := [⟨"29.244", "6.2.7.3.1"⟩]
  strength := .may
  actors := ["UP function"]
  applies x := x.expired = true
  demands x := x.releasesLocally = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseLocally.watch : Watch mayReleaseLocally where read := observe localReleases

/-- It does not before that. -/
abbrev noLocalReleaseBefore : Rule LocalRelease where
  sources := [⟨"29.244", "6.2.7.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.expired = false
  demands x := x.releasesLocally = false
  respected := ⟨false, false⟩
  broken := ⟨false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLocalReleaseBefore.watch : Watch noLocalReleaseBefore where read := observe localReleases

/-! ## The usage reports -/

/-- A release prepared with PARPS, both functions supporting the EPFAR feature. `answered`: the Association Update Request with PARPS has its response. `unreported`: the sessions with a non-zero usage report for which the UP function has sent no PFCP Session Report Request since. `reports`: it sends one now. `usageSentNow`: it sends an Association Update Request with URSS at 1 now. `usageSent`: it has done so. `settled`: it has had all the time that it needs.
From: 29.244 6.2.7.2.2, 29.244 6.2.7.3.1 -/
structure FinalUsage where
  preparedBy : Side
  answered : Bool := true
  unreported : List Nat := []
  reports : Bool := false
  usageSentNow : Bool := false
  usageSent : Bool := false
  settled : Bool := false
deriving DecidableEq
def finalUsageOf (s : PfcpNet) (up cp : String) : List FinalUsage :=
  match s.release up cp with
  | some r => if bothReleaseWell s up cp != some true then [] else r.prepared.toList.map fun side =>
      let n := s.node up
      let first := if side = .cp then cp else up
      { preparedBy := side, answered := !updateWaits s first (if side = .cp then up else cp)
        unreported := (n.sessionsWith cp).filterMap fun x => if x.usageLeft && !(n.reported.contains x.id) then some x.id else none, usageSent := r.usageSent }
  | none => []
def finalUsages (s : PfcpStep) : List FinalUsage := match s.happens with
  | .passes m _ => if s.before.side m.source m.target != some .up then [] else
    if m.message.is .sessionReportRequest then (finalUsageOf s.before m.source m.target).map ({ · with reports := true })
    else if m.message.is .associationUpdateRequest && m.message.all.bit 111 2 then (finalUsageOf s.before m.source m.target).map ({ · with usageSentNow := true })
    else []
  | .acts n .settled => s.before.nodes.toList.flatMap fun (_, p) => if s.before.side n p.name == some .up then (finalUsageOf s.before n p.name).map ({ · with settled := true }) else []
  | _ => []

/-- When the CP function has set PARPS, the UP function sends the Association Update Response first and then the reports. -/
abbrev responseComesBeforeTheReports : Rule FinalUsage where
  sources := [⟨"29.244", "6.2.7.2.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.preparedBy = .cp ∧ x.reports = true
  demands x := x.answered = true
  respected := { preparedBy := .cp, unreported := [1], reports := true }
  broken := { preparedBy := .cp, answered := false, unreported := [1], reports := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseComesBeforeTheReports.watch : Watch responseComesBeforeTheReports where read := observe finalUsages

/-- After PARPS, set by either function, the UP function sends PFCP Session Report Requests for the non-zero usage reports: at least one for each PFCP session affected. -/
abbrev finalUsageIsReported : Rule FinalUsage where
  sources := [⟨"29.244", "6.2.7.2.2"⟩, ⟨"29.244", "5.18.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.settled = true
  demands x := x.unreported = []
  respected := { preparedBy := .cp, usageSent := true, settled := true }
  broken := { preparedBy := .cp, unreported := [1], settled := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def finalUsageIsReported.watch : Watch finalUsageIsReported where read := observe finalUsages

/-- Once all these reports have been sent, the UP function sends an Association Update Request with the URSS flag at 1. -/
abbrev endOfReportsIsTold : Rule FinalUsage where
  sources := [⟨"29.244", "6.2.7.3.1"⟩, ⟨"29.244", "5.18.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.settled = true ∧ x.unreported = []
  demands x := x.usageSent = true
  respected := { preparedBy := .cp, usageSent := true, settled := true }
  broken := { preparedBy := .up, settled := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfReportsIsTold.watch : Watch endOfReportsIsTold where read := observe finalUsages

/-- It does not send it before. -/
abbrev endOfReportsIsNotToldBefore : Rule FinalUsage where
  sources := [⟨"29.244", "6.2.7.3.1"⟩, ⟨"29.244", "5.18.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.usageSentNow = true
  demands x := x.unreported = []
  respected := { preparedBy := .up, usageSentNow := true }
  broken := { preparedBy := .up, unreported := [1], usageSentNow := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfReportsIsNotToldBefore.watch : Watch endOfReportsIsNotToldBefore where read := observe finalUsages

/-! ## The CP function releases -/

/-- A CP function that was asked for the release, at the time when it sends the Association Release Request, or when it has had all its time. `usageSent`: the URSS flag was 1, both functions supporting the EPFAR feature. `period`: the Graceful Release Period; `some none`: infinite. `waited`: the time since the request; both in microseconds. `released`: it sends the Association Release Request. `justAnswered`: its message before that one is its successful Association Update Response.
From: 29.244 6.2.7.3.2 -/
structure ReleaseReaction where
  usageSent : Bool := false
  period : Option (Option Nat) := none
  waited : Nat
  released : Bool
  justAnswered : Bool := true
deriving DecidableEq
def releaseReactionOf (s : PfcpNet) (cp up : String) (time : Nat) (released : Bool) : List ReleaseReaction :=
  (s.release cp up).toList.filterMap fun r => if !r.asked then none else some {
    usageSent := r.usageSent && bothReleaseWell s cp up == some true, period := r.period, waited := time - r.since, released := released
    justAnswered := (s.node cp).lastSent.any fun x => x.target == up && x.message.is .associationUpdateResponse && x.message.accepts }
def releaseReactions (s : PfcpStep) : List ReleaseReaction := match s.happens with
  | .passes m _ => if m.message.is .associationReleaseRequest && s.before.side m.source m.target == some .cp then releaseReactionOf s.before m.source m.target s.time true else []
  | .acts n .settled => s.before.nodes.toList.flatMap fun (_, p) => if s.before.side n p.name == some .cp then
      if s.before.waiting.toList.any fun (_, _, q) => q.source == n && q.target == p.name && q.message.is .associationReleaseRequest then [] else releaseReactionOf s.before n p.name s.time false else []
  | _ => []

/-- The CP function should release the association when the UP function asks for it: as soon as possible, or, with a Graceful Release Period, before it expires. -/
abbrev cpReleasesOnRequest : Rule ReleaseReaction where
  sources := [⟨"29.244", "6.2.7.3.2"⟩]
  strength := .should
  actors := ["CP function"]
  applies x := x.usageSent = false
  demands x := x.released = true ∧ ∀ p ∈ x.period, ∀ limit ∈ p, x.waited < limit
  respected := { period := some (some 4000000), waited := 3000000, released := true }
  broken := { period := some (some 4000000), waited := 5000000, released := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- How soon is possible is not known: without a period, only a release that does not come is judged. -/
def cpReleasesOnRequest.watch : Watch cpReleasesOnRequest where read := observe releaseReactions

/-- When the UP function has set the URSS flag, the CP function sends a successful Association Update Response and then immediately the Association Release Request. -/
abbrev endOfReportsBringsTheRelease : Rule ReleaseReaction where
  sources := [⟨"29.244", "6.2.7.3.2"⟩, ⟨"29.244", "5.18.1"⟩]
  strength := .must
  actors := ["CP function"]
  applies x := x.usageSent = true
  demands x := x.released = true ∧ x.justAnswered = true
  respected := { usageSent := true, waited := 10, released := true }
  broken := { usageSent := true, waited := 10, released := true, justAnswered := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfReportsBringsTheRelease.watch : Watch endOfReportsBringsTheRelease where read := observe releaseReactions

/-- A session related request of a CP function during the Graceful Release Period of the UP function.
From: 29.244 6.2.7.3.2 -/
structure GracefulTime where
  createsSession : Bool
deriving DecidableEq
def gracefulTimes (s : PfcpStep) : List GracefulTime := match s.happens with
  | .passes m _ => if !(m.message.sessionRelated && m.message.responseKind.isSome && s.before.side m.source m.target == some .cp) then [] else
    (s.before.release m.source m.target).toList.filterMap fun r => match r.period with
      | some p => if p.all fun limit => decide (s.time < r.since + limit) then some ⟨m.message.is .sessionEstablishmentRequest⟩ else none
      | none => none
  | _ => []

/-- The CP function should stop creating PFCP sessions in the UP function during the Graceful Release Period. -/
abbrev noNewSessionInTheGracefulPeriod : Rule GracefulTime where
  sources := [⟨"29.244", "6.2.7.3.2"⟩]
  strength := .should
  actors := ["CP function"]
  applies _ := True
  demands x := x.createsSession = false
  respected := ⟨false⟩
  broken := ⟨true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNewSessionInTheGracefulPeriod.watch : Watch noNewSessionInTheGracefulPeriod where read := observe gracefulTimes

/-- A CP function that sends an Association Release Request. `finalReportsWanted`: the sessions for which it needs the final usage reports. `deletionAsked`: the sessions with this UP function for which it has started a PFCP Session Deletion Procedure. `inTime`: it did so for all of them before the Graceful Release Period expired, if there is one.
From: 29.244 6.2.7.3.2, 29.244 6.2.8.1 -/
structure FinalCollection where
  finalReportsWanted : List Nat
  deletionAsked : List Nat
  inTime : Bool := true
deriving DecidableEq
def finalCollections (s : PfcpStep) : List FinalCollection := match s.happens with
  | .passes m _ => if !(m.message.is .associationReleaseRequest && s.before.side m.source m.target == some .cp) then [] else
    let n := s.before.node m.source; let l := n.sessionsWith m.target
    [⟨l.filterMap fun x => if x.finalReportWanted then some x.id else none, l.filterMap fun x => if n.deletionAsked.contains x.id then some x.id else none,
      (s.before.release m.source m.target).all fun r => r.period.all fun p => p.all fun limit => l.all fun x => (n.deletionAsked.get? x.id).all fun t => decide (t < r.since + limit)⟩]
  | _ => []

/-- When the final usage reports of a session are required, the CP function should start a PFCP Session Deletion Procedure for it before it sends the Association Release Request, and before the Graceful Release Period expires. -/
abbrev finalReportsAreCollected : Rule FinalCollection where
  sources := [⟨"29.244", "6.2.7.3.2"⟩, ⟨"29.244", "6.2.8.1"⟩]
  strength := .should
  actors := ["CP function"]
  applies x := x.finalReportsWanted ≠ []
  demands x := x.inTime = true ∧ ∀ i ∈ x.finalReportsWanted, i ∈ x.deletionAsked
  respected := ⟨[1, 2], [1, 2], true⟩
  broken := ⟨[1, 2], [1], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def finalReportsAreCollected.watch : Watch finalReportsAreCollected where read := observe finalCollections

/-- The sessions of an association that is released. `side`: the function that deletes them, the UP function when it receives the request, the CP function when it receives the successful response. `mpas`: both functions announced the MPAS feature. `otherOfTheSet`: there is another association between the UPF and an SMF of the set. `left`: the sessions that remain.
From: 29.244 6.2.8.1, 29.244 6.2.8.2, 29.244 6.2.8.3 -/
structure SessionsAtRelease where
  side : Side
  mpas : Bool := false
  otherOfTheSet : Bool := false
  sessions : List Nat
  left : List Nat
deriving DecidableEq
def sessionsAtRelease (s : PfcpStep) : List SessionsAtRelease := match s.happens with
  | .acts n (.sessionsHeld p l) => match (lastReceivedBy s n).filter (·.source == p), s.before.side n p with
    | some m, some side =>
      if !(side = .up && m.message.is .associationReleaseRequest || side = .cp && m.message.is .associationReleaseResponse && m.message.accepts) then [] else
      let x := s.before.node n
      [{ side := side, mpas := (s.before.cpAnnounces n p .smfSetAssociations).getD false && (s.before.upAnnounces n p .smfSetAssociations).getD false
         otherOfTheSet := (x.knows .otherSmfOfSetAssociated).getD false, sessions := (x.sessionsWith p).map (·.id), left := l }]
    | _, _ => []
  | _ => []

/-- Each function deletes locally all the PFCP sessions related to the association released, unless the MPAS feature is used and another association remains between the UPF and an SMF of the SMF set: then they are not released. -/
abbrev sessionsEndWithTheAssociation : Rule SessionsAtRelease where
  sources := [⟨"29.244", "6.2.8.1"⟩, ⟨"29.244", "6.2.8.2"⟩, ⟨"29.244", "6.2.8.3"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF", "UPF"]
  applies _ := True
  demands x := ∀ i ∈ x.sessions, i ∈ x.left ↔ x.mpas = true ∧ x.otherOfTheSet = true
  respected := { side := .cp, sessions := [1, 2], left := [] }
  broken := { side := .cp, sessions := [1, 2], left := [2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsEndWithTheAssociation.watch : Watch sessionsEndWithTheAssociation where read := observe sessionsAtRelease

end FiveG.Pfcp
