import FiveG.Nas.Reading
import FiveG.Nas.Mobility.Vocabulary

/-! How a REGISTRATION REJECT is read (24.501 5.5.1.2.5). Much of what it asks is what a DEREGISTRATION REQUEST of the network or a SERVICE REJECT with the same cause asks: the rules about these two (`Step (refused _)`, `Step (rejectedService _)`) read it too, each by its own watch, with `rejectedAs`, and only where the text asks for the same.

In a course of events, say the facts first, then the cause `registrationRejected [n]`, with one cause value, then the deeds. This cause means that the UE treats the message as its cause value says: a message that it discards, or that the text takes for an abnormal case, is not written this way. The message itself, with its octets, belongs to the clauses of the messages. -/
namespace FiveG.Nas

/-- Cause: the UE gets a REGISTRATION REJECT with one of these 5GMM causes, which it neither discards nor takes for an abnormal case. In a course of events, with the one cause that came. -/
def registrationRejected (causes : List Nat) : Act := { verb := "gets REGISTRATION REJECT with one of the causes", about := causes.map (·.toUInt8) }

/-- The message just received is a REGISTRATION REJECT. Unknown for all other messages. -/
def registrationRefused : Act := { verb := "message is REGISTRATION REJECT" }
/-- After a SERVICE REJECT or a REGISTRATION REJECT, only if the message was successfully integrity checked. -/
abbrev Step.checkedIfReject {c : Act} {p : Part} (x : Step c p) : Prop := ¬ x.is serviceRefused ∧ ¬ x.is registrationRefused ∨ x.is integrityProtected

/-- What is known after a REGISTRATION REJECT with this cause: the cause, that it is such a message, that what it refuses was asked for over the access it came over, and that a UE registering for onboarding services in SNPN is refused as one registered for them. -/
def rejectionFacts (n : Nat) (f : Facts) : Facts :=
  let same (a b : Act) : Facts := match f.lookup a with | some v => [(b, v)] | none => []
  (causeIs n, true) :: (registrationRefused, true) :: (Access.all.flatMap fun x => same (over x) (requestFor x)) ++ same registeringForOnboarding registeredForOnboarding ++ f

/-- The steps after a REGISTRATION REJECT with one of the causes, as steps after `c`. The course is read once, however many the causes. -/
def rejectedAs (c : Act) (causes : List Nat) (es : List Event) : List (Nat × Step c) :=
  (nodesOf isUe es).flatMap fun l => (momentsOf l).flatMap fun m =>
    match causes.find? (fun n => m.cause.verb == (registrationRejected []).verb && m.cause.about == [n.toUInt8]) with
    | some n => (m.steps (registrationRejected [n]) .whole).map fun (i, x) => (i, ⟨rejectionFacts n x.facts, x.reason, x.deed, x.done⟩)
    | none => []

/-- The steps after a REGISTRATION ACCEPT, as steps after `c`, for what the text asks as well after another message. -/
def acceptedAs (c : Act) (es : List Event) : List (Nat × Step c) := (ueSteps getsRegistrationAccept .whole es).map fun (i, x) => (i, ⟨x.facts, x.reason, x.deed, x.done⟩)

/-- Cause: the UE gets a REGISTRATION ACCEPT or a REGISTRATION REJECT that rejects one S-NSSAI. In a course of events, once for each S-NSSAI, with the facts `rejectedWhy` and what came as back-off timer value said first, and its deeds about this S-NSSAI after it. -/
def registrationRejectsSlice : Act := { verb := "gets REGISTRATION ACCEPT or REGISTRATION REJECT that rejects the S-NSSAI" }
/-- Cause: the UE gets a REGISTRATION ACCEPT, or a REGISTRATION REJECT, with one TAI in a list of forbidden TAIs. In a course of events, once for each TAI, with the facts of `getsForbiddenTais` said first, such as `listedForRoaming`. -/
def acceptForbidsTai : Act := { verb := "gets REGISTRATION ACCEPT with the forbidden TAI" }
def rejectForbidsTai : Act := { verb := "gets REGISTRATION REJECT with the forbidden TAI" }

/-- The steps after `d`, which is about one S-NSSAI or one TAI, as steps after `c` about this part of the message. -/
def sameAfter (d c : Act) (p : Part) (es : List Event) : List (Nat × Step c p) := (ueSteps d .whole es).map fun (i, x) => (i, ⟨x.facts, x.reason, x.deed, x.done⟩)
/-- A REGISTRATION ACCEPT gives forbidden TAIs that the UE stores whatever the access: it counts as a message that is no refusal, and without the Access technology utilization control IE, which prevents nothing there. -/
def taisOfAccept (es : List Event) : List (Nat × Step getsForbiddenTais .trackingArea) := (sameAfter acceptForbidsTai getsForbiddenTais .trackingArea es).map fun (i, x) => (i, ⟨(serviceRefused, false) :: (carries 0x63, false) :: x.facts, x.reason, x.deed, x.done⟩)

/-- Known true in a course of a registration for mobility and periodic registration update (24.501 5.5.1.3), unknown or false otherwise. -/
def forUpdate := fact "at a registration for mobility and periodic registration update, not at an initial registration"

end FiveG.Nas
