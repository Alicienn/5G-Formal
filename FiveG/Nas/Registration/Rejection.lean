import FiveG.Nas.Reading
import FiveG.Nas.Mobility.Vocabulary

/-! How a REGISTRATION REJECT is read (24.501 5.5.1.2.5). Much of what it asks is what a DEREGISTRATION REQUEST of the network or a SERVICE REJECT with the same cause asks: the rules about these two (`Step (refused _)`, `Step (rejectedService _)`) read it too, each by its own watch, with `rejectedAs`, and only where the text asks for the same.

In a course of events, say the facts first, then the cause `registrationRejected [n]`, with one cause value, then the deeds. This cause means that the UE treats the message as its cause value says: a message that it discards, or that the text takes for an abnormal case, is not written this way, and the watches do not read it so (`rejectTreated`). The message itself, with its octets, belongs to the clauses of the messages. -/
namespace FiveG.Nas

/-- Cause: the UE gets a REGISTRATION REJECT with one of these 5GMM causes, which it neither discards nor takes for an abnormal case. In a course of events, with the one cause that came. -/
def registrationRejected (causes : List Nat) : Act := { verb := "gets REGISTRATION REJECT with one of the causes", about := causes.map (·.toUInt8) }

/-- The message just received is a REGISTRATION REJECT. Unknown for all other messages. -/
def registrationRefused : Act := { verb := "message is REGISTRATION REJECT" }
/-- After a SERVICE REJECT or a REGISTRATION REJECT, only if the message was successfully integrity checked. -/
abbrev Step.checkedIfReject {c : Act} {p : Part} (x : Step c p) : Prop := ¬ x.is serviceRefused ∧ ¬ x.is registrationRefused ∨ x.is integrityProtected

/-- Known true in a course of a registration for mobility and periodic registration update (24.501 5.5.1.3), unknown or false otherwise. -/
def forUpdate := fact "at a registration for mobility and periodic registration update, not at an initial registration"
/-- A REGISTRATION REJECT of an update does not ask for these deeds, while the other messages of the rule do. -/
abbrev Step.exceptUpdate {c : Act} {p : Part} (x : Step c p) (l : List Act) : Prop := ¬ x.is forUpdate ∨ { x.deed with access := none } ∉ l

/-! ### Which REGISTRATION REJECTs are treated by their cause

The facts below are those on which it depends; they were first written in `Vocabulary.lean`, and are here so that the reading of a REGISTRATION REJECT can use them. -/
def t3346InReject := fact "given a T3346 value that is neither zero nor deactivated"
def askedCiotAndS1 := fact "one that indicated support for CIoT optimizations and for S1 mode"
def uniqueSnpnIdentity := fact "in a cell of an SNPN with a globally-unique SNPN identity"
def satelliteCombination := fact "in a cell of a 5G PLMN/access technology combination with specific satellite features"
def usesN3iwf := fact "accessing 5GCN over non-3GPP access using an N3IWF"
def usesTngf := fact "accessing 5GCN over non-3GPP access using a TNGF"
def registeredForDisasterNow := fact "in an initial registration for disaster roaming services"
def disasterUpdate := fact "at a registration for mobility and periodic registration update started, among other reasons, to register to a PLMN offering disaster roaming, case zg) of 5.5.1.3.2"
def registersOverWireline := fact "registering over wireline access"
def registeredInS1Mode := fact "registered in S1 mode"
/-- After a REGISTRATION REJECT of an update, the UE is registered in S1 mode and not in single-registration mode, so in dual-registration mode: it then chooses its PLMN as 4.8.3 says, not by the forbidden lists of #13 (24.501 5.5.1.3.5). -/
abbrev Step.choosesAs483 {c : Act} {p : Part} (x : Step c p) : Prop := x.is registrationRefused ∧ x.is forUpdate ∧ x.is registeredInS1Mode ∧ x.isNot singleRegistration
/-- The REGISTRATION REQUEST of this registration had this: for the AMF that received it, and for the UE that sent it. -/
def registrationRequestHad (what : String) : Act := { verb := "is at a registration whose REGISTRATION REQUEST had", name := what }

/-- What is known after a REGISTRATION REJECT with this cause: the cause, that it is such a message, that what it refuses was asked for over the access it came over, that a UE registering for onboarding services in SNPN is refused as one registered for them, and that a UE whose request gave the CAA-level UAV ID supports UAS services, since only such a UE gives it (24.501 5.5.1.2.2). -/
def rejectionFacts (n : Nat) (f : Facts) : Facts :=
  let same (a b : Act) : Facts := match f.lookup a with | some v => [(b, v)] | none => []
  let uav : Facts := if f.lookup (registrationRequestHad "the CAA-level UAV ID") == some true then [(supportsUas, true)] else []
  (causeIs n, true) :: (registrationRefused, true) :: (Access.all.flatMap fun x => same (over x) (requestFor x)) ++ same registeringForOnboarding registeredForOnboarding ++ uav ++ f

/-- Whether 24.501 treats a REGISTRATION REJECT with 5GMM cause `n` by what this cause asks, going by what is known: 5.5.1.2.5 at an initial registration, 5.5.1.3.5 when `forUpdate` is known. It is not so when the message is to be discarded (#76, #78, #81, #82 without integrity protection), when its handling is that of 5.3.20.2 (#62 without integrity protection), when the clause lists no such cause, and when what is known puts it among the abnormal cases of 5.5.1.2.7 or 5.5.1.3.7: the same cases as the rules `treatsRejectAsAbnormal` and `treatsCongestionAsAbnormal`. A condition that nobody stated excludes nothing.
From: 24.501 5.5.1.2.5, 24.501 5.5.1.3.5 -/
def causeTreated (f : Facts) (n : Nat) : Bool :=
  let is (a : Act) : Bool := f.lookup a == some true
  let isNot (a : Act) : Bool := f.lookup a == some false
  let inSnpn := is snpnCell && is snpnMode
  let unprotected := isNot integrityProtected
  match n with
  | 3 | 6 | 7 | 12 | 13 | 27 => true
  | 9 => is forUpdate
  | 10 => is forUpdate || !(isNot actsForAun3 || isNot registersOverWireline)
  | 11 | 73 => !inSnpn
  | 15 => !is (over .non)
  | 22 => !isNot t3346InReject
  | 31 => !(inSnpn || is (over .non) || isNot askedCiotAndS1)
  | 36 => !(is (over .non) || isNot iabNode)
  | 62 => !unprotected
  | 72 => !is (over .gpp)
  | 74 => !isNot snpnCell
  | 75 => !(isNot snpnCell || isNot uniqueSnpnIdentity || isNot globallyUniqueSnpn)
  | 76 => !(unprotected || inSnpn || is (over .non))
  | 77 => !(isNot registersOverWireline || is actsForFnBrg)
  | 78 => !(unprotected || isNot satelliteCombination)
  | 79 => !isNot (registrationRequestHad "the CAA-level UAV ID")
  | 80 => !(inSnpn || is (over .non) || (if is forUpdate then isNot disasterUpdate else isNot registeredForDisasterNow))
  | 81 => !(unprotected || isNot usesN3iwf || isNot (registrationRequestHad "support of slice-based N3IWF selection"))
  | 82 => !(unprotected || isNot usesTngf || isNot (registrationRequestHad "support of slice-based TNGF selection"))
  | _ => false

/-- Each 5GMM cause known to be that of the message is one that the UE treats by what it asks, by `causeTreated`. With no cause known, nothing excludes it. -/
def rejectTreated (f : Facts) : Bool :=
  f.all fun (a, v) => !(v && a.verb == (causeIs 0).verb && f.lookup a == some true) || match a.about with | [b] => causeTreated f b.toNat | _ => true

/-- The situation follows a REGISTRATION REJECT that the UE treats by its cause, not one that it discards or takes for an abnormal case. -/
abbrev Step.treatedAsCause {c : Act} {p : Part} (x : Step c p) : Prop := rejectTreated x.facts = true

/-- The steps after a REGISTRATION REJECT with one of the causes, as steps after `c`. The course is read once, however many the causes. Only the steps after a message that the UE treats by its cause are read, by `rejectTreated`. -/
def rejectedAs (c : Act) (causes : List Nat) (es : List Event) : List (Nat × Step c) :=
  (nodesOf isUe es).flatMap fun l => (momentsOf l).flatMap fun m =>
    match causes.find? (fun n => m.cause.verb == (registrationRejected []).verb && m.cause.about == [n.toUInt8]) with
    | some n => ((m.steps (registrationRejected [n]) .whole).map fun (i, x) => (i, (⟨rejectionFacts n x.facts, x.reason, x.deed, x.done⟩ : Step c))).filter fun (_, x) => rejectTreated x.facts
    | none => []

/-- The message just received is a REGISTRATION ACCEPT: known true after one, unknown for all other messages. -/
def registrationAccepted : Act := { verb := "message is REGISTRATION ACCEPT" }
/-- The steps after a REGISTRATION ACCEPT, as steps after `c`, for what the text asks as well after another message. They say that the message is a REGISTRATION ACCEPT. -/
def acceptedAs (c : Act) (es : List Event) : List (Nat × Step c) := (ueSteps getsRegistrationAccept .whole es).map fun (i, x) => (i, ⟨(registrationAccepted, true) :: x.facts, x.reason, x.deed, x.done⟩)

/-- Cause: the UE gets a REGISTRATION ACCEPT or a REGISTRATION REJECT that rejects one S-NSSAI. In a course of events, once for each S-NSSAI, with the facts `rejectedWhy` and what came as back-off timer value said first, and its deeds about this S-NSSAI after it. -/
def registrationRejectsSlice : Act := { verb := "gets REGISTRATION ACCEPT or REGISTRATION REJECT that rejects the S-NSSAI" }
/-- Cause: the UE gets a REGISTRATION ACCEPT, or a REGISTRATION REJECT, with one TAI in a list of forbidden TAIs. In a course of events, once for each TAI, with the facts of `getsForbiddenTais` said first, such as `listedForRoaming`. -/
def acceptForbidsTai : Act := { verb := "gets REGISTRATION ACCEPT with the forbidden TAI" }
def rejectForbidsTai : Act := { verb := "gets REGISTRATION REJECT with the forbidden TAI" }

/-- The steps after `d`, which is about one S-NSSAI or one TAI, as steps after `c` about this part of the message. -/
def sameAfter (d c : Act) (p : Part) (es : List Event) : List (Nat × Step c p) := (ueSteps d .whole es).map fun (i, x) => (i, ⟨x.facts, x.reason, x.deed, x.done⟩)
/-- A REGISTRATION ACCEPT gives forbidden TAIs that the UE stores whatever the access: it counts as a message that is no refusal, and without the Access technology utilization control IE, which prevents nothing there. -/
def taisOfAccept (es : List Event) : List (Nat × Step getsForbiddenTais .trackingArea) := (sameAfter acceptForbidsTai getsForbiddenTais .trackingArea es).map fun (i, x) => (i, ⟨(serviceRefused, false) :: (carries 0x63, false) :: x.facts, x.reason, x.deed, x.done⟩)


end FiveG.Nas
