import FiveG.Diameter
/-! 29.338: why a user was absent, according to the MME. -/
namespace FiveG.S6c
open Diameter

/-- Why a mobile station could not be reached for a short message. All the other values are reserved.
From: 23.040 3.3.2
Also: absent user diagnostic, reason for absence -/
inductive AbsenceReason where
  | noPagingResponseViaMsc
  | imsiDetached
  | roamingRestriction
  | deregisteredInHlrForNonGprs
  | purgedForNonGprs
  | noPagingResponseViaSgsn
  | gprsDetached
  | deregisteredInHlrForGprs
  | purgedForGprs
  | unidentifiedSubscriberViaMsc
  | unidentifiedSubscriberViaSgsn
  | deregisteredForIms
  | noResponseViaIpSmGw
  | temporarilyUnavailable
deriving DecidableEq

/-- Table 1a of 23.040 3.3.2. -/
def AbsenceReason.ofValue : Nat → Option AbsenceReason
  | 0 => some noPagingResponseViaMsc
  | 1 => some imsiDetached
  | 2 => some roamingRestriction
  | 3 => some deregisteredInHlrForNonGprs
  | 4 => some purgedForNonGprs
  | 5 => some noPagingResponseViaSgsn
  | 6 => some gprsDetached
  | 7 => some deregisteredInHlrForGprs
  | 8 => some purgedForGprs
  | 9 => some unidentifiedSubscriberViaMsc
  | 10 => some unidentifiedSubscriberViaSgsn
  | 11 => some deregisteredForIms
  | 12 => some noResponseViaIpSmGw
  | 13 => some temporarilyUnavailable
  | _ => none

/-- An MME-Absent-User-Diagnostic-SM AVP as sent, and the reason that the MME gave for the absence of the user, when it is known.
From: 29.338 5.3.3.9
Also: MME-Absent-User-Diagnostic-SM -/
structure MmeDiagnostic where
  avp : Avp
  givenByMme : Option AbsenceReason := none

def MmeDiagnostic.reason (d : MmeDiagnostic) : Option AbsenceReason := d.avp.unsigned32.bind AbsenceReason.ofValue

def vendor : Option Nat := some 10415
/-- Who a message is about: the content of its first MSISDN (701), or else of its first User-Name (1). -/
def user (l : List Avp) : Option (List UInt8) := ((pick 701 vendor l ++ pick 1 none l).head?).map (·.data)

/-- The reason in a Report-SM-Delivery-Status-Request (8388649): SM-Delivery-Outcome (3316), MME-SM-Delivery-Outcome (3317), Absent-User-Diagnostic-SM (3322). -/
def reported (m : Message) : Option AbsenceReason := do
  let outcome ← (pick 3316 vendor m.avps).head?
  let ofMme ← (pick 3317 vendor outcome.inner).head?
  let diagnostic ← (pick 3322 vendor ofMme.inner).head?
  AbsenceReason.ofValue (← diagnostic.unsigned32)

/-- Every MME-Absent-User-Diagnostic-SM (3313) in a message. The reason given by the MME is the last one that was reported to the same node
about the same user, found from the request that the message answers (User-Identifier is 3102). -/
def readDiagnostics (es : List Event) : List (Nat × MmeDiagnostic) :=
  let all := messages es
  all.flatMap fun a =>
    let before := all.filter (·.number < a.number)
    let asked := (before.reverse.find? fun q => q.message.isRequest && !a.message.isRequest && q.src == a.dst && q.dst == a.src
      && q.message.command == a.message.command && q.message.hopByHop == a.message.hopByHop).bind fun q => user q.message.avps
    let given := (before.filterMap fun r =>
      if asked.isSome && r.message.isRequest && r.message.command == 8388649 && r.dst == a.src
        && ((pick 3102 vendor r.message.avps).head?.bind fun u => user u.inner) == asked then reported r.message else none).getLast?
    (pick 3313 vendor a.message.avps).map fun d => (a.number, ⟨d, given⟩)

def diagnostic (data : List UInt8) : Avp := ⟨3313, vendor, data⟩

/-- The AVP is of type Unsigned32. -/
abbrev diagnosticIsUnsigned32 : Rule MmeDiagnostic where
  sources := [⟨"29.338", "5.3.3.9"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands d := d.avp.unsigned32.isSome
  respected := ⟨diagnostic [0, 0, 0, 1], some .imsiDetached⟩
  broken := ⟨diagnostic [1], none⟩
  respected_ok := by decide
  broken_ok := by decide
def diagnosticIsUnsigned32.watch : Watch diagnosticIsUnsigned32 where read := readDiagnostics

/-- Its value is one that 23.040 defines. -/
abbrev diagnosticIsDefined : Rule MmeDiagnostic where
  sources := [⟨"29.338", "5.3.3.9"⟩, ⟨"23.040", "3.3.2"⟩]
  strength := .must
  actors := ["any"]
  applies d := d.avp.unsigned32.isSome
  demands d := d.reason.isSome
  respected := ⟨diagnostic [0, 0, 0, 13], some .temporarilyUnavailable⟩
  broken := ⟨diagnostic [0, 0, 0, 14], none⟩
  respected_ok := by decide
  broken_ok := by decide
def diagnosticIsDefined.watch : Watch diagnosticIsDefined where read := readDiagnostics

/-- It indicates the reason that the MME gave. -/
abbrev diagnosticIsFromMme : Rule MmeDiagnostic where
  sources := [⟨"29.338", "5.3.3.9"⟩]
  strength := .must
  actors := ["any"]
  applies d := d.givenByMme.isSome
  demands d := d.reason = d.givenByMme
  respected := ⟨diagnostic [0, 0, 0, 1], some .imsiDetached⟩
  broken := ⟨diagnostic [0, 0, 0, 1], some .temporarilyUnavailable⟩
  respected_ok := by decide
  broken_ok := by decide
def diagnosticIsFromMme.watch : Watch diagnosticIsFromMme where read := readDiagnostics

def msisdn : Avp := ⟨701, vendor, [0x33, 0x61, 0x23]⟩
def s6c : Nat := 16777312
/-- A report that the MME found the user detached, then a request for routing information about the same user. -/
def absenceScenario : List Event := [
  Diameter.write 1 "sms-gmsc" "hss" s6c ⟨8388649, true, 7, [⟨3102, vendor, msisdn.write⟩,
    ⟨3316, vendor, Avp.write ⟨3317, vendor, Avp.write ⟨3322, vendor, [0, 0, 0, 1]⟩⟩⟩]⟩,
  Diameter.write 2 "hss" "sms-gmsc" s6c ⟨8388649, false, 7, []⟩,
  Diameter.write 3 "sms-gmsc" "hss" s6c ⟨8388647, true, 8, [msisdn]⟩,
  Diameter.write 4 "hss" "sms-gmsc" s6c ⟨8388647, false, 8, [diagnostic [0, 0, 0, 1]]⟩]

def mmeDiagnostic : Subject where
  title := "S6c: the reason for the absence of a user, given by the MME"
  members := [⟨diagnosticIsUnsigned32.watch⟩, ⟨diagnosticIsDefined.watch⟩, ⟨diagnosticIsFromMme.watch⟩]
  scenario := absenceScenario
  together := Or.inr (by decide +kernel)

end FiveG.S6c
