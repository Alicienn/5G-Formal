import FiveG.Ngap.Meanings

/-! What the elements of 38.413 9.3.2 to 9.3.6 ask for beyond their tables, conditions and meanings: how the timer of the periodic registration update, the digits of a PLMN identity and the indexes of the UE identity are coded,
how many PNI-NPNs a CAG list for logged MDT has, and the order of the additional endpoints in a handover. -/
namespace FiveG.Ngap

/-! ## The timer of the periodic registration update -/

/-- A Periodic Registration Update Timer that a node sends, as its 8 bits, the first one bit 8, with the time in seconds that the node means by it.
From: 38.413 9.3.3.24 -/
structure TimerSent where
  bits : List Bool
  seconds : Nat
deriving DecidableEq

/-- The time that the 8 bits give, in seconds: bits 8 to 6 give the step, bits 5 to 1 how many steps; none if bits 8 to 6 say that the timer is deactivated. -/
def timerSeconds (b : List Bool) : Option Nat :=
  let v := (b.drop 3).foldl (fun n x => 2 * n + x.toNat) 0
  match b.take 3 with
  | [false, false, false] => some (600 * v)
  | [false, false, true] => some (3600 * v)
  | [false, true, false] => some (36000 * v)
  | [false, true, true] => some (2 * v)
  | [true, false, false] => some (30 * v)
  | [true, false, true] => some (60 * v)
  | [true, true, false] => some (3600 * v)
  | _ => none

/-- The Periodic Registration Update Timer gives a time by its bits 5 to 1, a number of steps, and its bits 8 to 6, the step: 10 minutes (000), 1 hour (001), 10 hours (010), 2 seconds (011), 30 seconds (100), 1 minute (101), and 1 hour in this version for 110.
The value 111 says that the timer is deactivated: it gives no time. -/
abbrev registrationTimerGivesItsTime : Rule TimerSent where
  sources := [⟨"38.413", "9.3.3.24"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.bits.length = 8
  demands x := timerSeconds x.bits = some x.seconds
  respected := ⟨[false, false, true, false, false, true, false, true], 18000⟩
  broken := ⟨[true, true, true, false, false, true, false, true], 18000⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerName : String := "Periodic Registration Update Timer"
/-- The time is the amount that the node said, before the message, for this IE. -/
def registrationTimerGivesItsTime.watch : Watch registrationTimerGivesItsTime where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => (s.message.placed.filter (·.sent.element == timerName)).filterMap fun p =>
      match (get p.sent.content timerName).bind (·.value.bits?), m.was.saidOf "amount" timerName p.session p.flow with
      | some b, some a => if a.yes then some ⟨b, a.numbers.headD 0⟩ else none
      | _, _ => none

/-! ## The digits of a PLMN identity -/

/-- The octets of a PLMN Identity that a node sends.
From: 38.413 9.3.3.5 -/
structure PlmnSent where
  octets : List UInt8
deriving DecidableEq

/-- The digits of the octets, in their order: those of bits 4 to 1 of an octet, then those of bits 8 to 5. -/
def plmnDigits (o : List UInt8) : List Nat := o.flatMap fun b => [b.toNat % 16, b.toNat / 16]

/-- A PLMN Identity has six digits, two in each of its three octets, each from 0 to 9: the three of the MCC, then the three of the MNC, or the filler 1111 and the two of a MNC that has two. The filler can only be the fourth digit. -/
abbrev plmnDigitsAreDecimal : Rule PlmnSent where
  sources := [⟨"38.413", "9.3.3.5"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "MB-SMF", "NG-RAN node", "SMF"]
  applies x := x.octets.length = 3
  demands x := ∀ d ∈ (plmnDigits x.octets).zipIdx, d.1 ≤ 9 ∨ (d.2 = 3 ∧ d.1 = 15)
  respected := ⟨[2, 248, 89]⟩
  broken := ⟨[2, 248, 175]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Every PLMN Identity of a message that is written as octets. -/
def plmnDigitsAreDecimal.watch : Watch plmnDigitsAreDecimal where
  read := observe fun m => (elementsSent m).filterMap fun e => if e.element != "PLMN Identity" then none else
    match (get e.content "PLMN Identity").map (·.value) with | some (IeValue.octets o) => some ⟨o⟩ | _ => none

/-! ## The indexes of the UE identity -/

/-- An Extended UE Identity Index Value, of 16 bits, or a Further Extended UE Identity Index Value, of 20, that the AMF sends, with the 5G-TMSI of the UE.
From: 38.413 9.3.3.52, 38.413 9.3.3.77 -/
structure IndexSent where
  width : Nat
  index : List Bool
  tmsi : Nat
deriving DecidableEq

/-- The number that bits give, the first one the most significant. -/
def bitsValue (b : List Bool) : Nat := b.foldl (fun n x => 2 * n + x.toNat) 0

/-- The Extended UE Identity Index Value is the 5G-S-TMSI modulo 65536, and the Further Extended one the 5G-S-TMSI modulo 1048576. The 5G-S-TMSI ends with the 32 bits of the 5G-TMSI (TS 23.003), so both are the last 16 or 20 bits of the 5G-TMSI. -/
abbrev identityIndexIsTmsiRemainder : Rule IndexSent where
  sources := [⟨"38.413", "9.3.3.52"⟩, ⟨"38.413", "9.3.3.77"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := (x.width = 16 ∨ x.width = 20) ∧ x.index.length = x.width
  demands x := bitsValue x.index = x.tmsi % 2 ^ x.width
  respected := ⟨16, [false, true, false, true, false, true, true, false, false, true, true, true, true, false, false, false], 305419896⟩
  broken := ⟨16, [false, true, false, true, false, true, true, false, false, true, true, true, true, false, false, true], 305419896⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indexWidths : List (String × Nat) := [("Extended UE Identity Index Value", 16), ("Further Extended UE Identity Index Value", 20)]
/-- The 5G-TMSI is the one that the AMF said, before the message, that the UE has. -/
def identityIndexIsTmsiRemainder.watch : Watch identityIndexIsTmsiRemainder where
  read := observe fun m => match m.anySending, m.was.act "has the 5G-TMSI" with
    | some s, some (_, a) => s.message.placed.filterMap fun p => (indexWidths.lookup p.sent.element).bind fun w =>
      ((get p.sent.content p.sent.element).bind (·.value.bits?)).map fun b => ⟨w, b, a.numbers.headD 0⟩
    | _, _ => []

/-! ## The CAG list for MDT -/

/-- A CAG List for MDT that a node sends in an MDT configuration: whether the MDT is logged MDT only, how many PNI-NPNs it has, and how many PLMN identities they have, each counted once.
From: 38.413 9.3.3.65 -/
structure CagListSent where
  logged : Bool
  items : Nat
  plmns : Nat
deriving DecidableEq

/-- For logged MDT, a CAG List for MDT has at most 144 PNI-NPNs, with at most 12 PLMN identities that differ: one may come again. -/
abbrev cagListForLoggedMdt : Rule CagListSent where
  sources := [⟨"38.413", "9.3.3.65"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.logged = true
  demands x := x.items ≤ 144 ∧ x.plmns ≤ 12
  respected := ⟨true, 144, 12⟩
  broken := ⟨true, 145, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

mutual
/-- The IEs with this name in an IE, itself included. -/
def Ie.allNamed (name : String) : Ie → List Ie | .mk n v p => (if n == name then [.mk n v p] else []) ++ allNamedIn name p
/-- The IEs with this name in a list of IEs. -/
def allNamedIn (name : String) : List Ie → List Ie | [] => [] | i :: l => i.allNamed name ++ allNamedIn name l
end

/-- The lists in each MDT Configuration-NR of a message, with its MDT Activation. -/
def cagListForLoggedMdt.watch : Watch cagListForLoggedMdt where
  read := observe fun m => (elementsSent m).flatMap fun e => if e.element != "MDT Configuration-NR" then [] else
    (allNamedIn "CAG List for MDT" e.content).map fun l =>
      ⟨wordIn e.content "MDT Activation" == some "Logged MDT only", l.parts.length, (l.parts.filterMap fun i => (get i.parts "PLMN Identity").map (·.value)).eraseDups.length⟩

/-! ## The order of the additional endpoints in a handover -/

/-- The additional endpoints of a split PDU session in a handover: those of the UPF that the HANDOVER REQUEST gave, in their order; the pairs that the target NG-RAN node set up, its endpoint first; and its endpoints in the HANDOVER REQUEST ACKNOWLEDGE, in their order.
From: 38.413 9.3.4.11 -/
structure EndpointsAnswered where
  asked : List Nat
  answers : List (Nat × Nat)
  sent : List Nat
deriving DecidableEq

/-- The endpoint of the UPF that goes with this endpoint of the NG-RAN node. -/
def EndpointsAnswered.ulOf (x : EndpointsAnswered) (d : Nat) : Option Nat := List.lookup d x.answers

/-- The items of the Additional DL UP TNL Information for HO List come in the order of the additional endpoints of the UPF, received in the Handover Request Transfer of the HANDOVER REQUEST, that they go with. -/
abbrev followsTheOrderOfTheUpf : Rule EndpointsAnswered where
  sources := [⟨"38.413", "9.3.4.11"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.sent ≠ [] ∧ ∀ d ∈ x.sent, (x.ulOf d).isSome = true
  demands x := x.sent.filterMap x.ulOf = x.asked.filter (x.sent.filterMap x.ulOf).contains
  respected := ⟨[101, 102], [(201, 101), (202, 102)], [201, 202]⟩
  broken := ⟨[101, 102], [(201, 101), (202, 102)], [202, 201]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- For each PDU session of the HANDOVER REQUEST ACKNOWLEDGE, against the last HANDOVER REQUEST of the UE. -/
def followsTheOrderOfTheUpf.watch : Watch followsTheOrderOfTheUpf where
  read := observe fun m => match m.sending handoverAcknowledge, m.was.sent handoverRequest with
    | some s, some r => (itemsIn s.message.ies "PDU Session Resource Admitted List").filterMap fun i => (numberIn i "PDU Session ID").bind fun session =>
      let sent := (itemsIn (partsIn i "Handover Request Acknowledge Transfer") "Additional DL UP TNL Information for HO List").filterMap (numberIn · "Additional DL NG-U UP TNL Information")
      let request := ((itemsIn r.message.ies "PDU Session Resource Setup List").find? fun k => numberIn k "PDU Session ID" == some session).getD []
      let asked := (itemsIn (partsIn (partsIn request handover.transfer) setup.transfer) "Additional UL NG-U UP TNL Information").filterMap (numberIn · "NG-U UP TNL Information")
      let answers := ((m.was.session session).told.filter (·.2.what == "answers the endpoint")).map fun (_, a) => (a.numbers.getD 0 0, a.numbers.getD 1 0)
      if sent.isEmpty then none else some ⟨asked, answers, sent⟩
    | _, _ => []

end FiveG.Ngap
