import FiveG.Nas.State.Formats
import FiveG.Nas.Elements.MmReading
import FiveG.Nas.Story

/-! Values that can be read: how long the NAS timers run (24.501 10.2, 10.3), the serving network name (9.12.1), the messages of the UE policy delivery protocol (D.1.2, D.5), the octets of the UE security capability (9.11.3.54).
A node says the value that it gives to a timer with `runsFor`, and its serving network name with `usesServingName`, after the facts on its situation. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-! ## Timers -/

/-- The node gives this timer a value, in milliseconds. It starts nothing by itself. -/
def runsFor (timer : String) (milliseconds : Nat) : Act := { verb := "gives the timer a value in milliseconds", name := timer, about := octets 4 milliseconds }
def inWbCe := fact "in WB-N1 mode, with a UE that supports CE mode B and operates in CE mode A or CE mode B"
def inHighSatellite := fact "over satellite NG-RAN access of the type NR(MEO) or NR(GEO)"
def noValueGiven := fact "without a value of this timer from the network, and without a stored one"
def noOwnValue := fact "without a configured value of its own for T3525"
def fallbackRequest := fact "having sent the service request of case h of 5.6.1.1"
def musimRelease := fact "a MUSIM UE that asked in its request for the release of the NAS signalling connection, or for T3540 for the rejection of paging"
def releaseCaseF := fact "waiting for the release of the signalling connection in case f of 5.3.1.3"
def searchingReject := fact "one whose T3540 starts because of a reject cause that leads to a PLMN selection or to the search of a suitable cell in another tracking area"

/-- A row of the tables of timers: the timer, what holds and what does not, the least and the greatest value in milliseconds.
From: 24.501 10.2 -/
structure TimerRow where
  timer : String
  holds : List Act
  lacks : List Act
  least : Nat
  most : Nat

/-- A node gives a timer a value, in milliseconds, in a known situation.
From: 24.501 10.2 -/
structure TimerGiven where
  facts : Facts
  timer : String
  value : Nat
deriving DecidableEq

def TimerRow.fits (r : TimerRow) (x : TimerGiven) : Bool := r.timer == x.timer && r.holds.all (x.facts.lookup · == some true) && r.lacks.all (x.facts.lookup · == some false)
def TimerRow.allows (r : TimerRow) (x : TimerGiven) : Bool := decide (r.least ≤ x.value) && decide (x.value ≤ r.most)

/-- Tables 10.2.1 and 10.2.2, without the values that the network chooses or that come from another timer. In satellite access that is neither NR(MEO) nor NR(GEO) the ordinary value holds. In NB-N1 mode no row applies to a timer whose value is then calculated. -/
def mmTimerRows : List TimerRow := [
  ⟨"T3502", [noValueGiven], [], 720000, 720000⟩,
  ⟨"T3510", [], [nbN1, inWbCe, inHighSatellite], 15000, 15000⟩,
  ⟨"T3510", [inWbCe], [], 85000, 85000⟩,
  ⟨"T3510", [inHighSatellite], [inWbCe], 27000, 27000⟩,
  ⟨"T3511", [], [], 10000, 10000⟩,
  ⟨"T3512", [noValueGiven], [], 3240000, 3240000⟩,
  ⟨"T3516", [], [nbN1, inWbCe, inHighSatellite], 30000, 30000⟩,
  ⟨"T3516", [inWbCe], [], 48000, 48000⟩,
  ⟨"T3516", [inHighSatellite], [inWbCe], 35000, 35000⟩,
  ⟨"T3517", [fallbackRequest], [nbN1, inWbCe, inHighSatellite, musimRelease], 5000, 5000⟩,
  ⟨"T3517", [], [nbN1, inWbCe, inHighSatellite, fallbackRequest, musimRelease], 15000, 15000⟩,
  ⟨"T3517", [inWbCe], [fallbackRequest, musimRelease], 61000, 61000⟩,
  ⟨"T3517", [inHighSatellite], [inWbCe, fallbackRequest, musimRelease], 27000, 27000⟩,
  ⟨"T3519", [], [nbN1, inWbCe, inHighSatellite], 60000, 60000⟩,
  ⟨"T3519", [inWbCe], [], 90000, 90000⟩,
  ⟨"T3519", [inHighSatellite], [inWbCe], 65000, 65000⟩,
  ⟨"T3520", [], [nbN1, inWbCe, inHighSatellite], 15000, 15000⟩,
  ⟨"T3520", [inWbCe], [], 33000, 33000⟩,
  ⟨"T3520", [inHighSatellite], [inWbCe], 20000, 20000⟩,
  ⟨"T3521", [], [nbN1, inWbCe, inHighSatellite], 15000, 15000⟩,
  ⟨"T3521", [inWbCe], [], 45000, 45000⟩,
  ⟨"T3521", [inHighSatellite], [inWbCe], 27000, 27000⟩,
  ⟨"T3525", [noOwnValue], [nbN1, inWbCe, inHighSatellite], 60000, 60000⟩,
  ⟨"T3525", [noOwnValue, inWbCe], [], 120000, 120000⟩,
  ⟨"T3525", [noOwnValue, inHighSatellite], [inWbCe], 72000, 72000⟩,
  ⟨"T3525", [], [nbN1, inWbCe], 60000, 1000000000⟩,
  ⟨"T3540", [], [releaseCaseF, highPriority, musimRelease, searchingReject], 10000, 10000⟩,
  ⟨"T3540", [releaseCaseF], [nbN1, inWbCe, inHighSatellite, highPriority, musimRelease, searchingReject], 10000, 10000⟩,
  ⟨"T3540", [inWbCe, releaseCaseF], [highPriority, musimRelease, searchingReject], 34000, 34000⟩,
  ⟨"T3540", [inHighSatellite, releaseCaseF], [inWbCe, highPriority, musimRelease, searchingReject], 22000, 22000⟩,
  ⟨"T3540", [highPriority], [], 1001, 4999⟩,
  ⟨"Non-3GPP de-registration timer", [noValueGiven], [t3346Longer], 3240000, 3240000⟩,
  ⟨"T3526", [noValueGiven], [], 720000, 10000000000⟩,
  ⟨"T3527", [], [], 15000, 15000⟩,
  ⟨"T3522", [], [nbN1, inWbCe, inHighSatellite], 6000, 6000⟩,
  ⟨"T3522", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3522", [inHighSatellite], [inWbCe], 11000, 11000⟩,
  ⟨"T3550", [], [nbN1, inWbCe, inHighSatellite], 6000, 6000⟩,
  ⟨"T3550", [inWbCe], [], 18000, 18000⟩,
  ⟨"T3550", [inHighSatellite], [inWbCe], 11000, 11000⟩,
  ⟨"T3555", [], [nbN1, inWbCe, inHighSatellite], 6000, 6000⟩,
  ⟨"T3555", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3555", [inHighSatellite], [inWbCe], 11000, 11000⟩,
  ⟨"T3560", [], [nbN1, inWbCe, inHighSatellite], 6000, 6000⟩,
  ⟨"T3560", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3560", [inHighSatellite], [inWbCe], 11000, 11000⟩,
  ⟨"T3565", [], [nbN1, inWbCe, inHighSatellite], 6000, 6000⟩,
  ⟨"T3565", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3565", [inHighSatellite], [inWbCe], 11000, 11000⟩,
  ⟨"T3570", [], [nbN1, inWbCe, inHighSatellite], 6000, 6000⟩,
  ⟨"T3570", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3570", [inHighSatellite], [inWbCe], 11000, 11000⟩,
  ⟨"T3575", [], [nbN1, inWbCe, inHighSatellite], 15000, 15000⟩,
  ⟨"T3575", [inWbCe], [], 60000, 60000⟩,
  ⟨"T3575", [inHighSatellite], [inWbCe], 27000, 27000⟩]

/-- Tables 10.3.1 and 10.3.2, in the same way. -/
def smTimerRows : List TimerRow := [
  ⟨"T3580", [], [nbN1, inWbCe, inHighSatellite], 16000, 16000⟩,
  ⟨"T3580", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3580", [inHighSatellite], [inWbCe], 21000, 21000⟩,
  ⟨"T3581", [], [nbN1, inWbCe, inHighSatellite], 16000, 16000⟩,
  ⟨"T3581", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3581", [inHighSatellite], [inWbCe], 21000, 21000⟩,
  ⟨"T3582", [], [nbN1, inWbCe, inHighSatellite], 16000, 16000⟩,
  ⟨"T3582", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3582", [inHighSatellite], [inWbCe], 21000, 21000⟩,
  ⟨"T3583", [noValueGiven], [], 60000, 60000⟩,
  ⟨"T3583", [], [], 0, 1800000⟩,
  ⟨"T3586", [], [nbN1, inWbCe, inHighSatellite], 8000, 8000⟩,
  ⟨"T3586", [inWbCe], [], 16000, 16000⟩,
  ⟨"T3586", [inHighSatellite], [inWbCe], 13000, 13000⟩,
  ⟨"T3590", [], [nbN1, inWbCe, inHighSatellite], 15000, 15000⟩,
  ⟨"T3590", [inWbCe], [], 23000, 23000⟩,
  ⟨"T3590", [inHighSatellite], [inWbCe], 21000, 21000⟩,
  ⟨"T3591", [], [nbN1, inWbCe, inHighSatellite], 16000, 16000⟩,
  ⟨"T3591", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3591", [inHighSatellite], [inWbCe], 22000, 22000⟩,
  ⟨"T3592", [], [nbN1, inWbCe, inHighSatellite], 16000, 16000⟩,
  ⟨"T3592", [inWbCe], [], 24000, 24000⟩,
  ⟨"T3592", [inHighSatellite], [inWbCe], 22000, 22000⟩,
  ⟨"T3593", [noValueGiven], [nbN1, addressLifetimeGiven], 60000, 60000⟩,
  ⟨"T3594", [], [nbN1, inWbCe, inHighSatellite], 15000, 15000⟩,
  ⟨"T3594", [inWbCe], [], 23000, 23000⟩,
  ⟨"T3594", [inHighSatellite], [inWbCe], 21000, 21000⟩]

/-- The values that the notes of table 10.2.1 leave to the UE. -/
def timerOptions : List TimerRow := [
  ⟨"T3517", [musimRelease], [], 250, 15000⟩,
  ⟨"T3540", [musimRelease], [nbN1, wbN1], 250, 10000⟩,
  ⟨"T3540", [searchingReject], [highPriority], 0, 9999⟩]

/-- The values given to timers, with what is then known of the node, and the event. -/
def timersGiven (es : List Event) : List (Nat × TimerGiven) :=
  (nodesOf isUe es ++ nodesOf isNetwork es).flatMap fun l => (momentsOf l).flatMap fun m => m.deeds.filterMap fun (n, b, a) =>
    if b && a.verb == (runsFor "" 0).verb then some (n, ⟨m.before.facts, a.name, a.about.foldl (fun n o => n * 256 + o.toNat) 0⟩) else none

/-- A timer of 5GS mobility management has the value of its row in tables 10.2.1 and 10.2.2 for the situation of the node: the ordinary one, that of WB-N1/CE mode, or that of satellite access, which is for NR(MEO) and NR(GEO) only; a default value where no other is given; for T3540 of a UE configured for high priority access, more than 1 second and less than 5. -/
abbrev mmTimersHaveTheirValue : Rule TimerGiven where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := mmTimerRows.any (·.fits x) = true
  demands x := (mmTimerRows.all fun r => !r.fits x || r.allows x) = true
  respected := ⟨[(nbN1, false), (inWbCe, false), (inHighSatellite, false)], "T3510", 15000⟩
  broken := ⟨[(nbN1, false), (inWbCe, false), (inHighSatellite, false)], "T3510", 27000⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmTimersHaveTheirValue.watch : Watch mmTimersHaveTheirValue where read := timersGiven

/-- A timer of 5GS session management has the value of its row in tables 10.3.1 and 10.3.2 for the situation of the node; T3583 never more than 30 minutes. -/
abbrev smTimersHaveTheirValue : Rule TimerGiven where
  sources := [⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := smTimerRows.any (·.fits x) = true
  demands x := (smTimerRows.all fun r => !r.fits x || r.allows x) = true
  respected := ⟨[(nbN1, false), (inWbCe, true)], "T3580", 24000⟩
  broken := ⟨[(nbN1, false), (inWbCe, true)], "T3580", 16000⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smTimersHaveTheirValue.watch : Watch smTimersHaveTheirValue where read := timersGiven

/-- A MUSIM UE that asked for the release of the signalling connection may give T3517 a value from 250 ms to 15 s, and T3540, outside NB-N1 and WB-N1 mode, one from 250 ms to 10 s; a UE that starts T3540 on a reject cause that makes it search another network or cell may give it a lower value than the table. -/
abbrev timersMayBeShorter : Rule TimerGiven where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := timerOptions.any (·.fits x) = true
  demands x := (timerOptions.any fun r => r.fits x && r.allows x) = true
  respected := ⟨[(musimRelease, true)], "T3517", 250⟩
  broken := ⟨[(musimRelease, true)], "T3517", 16000⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersMayBeShorter.watch : Watch timersMayBeShorter where read := timersGiven

theorem mmTimers_apart_smTimers : Apart mmTimersHaveTheirValue smTimersHaveTheirValue := ⟨fun x h k => by
  simp only [List.any_eq_true, TimerRow.fits, Bool.and_eq_true, beq_iff_eq] at h k
  obtain ⟨r, hr, ⟨h, _⟩, _⟩ := h
  obtain ⟨s, hs, ⟨k, _⟩, _⟩ := k
  have a : (mmTimerRows.all fun r => smTimerRows.all fun s => r.timer != s.timer) = true := by decide +kernel
  have b := List.all_eq_true.mp (List.all_eq_true.mp a r hr) s hs
  simp [h, k] at b⟩
theorem smTimers_apart_options : Apart smTimersHaveTheirValue timersMayBeShorter := ⟨fun x h k => by
  simp only [List.any_eq_true, TimerRow.fits, Bool.and_eq_true, beq_iff_eq] at h k
  obtain ⟨r, hr, ⟨h, _⟩, _⟩ := h
  obtain ⟨s, hs, ⟨k, _⟩, _⟩ := k
  have a : (smTimerRows.all fun r => timerOptions.all fun s => r.timer != s.timer) = true := by decide +kernel
  have b := List.all_eq_true.mp (List.all_eq_true.mp a r hr) s hs
  simp [h, k] at b⟩

/-! ## The serving network name -/

/-- The node is served by this network: three digits of MCC, then those of the MNC, as ASCII octets. -/
def servedByCodes (digits : Octets) : Act := { verb := "is served by the network of codes", about := digits }
/-- The NID of the serving SNPN, in hexadecimal digits as ASCII octets. Said of a node that operates in SNPN access operation mode. -/
def servedByNid (digits : Octets) : Act := { verb := "is served by the SNPN of NID", about := digits }
/-- The node uses these octets as serving network name, in a key derivation or in AT_KDF_INPUT. -/
def usesServingName (name : Octets) : Act := { verb := "uses as serving network name", about := name }

/-- A serving network name that a node uses, with the digits of the MCC and MNC and, for an SNPN, of the NID of the serving network.
From: 24.501 9.12.1 -/
structure ServingName where
  codes : Octets
  nid : Option Octets
  name : Octets
deriving DecidableEq

/-- 5G:mnc<MNC>.mcc<MCC>.3gppnetwork.org, with a zero before an MNC of two digits, and :<NID> for an SNPN. -/
def servingNameOf (codes : Octets) (nid : Option Octets) : Octets :=
  [53, 71, 58, 109, 110, 99] ++ (if codes.length == 5 then [48] else []) ++ codes.drop 3 ++ [46, 109, 99, 99] ++ codes.take 3 ++ [46, 51, 103, 112, 112, 110, 101, 116, 119, 111, 114, 107, 46, 111, 114, 103]
  ++ ((nid.map fun n => 58 :: n).getD [])
def hexadecimalDigits (o : Octets) : Bool := o.all fun c => (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 70)

/-- The serving network name is, without a terminating null character and in at most 1020 octets, the service code 5G, a colon, and the identifier of the serving network: its MNC in three digits, its MCC and the fixed labels, then, for an SNPN, a colon and the eleven hexadecimal digits of its NID. -/
abbrev servingNameWritten : Rule ServingName where
  sources := [⟨"24.501", "9.12.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "network"]
  applies x := x.codes.length = 5 ∨ x.codes.length = 6
  demands x := x.name = servingNameOf x.codes x.nid ∧ x.name.length ≤ 1020 ∧ (x.nid.all fun n => n.length == 11 && hexadecimalDigits n) = true
  respected := ⟨[50, 51, 52, 49, 53], some [49, 50, 51, 52, 53, 54, 65, 66, 67, 68, 69], [53, 71, 58, 109, 110, 99, 48, 49, 53, 46, 109, 99, 99, 50, 51, 52, 46, 51, 103, 112, 112, 110, 101, 116, 119, 111, 114, 107, 46, 111, 114, 103, 58, 49, 50, 51, 52, 53, 54, 65, 66, 67, 68, 69]⟩
  broken := ⟨[50, 51, 52, 49, 53], none, [53, 71, 58, 109, 110, 99, 49, 53, 46, 109, 99, 99, 50, 51, 52, 46, 51, 103, 112, 112, 110, 101, 116, 119, 111, 114, 107, 46, 111, 114, 103]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The names that the nodes use, with the network said last and its NID, if any. -/
def servingNames (es : List Event) : List (Nat × ServingName) :=
  (nodesOf isUe es ++ nodesOf isNetwork es).flatMap fun l =>
    (l.foldl (fun (s : Octets × Option Octets × List (Nat × ServingName)) (n, _, k, a) =>
      if k == .fact && a.verb == (servedByCodes []).verb then (a.about, none, s.2.2)
      else if k == .fact && a.verb == (servedByNid []).verb then (s.1, some a.about, s.2.2)
      else if k == .deed && a.verb == (usesServingName []).verb then (s.1, s.2.1, (n, ⟨s.1, s.2.1, a.about⟩) :: s.2.2) else s) ([], none, [])).2.2.reverse
def servingNameWritten.watch : Watch servingNameWritten where read := servingNames

/-! ## The messages of the UE policy delivery protocol -/

/-- A message of the UE policy delivery protocol that the UE or the PCF sends, in a payload container.
From: 24.501 D.5
Differs: FiveG.Nas.WrittenMessage, a whole NAS message with its header, between the UE and the AMF -/
structure UePolicySent where
  byUe : Bool
  octets : Octets
deriving DecidableEq

/-- The messages of D.5: type, whether the UE sends it, its mandatory elements, and its optional IEs with the least and greatest length of their contents. The lengths of the mandatory elements are in the rules on D.6. -/
def policyTable : List (Nat × Bool × List MmPart × List (Nat × Nat × Nat)) := [
  (1, false, [.long "D.6.2"], [(0x42, 1, 3), (0x70, 0, 65530)]),
  (2, true, [], []),
  (3, true, [.long "D.6.3"], []),
  (4, true, [.long "D.6.4", .short "D.6.5"], [(0x41, 16, 240)])]
/-- The least and greatest length of the contents of the mandatory elements. -/
def policyLengths : List (String × Nat × Nat) := [("D.6.2", 9, 65531), ("D.6.3", 9, 65531), ("D.6.4", 0, 65529), ("D.6.5", 1, 3)]
def UePolicySent.pti (x : UePolicySent) : Nat := octetAt x.octets 0
def UePolicySent.type (x : UePolicySent) : Nat := octetAt x.octets 1
def UePolicySent.row (x : UePolicySent) : Option (Nat × Bool × List MmPart × List (Nat × Nat × Nat)) := if x.octets.length < 2 then none else policyTable.find? (·.1 == x.type)
/-- The mandatory elements are there with their length, and what follows is whole IEs of the table. -/
def UePolicySent.follows (x : UePolicySent) : Bool := x.row.any fun (_, side, parts, optional) =>
  let (es, r) := mmTake parts (x.octets.drop 2)
  let ies := iesWith [] r.length r
  side == x.byUe && x.octets.length ≤ 65535 && es.map (·.1) == parts.map (fun | .long c => c | .short c => c | _ => "")
  && es.all (fun (c, o) => (policyLengths.lookup c).any fun (a, b) => a ≤ o.length && o.length ≤ b)
  && ies.all (fun (i, o) => optional.any fun (j, a, b) => i == j && a ≤ o.length && o.length ≤ b)
  && (ies.map fun (i, o) => o.length + (if i == 0x70 then 3 else 2)).sum == r.length

/-- The messages of the UE policy delivery protocol of this annex go in the direction of their definition, and have the PTI, the message type, the mandatory elements of their table with their lengths, then only the optional IEs of their table with their lengths, in at most 65535 octets. -/
abbrev policyMessagesFollowTheirTable : Rule UePolicySent where
  sources := [⟨"24.501", "D.5.1.1"⟩, ⟨"24.501", "D.5.2.1"⟩, ⟨"24.501", "D.5.3.1"⟩, ⟨"24.501", "D.5.4.1"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.row.isSome = true
  demands x := x.follows = true
  respected := ⟨true, [0x80, 0x02]⟩
  broken := ⟨true, [0x80, 0x03, 0x00]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- A UE STATE INDICATION, which the UE sends of itself, has a PTI from 01H to 77H; every message of the protocol has an assigned PTI, from 01H to 77H or from 80H to FEH. -/
abbrev policyPtiInRange : Rule UePolicySent where
  sources := [⟨"24.501", "D.1.2"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.row.isSome = true
  demands x := (1 ≤ x.pti ∧ x.pti ≤ 0x77) ∨ (x.type ≠ 4 ∧ 0x80 ≤ x.pti ∧ x.pti ≤ 0xfe)
  respected := ⟨true, [0x80, 0x02]⟩
  broken := ⟨true, [0x80, 0x04, 0x00, 0x00, 0x01, 0x00]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel

/-- The policy delivery messages in the NAS messages that the nodes send: those of the payload container of an UL or DL NAS TRANSPORT of type 5, and of a REGISTRATION REQUEST. -/
def policySent (es : List Event) : List (Nat × UePolicySent) :=
  let of (side : Act) (b : Bool) := (nodesOf side es).flatMap fun l => l.flatMap fun (n, _, s, a) => if s == .deed && a.verb == "sends" then
    let m := plainOf a.about; let t := octetAt m 2
    let o : Option Octets := if t == 0x67 || t == 0x68 then (if octetAt m 3 % 16 == 5 then some ((m.drop 6).take (octetAt m 4 * 256 + octetAt m 5)) else none)
      else if t == 0x41 then (let ies := ((containerOf m).bind (heldRequest m)).getD m |>.ies; if ((ies.lookup 0x80).map (octetAt · 0)) == some 5 then ies.lookup 0x7b else none) else none
    (o.map fun o => (n, (⟨b, o⟩ : UePolicySent))).toList else []
  of isUe true ++ of isNetwork false
def policyMessagesFollowTheirTable.watch : Watch policyMessagesFollowTheirTable where read := policySent
def policyPtiInRange.watch : Watch policyPtiInRange where read := policySent

/-! ## The octets of the UE security capability -/

def noEutraAlgorithm := fact "without any security algorithm for access stratum security over E-UTRA connected to 5GCN"

/-- The contents of a UE security capability IE that a node writes, and what is known then.
From: 24.501 9.11.3.54 -/
structure CapabilityWritten where
  byUe : Bool
  facts : Facts
  octets : Octets
deriving DecidableEq

/-- The optional octets of a UE security capability come by pairs: octet 6 with octet 5, octet 8 with octet 7, octet 10 with octet 9, and none of a pair without those before it. The UE writes none after octet 6, and neither octet 5 nor 6 when it supports no security algorithm over E-UTRA connected to 5GCN; the network that writes octets after the sixth writes these two then also. -/
abbrev capabilityOctetsPaired : Rule CapabilityWritten where
  sources := [⟨"24.501", "9.11.3.54"⟩]
  strength := .must
  actors := ["UE", "AMF", "network"]
  applies _ := True
  demands x := x.octets.length ∈ [2, 4, 6, 8] ∧ (x.byUe = true → x.octets.length ≤ 4) ∧ (x.byUe = true ∧ x.facts.lookup noEutraAlgorithm = some true → x.octets.length = 2)
  respected := ⟨true, [(noEutraAlgorithm, true)], [0xe0, 0xe0]⟩
  broken := ⟨true, [(noEutraAlgorithm, true)], [0xe0, 0xe0, 0xe0, 0xe0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The UE security capabilities in the messages that the nodes send. -/
def capabilitiesWritten (es : List Event) : List (Nat × CapabilityWritten) :=
  let of (side : Act) (b : Bool) : List (Nat × CapabilityWritten) := (nodesOf side es).flatMap fun l => (momentsOf l).flatMap fun m => m.deeds.flatMap fun (n, d, a) =>
    if d && a.verb == "sends" then ((mmElementsOfMessage a.about).filter (·.1 == "9.11.3.54")).map fun (_, o, _) => (n, (⟨b, m.before.facts.filter (·.1 == noEutraAlgorithm), o⟩ : CapabilityWritten)) else []
  of isUe true ++ of isNetwork false
def capabilityOctetsPaired.watch : Watch capabilityOctetsPaired where read := capabilitiesWritten

end FiveG.Nas
