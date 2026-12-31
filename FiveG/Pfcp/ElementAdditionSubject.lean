import FiveG.Pfcp.ElementAdditions
import FiveG.Pfcp.ElementPairs
import FiveG.Pfcp.SessionScenarios

/-! The rules of `ElementAdditions.lean` held together, with the pairs that no example settles. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

def notes (node : String) (a : ElementAct) (n : Nat) : Event := FiveG.Gtpu.say n (n * 1000) node a

/-- An SMF sets up a session in which the UPF chooses an F-TEID, counts packets after a pause and reports who joins an IP multicast flow; it says what its volume threshold means, and asks for both GTP-U families. The UPF returns the F-TEID, waits before it counts, measures delays, tells once of the packets that it discards, and reports the volume and then the join. Then it accepts the PFDs of one application out of two. -/
def elementAdditionCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 7 [ie 186 [2], group 1 [pdrId 1, ie 29 [0, 0, 0, 9], group 2 [fromSide 0, ie 21 [5]], ie 95 [0], farId 1, ie 81 [0, 0, 0, 1], ie 81 [0, 0, 0, 2]], far 1 2 [group 4 [towards 1]], far 2 4 [barId 1], group 85 [barId 1, ie 140 [9]],
    group 6 [ie 81 [0, 0, 0, 1], ie 62 [2], ie 37 [2, 0, 0], ie 31 ([1] ++ octets 8 9), ie 34 ([1] ++ octets 8 5), ie 100 [24]], group 6 [ie 81 [0, 0, 0, 2], ie 62 [4], ie 37 [0, 64, 0]]],
  does "smf" (.meant 34 "the volumes are counted in octets" true), does "smf" (.treatsElement .asksBothGtpuFamilies [.peerGaveBothAddresses] true),
  established 1 7 9 [group 8 [pdrId 1, ie 21 [1, 0, 0, 0, 6, 10, 0, 0, 2]]], does "upf" (.serves .startsTheMeasurement [.urrCreated, .obeysThePause, .sumpcReceived] false),
  notes "upf" (.measuresTheDelays [9, 0] true false), notes "upf" (.measuresTheDelays [1, 0] false true),
  notes "upf" (.meetsTheLimits [4, 4] true false true true), notes "upf" (.meetsTheLimits [4, 4] false false true false), notes "upf" (.meetsTheLimits [4, 4] false false false false),
  report 2 7 [ie 39 [2], group 80 [ie 81 [0, 0, 0, 1], ie 104 [0, 0, 0, 0], ie 63 [2, 0, 0], ie 66 ([63] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5 ++ octets 8 3 ++ octets 8 1 ++ octets 8 2)]], reported 2 9,
  report 3 7 [ie 39 [2], group 80 [ie 81 [0, 0, 0, 2], ie 104 [0, 0, 0, 0], ie 63 [0, 0, 4], group 189 [ie 191 [2, 239, 0, 0, 1], ie 192 [2, 10, 0, 0, 7]]]],
  does "upf" (.pursues .joinReport [1] [239, 0, 0, 1, 10, 0, 0, 7]), reported 3 9,
  goes "smf" "upf" (nodeMessage .pfdManagementRequest 20 [group 58 [ie 24 [1], group 59 [ie 61 [1, 0, 0, 1, 7]]], group 58 [ie 24 [2], group 59 [ie 61 [1, 0, 0, 1, 0]]]]),
  goes "upf" "smf" (nodeMessage .pfdManagementResponse 20 [causeIs 3, group 397 [ie 24 [2], ie 19 [69]]])])

def elementAdditionSubject : Subject where
  title := "PFCP: what single clauses ask besides"
  members := [⟨fieldsNeedTheirFlag.watch⟩, ⟨furtherValuesAreAsTheTextWants.watch⟩, ⟨volumesAreCountedInOctets.watch⟩, ⟨bothGtpuFamiliesMayBeAsked.watch⟩, ⟨assignedFteidHasTheAddressesAsked.watch⟩,
    ⟨sumpcStopsNewMeasurements.watch⟩, ⟨delaysAreMeasuredAsAsked.watch⟩, ⟨packetsAreCountedWhenAsked.watch⟩, ⟨joinReportHasItsTrigger.watch⟩,
    ⟨bufferingParametersAreInABar.watch⟩, ⟨discardIsToldOnceALimitIsExceeded.watch⟩, ⟨partialPfdAnswerSaysWhatFailed.watch⟩]
  scenario := elementAdditionCourse
  together := Or.inr (by decide +kernel)

/-! ## Pairs -/

theorem furtherRows_new : ∀ r ∈ furtherMustRows, r ∉ allMustRows := by decide +kernel
theorem further_values : Apart valuesAreAsTheTextWants furtherValuesAreAsTheTextWants := ⟨fun _ h k => furtherRows_new _ k.1 h.1⟩
theorem volumeMeanings_new : ∀ m ∈ volumeMeanings, m ∉ allMeanings := by decide +kernel
theorem volumes_meanings : Apart elementsMeanWhatTheTextSays volumesAreCountedInOctets := ⟨fun _ h k => volumeMeanings_new _ k h⟩
theorem starts_sumpc : Apart newUrrStartsItsMeasurement sumpcStopsNewMeasurements := ⟨fun _ h k => h.2.2 (k _ (by decide))⟩

/-- The URR is predefined and counts packets. -/
def counted_predefined : Agree packetsAreCountedWhenAsked reportMayHaveAPredefinedUrr := ⟨{ report := [(81, [128, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [2, 0, 0]), (66, [63] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5 ++ octets 8 3 ++ octets 8 1 ++ octets 8 2)], urr := some [(62, [2]), (100, [16])], sequence := some 1, packets := true }, by decide +kernel⟩
/-- The start of traffic is reported with counters at zero. -/
def counted_event : Agree packetsAreCountedWhenAsked eventReportsHaveNoMeasurement := ⟨{ report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [16, 0, 0]), (66, 63 :: List.replicate 48 0)], urr := some [(62, [2]), (100, [16])], sequence := some 1, packets := true }, by decide +kernel⟩
/-- The report answers a query. -/
def counted_query : Agree packetsAreCountedWhenAsked queryReferenceComesBack := ⟨{ report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [128, 0, 0]), (66, [63] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5 ++ octets 8 3 ++ octets 8 1 ++ octets 8 2), (125, [0, 0, 0, 5])], urr := some [(62, [2]), (100, [16])], sequence := some 1, reference := some [0, 0, 0, 5], packets := true }, by decide +kernel⟩

end FiveG.Pfcp
