import FiveG.NrRrc.MbsMcch

/-! The MBS Interest Indication (38.331 5.9.4): which frequencies and services count, when the UE sends it, and what it holds.

**A frequency or a service of interest** is an item of `failItem`, for the list of the message where it belongs, with the number ("interest", n), a higher one for a greater interest. A frequency also has the value by which the message names it: ("absoluteFrequencySSB", v) for a serving one, if it applies, ("ARFCN-ValueNR", v), as in SIB21 or the USD, for the others. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc inSib1 interestedInBroadcast)

/-! ## Frequencies and services of interest -/

/-- Causes: the UE looks whether this frequency, or this service, is of interest. Facts of this turn: it receives, or is interested to receive via a broadcast MRB, at least one MBS session, and it is ongoing or about to start; for at least one of these sessions, SIB21 of the PCell or of a non-serving cell maps the frequency to an MBS FSAI of its USD; SIB21 does not have the frequency and the USD has it; a band combination of the supportedBandCombinationList that the UE sent has the frequency. -/
def mbsWeighsFrequency (f : String) : Act := meetsInRrc "determination of the MBS frequencies of interest" f
def mbsWeighsService (s : String) : Act := meetsInRrc "determination of the MBS services of interest" s
def mbsWantsSession := fact "receiving, or interested to receive via a broadcast MRB, the session"
def mbsSessionNear := fact "with the session ongoing or about to start"
def mbsMapped := fact "with an MBS FSAI of the USD of the session mapped to the frequency in SIB21"
def mbsOnlyInUsd := fact "with the frequency absent from SIB21 but indicated in the USD of the session"
def mbsInBands := fact "with the frequency in a band combination of its supportedBandCombinationList"
def mbsFrequencyCounts := considering "the frequency" "one of the MBS frequencies of interest"
/-- The UE takes a frequency as one of the MBS frequencies of interest if all of these hold, and otherwise not: at least one MBS session that it receives, or is interested to receive via a broadcast MRB, is ongoing or about to start; for at least one of these sessions, SIB21 of the PCell or of a non-serving cell maps this frequency to an MBS FSAI of the USD of the session, or SIB21 does not have the frequency and the USD of the session does; and at least one band combination of the supportedBandCombinationList in its UE-NR-Capability has this frequency. -/
abbrev mbsFrequencies : Rule (RrcDeed [mbsFrequencyCounts]) where
  sources := [⟨"38.331", "5.9.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (mbsWeighsFrequency x.cause.value) = true
  demands x := x.done = (x.is mbsWantsSession && x.is mbsSessionNear && (x.is mbsMapped || x.is mbsOnlyInUsd) && x.is mbsInBands)
  respected := siOn (mbsWeighsFrequency "630000") mbsFrequencyCounts [mbsWantsSession, mbsSessionNear, mbsOnlyInUsd, mbsInBands]
  broken := siOn (mbsWeighsFrequency "630000") mbsFrequencyCounts [mbsWantsSession, mbsSessionNear, mbsMapped]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsFrequencies.watch : Watch mbsFrequencies where read := rrcDeeds [mbsFrequencyCounts]

/-- Facts: SIB21 of the PCell has an MBS FSAI of the USD of the service for a frequency that is of interest; it gives no frequency for the service, and a frequency of interest is in the USD. -/
def mbsServiceMapped := fact "with an MBS FSAI of the USD of the service in SIB21 of the PCell for an MBS frequency of interest"
def mbsServiceInUsd := fact "without a frequency for the service in SIB21 of the PCell, but with one in its USD"
def mbsServiceCounts := considering "the MBS service" "one of the MBS services of interest"
/-- The UE takes an MBS service as one of the MBS services of interest if all of these hold, and otherwise not: it receives it, or is interested to receive it, via a broadcast MRB; its session is ongoing or about to start; and SIB21 of the PCell has an MBS FSAI of the USD of the service for one of the MBS frequencies of interest, or gives no frequency for the service while its USD has it. -/
abbrev mbsServices : Rule (RrcDeed [mbsServiceCounts]) where
  sources := [⟨"38.331", "5.9.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (mbsWeighsService x.cause.value) = true
  demands x := x.done = (x.is mbsWantsSession && x.is mbsSessionNear && (x.is mbsServiceMapped || x.is mbsServiceInUsd))
  respected := siOn (mbsWeighsService "1") mbsServiceCounts [mbsWantsSession, mbsSessionNear, mbsServiceMapped]
  broken := siOn (mbsWeighsService "1") mbsServiceCounts [mbsWantsSession, mbsServiceMapped]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsServices.watch : Watch mbsServices where read := rrcDeeds [mbsServiceCounts]

/-! ## When the UE sends the indication -/

/-- Cause: one of the occasions that 5.9.4.2 names, or another one, makes the UE think of the procedure. Facts: the PCell provides SIB21; it provides nonServingCellMII in SIB1; SIB20 is provided for the PCell or an SCell. -/
def mbsOccasion := meetsInRrc "occasion for an MBS Interest Indication"
def mbsStarts := initiates "5.9.4"
def mbsSib21 := fact "with SIB21 provided by the PCell"
def mbsMii := sibHas inSib1 "nonServingCellMII"
def mbsSib20 := fact "with SIB20 provided for the PCell or for the SCell"
/-- An MBS capable UE in RRC_CONNECTED may start the MBS Interest Indication. The text names several cases, and does not limit it to them. -/
abbrev mbsMayIndicate : Rule (RrcDeed [mbsStarts]) where
  sources := [⟨"38.331", "5.9.4.1"⟩, ⟨"38.331", "5.9.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.cause = mbsOccasion ∧ x.inState connectedState = true ∧ x.is mbsCapable = true
  demands x := x.done = true
  respected := siOn mbsOccasion mbsStarts [inRrc connectedState, mbsCapable]
  broken := siOn mbsOccasion mbsStarts [inRrc connectedState, mbsCapable] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMayIndicate.watch : Watch mbsMayIndicate where read := rrcDeeds [mbsStarts]

/-- MBSInterestIndication is sent only in RRC_CONNECTED and after AS security is activated. -/
abbrev mbsAfterSecurity : Rule (RrcDeed [submission mbsInterestIndication]) where
  sources := [⟨"38.331", "5.9.4.1"⟩, ⟨"38.331", "5.9.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.inState connectedState = true ∧ x.is asSecurityOn = true
  respected := siOn mbsOccasion (submitsNamed mbsInterestIndication) [inRrc connectedState, asSecurityOn]
  broken := siOn mbsOccasion (submitsNamed mbsInterestIndication) [inRrc connectedState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAfterSecurity.watch : Watch mbsAfterSecurity where read := rrcDeeds [submission mbsInterestIndication]

/-- Facts: the UE has sent an MBSInterestIndication since it last entered RRC_CONNECTED; since the last one that it sent to a PCell providing this, it connected to a PCell that does not provide it: "SIB21", "nonServingCellMII"; for "SIB20", and was given no SIB20 for an SCell either. -/
def mbsSent := fact "having sent an MBSInterestIndication since it last entered RRC_CONNECTED"
def mbsPassed (what : String) : Act := { verb := "connected, since its last MBSInterestIndication, to a PCell not providing", name := what }
/-- Facts on what has changed since the last MBSInterestIndication. -/
def mbsDiffers (what : String) : Act := { verb := "has, since its last MBSInterestIndication, a change of", name := what }
def mbsDifferences := ["the set of MBS broadcast frequencies of interest, compared with mbs-FreqList", "the set of frequencies of interest for the reception on a non-serving cell, compared with freqInfoMBS", "the subcarrier spacing or the CFR information for the reception on a non-serving cell",
  "the knowledge of the subcarrier spacing and the CFR information of the non-serving cell, acquired and not yet reported", "the prioritisation of the indicated MBS broadcast frequencies over unicast bearers and multicast MRBs"]
def mbsServicesDiffer := "the set of MBS broadcast services of interest, compared with mbs-ServiceList"
def mbsFreqList := "mbs-FreqList"
def mbsServiceList := "mbs-ServiceList"
def mbsOtherList := "freqInfoMBS"
def mbsAnyOf (list : String) : SiCase := fun x => failItems x list != []
def mbsProvided : SiCase := fun x => x.is mbsSib21 || x.is mbsMii
def mbsFresh : SiCase := fun x => x.isNot mbsSent || (x.is mbsSib21 && x.is (mbsPassed "SIB21")) || (x.is mbsMii && x.is (mbsPassed "nonServingCellMII"))
def mbsSendsNow : SiCase := fun x => mbsProvided x && if mbsFresh x then mbsAnyOf mbsFreqList x || mbsAnyOf mbsOtherList x else mbsDifferences.any (fun d => x.is (mbsDiffers d)) || (x.is mbsSib20 && (x.is (mbsPassed "SIB20") || x.is (mbsDiffers mbsServicesDiffer)))
def mbsSendCases : List (Act × SiCase) := [(siAcquires "SIB21", fun x => mbsProvided x && x.is mbsSib21 && x.isNot (siHolds "SIB21")), (submission mbsInterestIndication, mbsSendsNow)]
/-- Having started the procedure, when the PCell provides SIB21, or nonServingCellMII in SIB1, the UE makes sure that it has a valid version of SIB21, if the PCell has it, and sends MBSInterestIndication in these cases and no other. When the PCell provides neither, it does neither.
    First case: it has sent none since it last entered RRC_CONNECTED, or, since the last one sent to a PCell providing SIB21, or nonServingCellMII, which this PCell provides, it connected to a PCell that does not. It then sends the message if the set of MBS broadcast frequencies of interest, those of a non-serving cell included, is not empty.
    Otherwise it sends the message if, since the last one, there is a change of the set of MBS broadcast frequencies of interest, of the set for the reception on a non-serving cell, of the subcarrier spacing or the CFR information there, or of the prioritisation of the indicated frequencies over unicast bearers and multicast MRBs, or if it has since acquired this spacing and CFR information without having reported them.
    Without any of these, and if SIB20 is provided for the PCell or the SCell, it sends it if it has since connected to a PCell without SIB20 and was given none for an SCell, or if the set of MBS broadcast services of interest differs from mbs-ServiceList. -/
abbrev mbsSendsWhen : Rule (RrcDeed (mbsSendCases.map (·.1))) where
  sources := [⟨"38.331", "5.9.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier mbsStarts = true ∧ siInCases x mbsSendCases
  demands x := x.done = siDue x mbsSendCases
  respected := siAfterDeeds (siOn mbsOccasion (submitsNamed mbsInterestIndication) [inRrc connectedState, asSecurityOn, mbsSib21, failItem mbsFreqList "630000" [("interest", 2)]]) [mbsStarts]
  broken := siAfterDeeds (siOn mbsOccasion (submitsNamed mbsInterestIndication) [inRrc connectedState, asSecurityOn, mbsSib21, mbsSent, failItem mbsFreqList "630000" [("interest", 2)]]) [mbsStarts]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsSendsWhen.watch : Watch mbsSendsWhen where read := rrcDeeds (mbsSendCases.map (·.1))

/-- Cause: the UE acquires from a non-serving cell the CFR information and the subcarrier spacing of the broadcast there. Fact: it did not have them when it sent its last MBSInterestIndication. -/
def mbsLearnsCfr := meetsInRrc "acquisition of the CFR information and subcarrier spacing for MBS broadcast on a non-serving cell"
def mbsSentWithout := fact "having sent its last MBSInterestIndication without the CFR information and subcarrier spacing of the non-serving cell"
/-- If the UE did not have the CFR information and the subcarrier spacing for the reception on a non-serving cell when it sent its indication, it sends another one after it has acquired them from this cell. -/
abbrev mbsSendsAgain : Rule (RrcDeed [submission mbsInterestIndication]) where
  sources := [⟨"38.331", "5.9.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = mbsLearnsCfr ∧ x.is mbsSentWithout = true ∧ x.inState connectedState = true
  demands x := x.done = true
  respected := siOn mbsLearnsCfr (submitsNamed mbsInterestIndication) [inRrc connectedState, asSecurityOn, mbsSentWithout]
  broken := siOn mbsLearnsCfr (submitsNamed mbsInterestIndication) [inRrc connectedState, mbsSentWithout] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsSendsAgain.watch : Watch mbsSendsAgain where read := rrcDeeds [submission mbsInterestIndication]

/-! ## What the indication holds -/

/-- Facts: the UE prioritises the reception of all indicated MBS frequencies over that of any unicast bearer and multicast MRB; it has acquired cfr-InfoMBS and subcarrierSpacing for the reception on the non-serving cell. -/
def mbsPrefers := fact "prioritising all indicated MBS frequencies over any unicast bearer and multicast MRB"
def mbsCfrKnown := fact "with cfr-InfoMBS and subcarrierSpacing acquired for MBS broadcast on the non-serving cell"
def mbsListed : SiCase := fun x => x.is (siHolds "SIB21") && mbsAnyOf mbsFreqList x
def mbsOtherListed : SiCase := fun x => x.is mbsMii && mbsAnyOf mbsOtherList x
def mbsContentFields : List FailField :=
  [(mbsFreqList, mbsListed, failAny), ("mbs-Priority", fun x => mbsListed x && x.is mbsPrefers, failAny), (mbsServiceList, fun x => mbsListed x && x.is mbsSib20 && mbsAnyOf mbsServiceList x, failAny), (mbsOtherList, mbsOtherListed, failAny),
   ("cfr-InfoMBS", fun x => mbsOtherListed x && x.is mbsCfrKnown, failAny), ("subcarrierSpacing", fun x => mbsOtherListed x && x.is mbsCfrKnown, failAny)]
/-- The name of an item in the message. -/
def mbsNameOf (m : RrcMessage) : String := (m.get "absoluteFrequencySSB").getD ((m.get "ARFCN-ValueNR").getD m.name)
/-- A list of the message, when it is there, has all the items of interest, the one of greatest interest first. -/
def mbsInOrder {l : List Act} (x : RrcDeed l) (list : String) : Bool :=
  let items := failItems x list
  x.sent.all list == [] || measTop items.length (items.map fun m => (mbsNameOf m, (m.number "interest").getD 0)) (x.sent.all list)
/-- MBSInterestIndication has each of these fields in its case, and not otherwise.
    If the UE has a valid version of SIB21 for the PCell and the set of MBS frequencies of interest is not empty: mbs-FreqList with these frequencies, in decreasing order of interest, a serving one by its absoluteFrequencySSB if applicable, the others by the ARFCN-ValueNR of SIB21 or of the USD; mbs-Priority if it prioritises the reception of all of them over any unicast bearer and multicast MRB; and, if SIB20 is provided for the PCell or the SCell, mbs-ServiceList with the MBS services of interest in decreasing order of interest.
    If the PCell provides nonServingCellMII in SIB1 and the set of frequencies for the reception on a non-serving cell is not empty: freqInfoMBS, and, if the UE has acquired them, cfr-InfoMBS and subcarrierSpacing. -/
abbrev mbsContent : Rule (RrcDeed [submission mbsInterestIndication]) where
  sources := [⟨"38.331", "5.9.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := failHolds x mbsContentFields = true ∧ mbsInOrder x mbsFreqList = true ∧ mbsInOrder x mbsServiceList = true
  respected := siOn mbsOccasion (submitsRrc { name := mbsInterestIndication, fields := [(mbsFreqList, "630000"), (mbsFreqList, "620000")] }) [inRrc connectedState, asSecurityOn, siHolds "SIB21", failItem mbsFreqList "n78" [("interest", 1)] [("absoluteFrequencySSB", "620000")], failItem mbsFreqList "n77" [("interest", 2)] [("ARFCN-ValueNR", "630000")]]
  broken := siOn mbsOccasion (submitsRrc { name := mbsInterestIndication, fields := [(mbsFreqList, "620000")] }) [siHolds "SIB21", mbsPrefers, failItem mbsFreqList "n78" [("interest", 1)] [("absoluteFrequencySSB", "620000")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsContent.watch : Watch mbsContent where read := rrcDeeds [submission mbsInterestIndication]

/-! ## The pairs and the subject -/

def mbsExample (cause : Act) : RrcDeed [submission mbsInterestIndication] := siOn cause (submitsNamed mbsInterestIndication) [inRrc connectedState, asSecurityOn, mbsSentWithout]
def mbsAfterSecurity_with_mbsSendsAgain : Agree mbsAfterSecurity mbsSendsAgain := ⟨mbsExample mbsLearnsCfr, by decide +kernel⟩
def mbsAfterSecurity_with_mbsContent : Agree mbsAfterSecurity mbsContent := ⟨mbsExample mbsLearnsCfr, by decide +kernel⟩
def mbsSendsAgain_with_mbsContent : Agree mbsSendsAgain mbsContent := ⟨mbsExample mbsLearnsCfr, by decide +kernel⟩
/-- A UE finds a frequency and a service of interest, tells the network, then learns the CFR information of a non-serving cell. -/
def mbsInterestScenario : List Event := siCourse
  [siPlain (mbsWeighsFrequency "630000") [inRrc connectedState, asSecurityOn, mbsCapable, mbsSib21, mbsWantsSession, mbsSessionNear, mbsMapped, mbsInBands] [mbsFrequencyCounts] ++ siPlain (mbsWeighsService "1") [mbsServiceMapped] [mbsServiceCounts] ++
   siPlain mbsOccasion [siHolds "SIB21", failItem mbsFreqList "n77" [("interest", 2)] [("ARFCN-ValueNR", "630000")]] [mbsStarts, submitsRrc { name := mbsInterestIndication, fields := [(mbsFreqList, "630000")] }] ++
   siPlain mbsLearnsCfr [mbsSent, mbsSentWithout] [submitsRrc { name := mbsInterestIndication, fields := [(mbsFreqList, "630000")] }]]
def mbsInterestSubject : Subject where
  title := "MBS Interest Indication"
  members := [⟨mbsFrequencies.watch⟩, ⟨mbsServices.watch⟩, ⟨mbsMayIndicate.watch⟩, ⟨mbsAfterSecurity.watch⟩, ⟨mbsSendsWhen.watch⟩, ⟨mbsSendsAgain.watch⟩, ⟨mbsContent.watch⟩]
  scenario := mbsInterestScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
