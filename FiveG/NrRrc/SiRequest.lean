import FiveG.NrRrc.SiAcquisition

/-! How a UE asks for system information on demand: SI messages, SI messages for positioning, SIB1 (38.331 5.2.2.3.3, 5.2.2.3.3a, 5.2.2.3.3b, 5.2.2.3.4). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)
open FiveG.NrIdle (inRrc inSib1)

/-! ## 5.2.2.3.3 and 5.2.2.3.3a: SI messages on demand -/

/-- Cause: the UE has to ask for SI messages that are not broadcast: those that it requires to operate in the cell (`siForCell`), or those that its upper layers require for positioning (`siForPositioning`). -/
def siNeedsRequest (purpose : String) : Act := meetsInRrc "need to request SI messages that are not broadcast" purpose
def siForCell := "to operate within the cell"
def siForPositioning := "for positioning operations"
def siSulChosen := fact "meeting the criteria of 38.321 5.1.1 to select supplementary uplink"
def siNulChosen := fact "meeting the criteria of 38.321 5.1.1 to select normal uplink"
/-- Fact: the criteria of 38.321 5.1.1e for Msg1 repetition are met for this configuration. -/
def siRepeats (config : String) : Act := (fact "meeting the criteria of 38.321 5.1.1e to apply MSG1 repetition").of (FiveG.Gtpu.pack config)
def siRedCapBwp := sibHas inSib1 "initialUplinkBWP-RedCap in UplinkConfigCommonSIB"
/-- The configuration of SIB1 whose preambles and resources the UE uses, the first that fits in the order of the text; `none` when it has to send RRCSystemInfoRequest. `p`: the beginning of the names, `si-` or `posSI-`. -/
def siRequestConfig (p : String) (x : RrcDeed []) : Option String :=
  let there (f : String) := x.is (sibHas inSib1 f)
  let apart := siEitherRedCap x && x.is siRedCapBwp
  let sulRep := p ++ "RequestConfigSUL-MSG1-Repetition"; let redRep := p ++ "RequestConfigRedCap-MSG1-Repetition"; let sul := p ++ "RequestConfigSUL"
  let red := p ++ "RequestConfigRedCap"; let rep := p ++ "RequestConfigMSG1-Repetition"; let plain := p ++ "RequestConfig"
  if there sulRep && x.is siSulChosen && x.is (siRepeats sulRep) then some sulRep
  else if apart && there redRep && x.is siNulChosen && x.is (siRepeats redRep) then some redRep
  else if there sul && x.is siSulChosen then some sul
  else if apart && there red && x.is siNulChosen then some red
  else if !apart && there rep && x.is siNulChosen && x.is (siRepeats rep) then some rep
  else if !apart && there plain && x.is siNulChosen then some plain
  else none
/-- Deed: the UE has lower layers start Random Access on this uplink with the preambles and resources of this configuration for the SI messages that it asks for, with the applicable number of repetitions where the configuration is for MSG1 repetition. -/
def siPreamble (uplink config : String) : Act := asksLower ("initiate the Random Access procedure on " ++ uplink ++ " with " ++ config)
def siNormal := "normal uplink"
def siSupplementary := "supplementary uplink"
def siRequestConfigs (p : String) : List (String × String) :=
  [(siSupplementary, p ++ "RequestConfigSUL-MSG1-Repetition"), (siNormal, p ++ "RequestConfigRedCap-MSG1-Repetition"), (siSupplementary, p ++ "RequestConfigSUL"), (siNormal, p ++ "RequestConfigRedCap"),
   (siNormal, p ++ "RequestConfigMSG1-Repetition"), (siNormal, p ++ "RequestConfig")]
/-- The ways to ask, and what comes before RRCSystemInfoRequest. None is for a UE with an SDT procedure going on. -/
def siRequestCases (p : String) : List (Act × SiCase) :=
  (siRequestConfigs p).map (fun c => (siPreamble c.1 c.2, fun x => x.isNot sdtOngoing && siRequestConfig p x == some c.2)) ++
  [defaultL1, defaultMacCellGroup, timeAlignmentCommon, ccchConfiguration, submission rrcSystemInfoRequest].map (fun d => (d, fun x => x.isNot sdtOngoing && siRequestConfig p x == none))

/-- Outside SDT, a UE that needs SI messages that are not broadcast asks for them in one way, the first that fits: on supplementary uplink with si-RequestConfigSUL-MSG1-Repetition; for an (e)RedCap UE with a RedCap initial uplink BWP, on normal uplink with si-RequestConfigRedCap-MSG1-Repetition; on supplementary uplink with si-RequestConfigSUL; for such a UE, on normal uplink with si-RequestConfigRedCap; for any other UE, on normal uplink with si-RequestConfigMSG1-Repetition, then with si-RequestConfig. Each needs the configuration in SIB1, the criteria of 38.321 for that uplink, and those for MSG1 repetition where it is named. When none fits, the UE applies the default configurations with timeAlignmentTimerCommon and the CCCH configuration, and submits RRCSystemInfoRequest. -/
abbrev siRequestsSiMessage : Rule (RrcDeed ((siRequestCases "si-").map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.3"⟩, ⟨"38.331", "5.2.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (siNeedsRequest siForCell) ∧ siInCases x (siRequestCases "si-")
  demands x := x.done = siDue x (siRequestCases "si-")
  respected := upon (siNeedsRequest siForCell) (siPreamble siNormal "si-RequestConfig") [inRrc idleState, sibHas inSib1 "si-RequestConfig", siNulChosen]
  broken := upon (siNeedsRequest siForCell) (siPreamble siNormal "si-RequestConfig") [inRrc idleState, sibHas inSib1 "si-RequestConfig", siNulChosen] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siRequestsSiMessage.watch : Watch siRequestsSiMessage where read := rrcDeeds ((siRequestCases "si-").map (·.1))

/-- For the SI messages that upper layers require for positioning, the UE asks in the same order, with the configurations of posSI-SchedulingInfo. -/
abbrev siRequestsPosSiMessage : Rule (RrcDeed ((siRequestCases "posSI-").map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.3a"⟩, ⟨"38.331", "5.2.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (siNeedsRequest siForPositioning) ∧ siInCases x (siRequestCases "posSI-")
  demands x := x.done = siDue x (siRequestCases "posSI-")
  respected := upon (siNeedsRequest siForPositioning) (siPreamble siSupplementary "posSI-RequestConfigSUL") [inRrc idleState, sibHas inSib1 "posSI-RequestConfigSUL", siSulChosen]
  broken := upon (siNeedsRequest siForPositioning) (siPreamble siSupplementary "posSI-RequestConfigSUL") [inRrc idleState, sibHas inSib1 "posSI-RequestConfigSUL", siSulChosen] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siRequestsPosSiMessage.watch : Watch siRequestsPosSiMessage where read := rrcDeeds ((siRequestCases "posSI-").map (·.1))

def siAcknowledged := toldByLower "acknowledgement for the SI request, by preamble or by RRCSystemInfoRequest"
def siTakesAsked := carriesOut "immediate acquisition of the requested SI messages as in 5.2.2.3.2"
/-- When lower layers give the acknowledgement for its SI request, made with a preamble or with RRCSystemInfoRequest, the UE acquires the requested SI messages at once. -/
abbrev siAcquiresWhenAcknowledged : Rule (RrcDeed [siTakesAsked]) where
  sources := [⟨"38.331", "5.2.2.3.3"⟩, ⟨"38.331", "5.2.2.3.3a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after siAcknowledged ∧ x.deed = siTakesAsked
  demands x := x.done = true
  respected := upon siAcknowledged siTakesAsked
  broken := upon siAcknowledged siTakesAsked (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siAcquiresWhenAcknowledged.watch : Watch siAcquiresWhenAcknowledged where read := rrcDeeds [siTakesAsked]

/-- The UE waits for the acknowledgement of a request of SI messages, or of SIB1, made with a preamble or with RRCSystemInfoRequest. -/
def siWaitsByPreamble := fact "waiting for the acknowledgement of an SI request made with a preamble"
def siWaitsByMessage := fact "waiting for the acknowledgement of an SI request made with RRCSystemInfoRequest"
def siWaitsForSib1 := fact "waiting for the acknowledgement of a SIB1 request"
def siReleasesSrb0 := releasing "RLC entity for SRB0"
def siMovedCases : List (Act × SiCase) := [(macReset, siAlways), (siReleasesSrb0, siAll [siWaitsByMessage])]
/-- A UE that re-selects a cell while it waits for the acknowledgement of a request of SI messages or of SIB1 resets MAC. It releases the RLC entity for SRB0 when the request was an RRCSystemInfoRequest, and not for the others. -/
abbrev siMovesWhileWaiting : Rule (RrcDeed (siMovedCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.3"⟩, ⟨"38.331", "5.2.2.3.3a"⟩, ⟨"38.331", "5.2.2.3.3b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after establishmentReselection ∧ (x.is siWaitsByPreamble ∨ x.is siWaitsByMessage ∨ x.is siWaitsForSib1) ∧ siInCases x siMovedCases
  demands x := x.done = siDue x siMovedCases
  respected := upon establishmentReselection siReleasesSrb0 [siWaitsByMessage]
  broken := upon establishmentReselection siReleasesSrb0 [siWaitsByMessage] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMovesWhileWaiting.watch : Watch siMovesWhileWaiting where read := rrcDeeds (siMovedCases.map (·.1))

/-! ## 5.2.2.3.4: the RRCSystemInfoRequest -/

/-- Facts: the UE requires this SI message, to operate in the cell or, by its upper layers, for positioning; its status is notBroadcasting. -/
def siRequires (message : String) : Act := { verb := "requires the SI message", name := message }
def siOffAir (message : String) : Act := { verb := "finds set to notBroadcasting the SI message", name := message }
def siToAsk (known : List Act) : List String := (known.filter fun a => a.verb == (siRequires "").verb && known.contains (siOffAir a.name)).map (·.name)
/-- The list names the messages to ask for, all of them and no other. -/
def siListRight (known : List Act) (m : RrcMessage) (f : String) : Bool := (siToAsk known).all (m.says f) && (m.all f).all (siToAsk known).contains

/-- RRCSystemInfoRequest names, in requested-SI-List, the SI messages that the UE requires to operate in the cell and whose status is notBroadcasting, or, when it is for positioning, in requestedPosSI-List, those that upper layers require and whose status is notBroadcasting. It names all of these, no other, and has only the list of its purpose. -/
abbrev siSystemInfoRequestContent : Rule (RrcDeed [submission rrcSystemInfoRequest]) where
  sources := [⟨"38.331", "5.2.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after (siNeedsRequest siForCell) ∨ x.after (siNeedsRequest siForPositioning)) ∧ x.submits rrcSystemInfoRequest ∧ x.isNot sdtOngoing ∧ x.done = true
  demands x := if x.after (siNeedsRequest siForCell) then siListRight x.known x.sent "requested-SI-List" ∧ ¬ x.sent.has "requestedPosSI-List" else siListRight x.known x.sent "requestedPosSI-List" ∧ ¬ x.sent.has "requested-SI-List"
  respected := upon (siNeedsRequest siForCell) (submitsRrc { name := rrcSystemInfoRequest, fields := [("requested-SI-List", "2")] }) [inRrc idleState, siRequires "2", siOffAir "2", siRequires "3"]
  broken := upon (siNeedsRequest siForCell) (submitsRrc { name := rrcSystemInfoRequest, fields := [("requested-SI-List", "3")] }) [inRrc idleState, siRequires "2", siOffAir "2", siRequires "3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siSystemInfoRequestContent.watch : Watch siSystemInfoRequestContent where read := rrcDeeds [submission rrcSystemInfoRequest]

/-! ## 5.2.2.3.3b: SIB1 on demand -/

def siNeedsSib1 := meetsInRrc "need to request SIB1 as in 5.2.2.3.3b"
/-- Facts: what the UE supports of the od-SIB1-Config of the cell, for the normal uplink, where the bands are in frequencyBandList for TDD and in ul-frequencyBandList of sib1-RequestConfig for FDD, and for the supplementary one. -/
def siOdBand := supporting "a band that od-SIB1-Config lists for the cell, not downlink only"
def siOdEmission := supporting "an additionalSpectrumEmission of nr-NS-PmaxList for a supported band of od-SIB1-Config"
def siOdWidth := supporting "an uplink bandwidth at most the carrierBandwidth, and at least the locationAndBandwidth, of sib1-RequestConfig"
def siOdPmax := fact "finding additionalPmax with the additionalSpectrumEmission selected for sib1-RequestConfig"
def siOdSul := hasInfoIn "the stored SIB26, in a valid version" "sib1-RequestConfigSUL for this cell"
def siOdSulBand := supporting "a band of ul-frequencyBandList in sib1-RequestConfigSUL"
def siOdSulEmission := supporting "an additionalSpectrumEmission of nr-NS-PmaxList for a supported supplementary uplink band of sib1-RequestConfigSUL"
def siOdSulWidth := supporting "an uplink bandwidth at most the carrierBandwidth, and at least the locationAndBandwidth, of sib1-RequestConfigSUL"
def siOdSulPmax := fact "finding additionalPmax with the additionalSpectrumEmission selected for sib1-RequestConfigSUL"
def siOdUsable : SiCase := siAll [siOdBand, siOdEmission, siOdWidth]
def siOdSulUsable : SiCase := fun x => siOdUsable x && siAll [siOdSul, siOdSulBand, siOdSulEmission, siOdSulWidth] x
def siOdCases : List (Act × SiCase) :=
  [(applying "first listed supported additionalSpectrumEmission of od-SIB1-Config", siOdUsable), (applying "additionalPmax of od-SIB1-Config for UL", fun x => siOdUsable x && x.is siOdPmax),
   (applying "p-Max of sib1-RequestConfig for UL", fun x => siOdUsable x && x.isNot siOdPmax),
   (considering "supplementary uplink" "configured for this cell for SIB1 request", siOdSulUsable), (applying "first listed supported additionalSpectrumEmission of sib1-RequestConfigSUL", siOdSulUsable),
   (applying "additionalPmax of sib1-RequestConfigSUL for SUL", fun x => siOdSulUsable x && x.is siOdSulPmax), (applying "p-Max of sib1-RequestConfigSUL for SUL", fun x => siOdSulUsable x && x.isNot siOdSulPmax),
   (siCellBarred, fun x => !siOdUsable x), (siReselectsNotAllowed, fun x => !siOdUsable x),
   (siPreamble siNormal "sib1-RequestConfig", fun x => siOdUsable x && x.is siNulChosen), (siPreamble siSupplementary "sib1-RequestConfigSUL", fun x => siOdUsable x && x.is siOdSul && x.is siSulChosen)]

/-- Outside SDT, a UE that has to ask for SIB1 checks od-SIB1-Config. When it supports a band, an additionalSpectrumEmission and an uplink bandwidth for it, it applies the first listed additionalSpectrumEmission that it supports, and for UL its additionalPmax, or p-Max without one; when sib1-RequestConfigSUL is there and it supports the same for it, it takes supplementary uplink as configured for the request and applies the same values for SUL. It then has lower layers start Random Access with sib1-RequestConfig when the criteria for normal uplink are met, with sib1-RequestConfigSUL when this is there and those for supplementary uplink are met. When it does not support the normal uplink, it considers the cell barred, re-selects as if intraFreqReselection were notAllowed, and the procedure ends without a request. -/
abbrev siRequestsSib1 : Rule (RrcDeed (siOdCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.3b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after siNeedsSib1 ∧ x.isNot sdtOngoing ∧ siInCases x siOdCases
  demands x := x.done = siDue x siOdCases
  respected := upon siNeedsSib1 siCellBarred [inRrc idleState, siOdBand, siOdEmission]
  broken := upon siNeedsSib1 siCellBarred [inRrc idleState, siOdBand, siOdEmission] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siRequestsSib1.watch : Watch siRequestsSib1 where read := rrcDeeds (siOdCases.map (·.1))

/-- A UE asks for no SIB1 while an SDT procedure goes on. -/
abbrev siNoSib1RequestInSdt : Rule (RrcDeed [siPreamble siNormal "sib1-RequestConfig", siPreamble siSupplementary "sib1-RequestConfigSUL"]) where
  sources := [⟨"38.331", "5.2.2.3.3b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is sdtOngoing ∧ x.deed ∈ [siPreamble siNormal "sib1-RequestConfig", siPreamble siSupplementary "sib1-RequestConfigSUL"]
  demands x := x.done = false
  respected := upon siNeedsSib1 (siPreamble siNormal "sib1-RequestConfig") [inRrc inactiveState, sdtOngoing] (done := false)
  broken := upon siNeedsSib1 (siPreamble siNormal "sib1-RequestConfig") [inRrc inactiveState, sdtOngoing]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siNoSib1RequestInSdt.watch : Watch siNoSib1RequestInSdt where read := rrcDeeds [siPreamble siNormal "sib1-RequestConfig", siPreamble siSupplementary "sib1-RequestConfigSUL"]

def siSib1Acknowledged := toldByLower "acknowledgement for the SIB1 request"
def siSib1Exhausted := toldByLower "maximum number of PRACH attempts of the SIB1 request reached"
def siTakesAskedSib1 := carriesOut "immediate acquisition of the requested SIB1 as in 38.213 clause 23"
def siSib1AnswerCases : List (Act × SiCase) := [(siMissing, fun x => x.after siSib1Exhausted), (siTakesAskedSib1, fun x => x.after siSib1Acknowledged)]
/-- On the acknowledgement of its SIB1 request, on either uplink, the UE acquires SIB1 at once; when lower layers say that the configured maximum number of PRACH attempts is reached, it acts as 5.2.2.5 says. -/
abbrev siAfterSib1Request : Rule (RrcDeed (siSib1AnswerCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.3.3b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after siSib1Acknowledged ∨ x.after siSib1Exhausted) ∧ siInCases x siSib1AnswerCases
  demands x := x.done = siDue x siSib1AnswerCases
  respected := upon siSib1Exhausted siMissing
  broken := upon siSib1Exhausted siMissing (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siAfterSib1Request.watch : Watch siAfterSib1Request where read := rrcDeeds (siSib1AnswerCases.map (·.1))

end FiveG.NrRrc
