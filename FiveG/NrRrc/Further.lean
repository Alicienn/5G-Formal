import FiveG.NrRrc.ClauseAdditions

/-! What the first readings of 38.331 4.2.2, 5.2.2.3.6, 5.3.1.2 and SIB1 found missing. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inSib1)

/-- Content of an RRC message, beside those of `generalContentsOfSrbs`: what the UE logged for the minimization of drive tests, not for the data collection of the network. -/
def generalMdtLogs := "logged measurement information"

/-- An RRC message with logged measurement information goes on SRB2. What was logged for the data collection of the network is another content, which SRB6 may carry. -/
abbrev generalLogsGoOnSrb2 : Rule (RrcDeed [{ verb := (generalCarriesOn "" "").verb }]) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.done = true ∧ (generalCarried x).2 = generalMdtLogs
  demands x := (generalCarried x).1 = "SRB2"
  respected := upon (meetsInRrc "logged measurements to report") (generalCarriesOn "SRB2" generalMdtLogs) [srb2Up]
  broken := upon (meetsInRrc "logged measurements to report") (generalCarriesOn "SRB1" generalMdtLogs) [srb2Up]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalLogsGoOnSrb2.watch : Watch generalLogsGoOnSrb2 where read := rrcDeeds [{ verb := (generalCarriesOn "" "").verb }]

/-- When the network gives the algorithms in RRCReconfiguration or RRCResume, nia0 comes with nea0, as in SecurityModeCommand (`generalNia0Limited`): without integrity protection there is no ciphering either. -/
abbrev generalNia0BringsNea0 : Rule (RrcDeed [submission rrcReconfiguration, submission rrcResume]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.sent.says integrityProtAlgorithm "nia0"
  demands x := x.sent.says cipheringAlgorithm "nea0"
  respected := upon (meetsInRrc "need of other algorithms") (submitsRrc { name := rrcReconfiguration, fields := [(generalAlgorithms, present), (integrityProtAlgorithm, "nia0"), (cipheringAlgorithm, "nea0"), (generalWithSync, present)] }) [asSecurityOn, generalLimitedService]
  broken := upon (meetsInRrc "need of other algorithms") (submitsRrc { name := rrcReconfiguration, fields := [(generalAlgorithms, present), (integrityProtAlgorithm, "nia0"), (cipheringAlgorithm, "nea2"), (generalWithSync, present)] }) [asSecurityOn, generalLimitedService]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalNia0BringsNea0.watch : Watch generalNia0BringsNea0 where read := rrcDeeds [submission rrcReconfiguration, submission rrcResume]

/-- A reconfiguration that changes the algorithms to the NULL ones, and adds SRB2 and a bearer with its NAS message. -/
def generalNullWithBearers : RrcDeed [submission rrcReconfiguration, submission rrcResume] := upon (meetsInRrc "need of other algorithms") (submitsRrc { name := rrcReconfiguration, fields := [(generalAlgorithms, present), (integrityProtAlgorithm, "nia0"), (cipheringAlgorithm, "nea0"), (generalWithSync, present), (generalNasList, present), (generalBearerConfig, present), (generalSrbAdd, "2")] }) [asSecurityOn, generalLimitedService]
def generalDownlinkPiggyback_with_generalNia0BringsNea0 : Agree generalDownlinkPiggyback generalNia0BringsNea0 := ⟨generalNullWithBearers, by decide +kernel⟩
def generalSrb2OnlyAfterSecurity_with_generalNia0BringsNea0 : Agree generalSrb2OnlyAfterSecurity generalNia0BringsNea0 := ⟨generalNullWithBearers, by decide +kernel⟩

def siDedicatedCases : List (Act × SiCase) := [(submission dedicatedSibRequest, fun x => siMayAsk x && (siSibsToAsk x || siPosToAsk x))]

/-- A UE that has SIBs or posSIBs to ask for, and may ask, hands the DedicatedSIBRequest to lower layers once it is filled in. When it is triggered is in `siOnDemandInConnected`, and what it says in `siDedicatedRequestContent`. -/
abbrev siDedicatedRequestIsSent : Rule (RrcDeed [submission dedicatedSibRequest]) where
  sources := [⟨"38.331", "5.2.2.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after siLacksSome ∧ x.inState connectedState ∧ ¬ siExcused x ∧ siDue x siDedicatedCases = true
  demands x := x.done = true
  respected := upon siLacksSome (submitsRrc { name := dedicatedSibRequest, fields := [("requestedSIB-List", "SIB12")] }) [inConnected, siNeedsSibOffAir, siOnDemand, siAsksSib "SIB12"]
  broken := upon siLacksSome (submitsNamed dedicatedSibRequest) [inConnected, siNeedsSibOffAir, siOnDemand] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siDedicatedRequestIsSent.watch : Watch siDedicatedRequestIsSent where read := rrcDeeds [submission dedicatedSibRequest]

/-- The uses of logicalChannelSR-DelayTimer for SDT, each where SIB1 has no value for it: for MT-SDT, the field of Release 17 is used when that of Release 18 is absent. -/
def sib1DelayCases : List (Act × SiCase) :=
  [(applying "logicalChannelSR-DelayTimer for the logical channels of MO-SDT", siNone [sibHas inSib1 "sdt-LogicalChannelSR-DelayTimer-r17"]),
   (applying "logicalChannelSR-DelayTimer for the logical channels of MT-SDT", siNone [sibHas inSib1 "sdt-LogicalChannelSR-DelayTimer-r17", sibHas inSib1 "sdt-LogicalChannelSR-DelayTimer-r18"])]

/-- When SIB1 has no sdt-LogicalChannelSR-DelayTimer, the UE does not apply logicalChannelSR-DelayTimer to the logical channels of SDT. -/
abbrev sib1NoDelayTimerNoDelay : Rule (RrcDeed (sib1DelayCases.map (·.1))) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siDue x sib1DelayCases = true
  demands x := x.done = false
  respected := upon sib1NeedsValue (applying "logicalChannelSR-DelayTimer for the logical channels of MO-SDT") [] (done := false)
  broken := upon sib1NeedsValue (applying "logicalChannelSR-DelayTimer for the logical channels of MO-SDT")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1NoDelayTimerNoDelay.watch : Watch sib1NoDelayTimerNoDelay where read := rrcDeeds (sib1DelayCases.map (·.1))

/-- A UE reports its logs; another asks for a SIB; a third uses SIB1 for SDT. A network gives the NULL algorithms. -/
def furtherRrcScenario : List Event := siCourse
  [siPlain (meetsInRrc "logged measurements to report") [srb2Up] [generalCarriesOn "SRB2" generalMdtLogs],
   siPlain siLacksSome [inConnected, siNeedsSibOffAir, siOnDemand, siAsksSib "SIB12"] [submitsRrc { name := dedicatedSibRequest, fields := [("requestedSIB-List", "SIB12")] }],
   siPlain sib1NeedsValue [] [] (sib1DelayCases.map (·.1))] ++
  FiveG.Nas.story 9001 "NW" (aNetwork ++ knowing [asSecurityOn, generalLimitedService] ++ uponCause (meetsInRrc "need of other algorithms") [submitsRrc { name := rrcReconfiguration, fields := [(generalAlgorithms, present), (integrityProtAlgorithm, "nia0"), (cipheringAlgorithm, "nea0"), (generalWithSync, present)] }] ++ settling)
def furtherRrcSubject : Subject where
  title := "RRC: the bearer of logs, the NULL algorithms, the sending of DedicatedSIBRequest and the delay timer of SDT"
  members := [⟨generalLogsGoOnSrb2.watch⟩, ⟨generalNia0BringsNea0.watch⟩, ⟨siDedicatedRequestIsSent.watch⟩, ⟨sib1NoDelayTimerNoDelay.watch⟩]
  scenario := furtherRrcScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
