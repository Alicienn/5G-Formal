import FiveG.NrRrc.ReconfFull
import FiveG.NrRrc.ReconfNetwork

/-! The configuration of the paths of MP (38.331 5.3.5.17): a direct path, which is the MCG, and an indirect one, by an L2 U2N Relay UE (SL indirect path) or by N3C relay UEs (N3C indirect path).

The fields of sl-IndirectPathAddChange, n3c-IndirectPathAddChange, n3c-ExtIndirectPathAddChange and n3c-IndirectPathConfigRelay stand beside those of the message; `n3c-RelayIdentification` is written once for each relay UE. A radio bearer of the remote UE is named as in `("n3c-MappingToAddModList", "SRB 1")`, with `n3c-RLC-ChannelUu of SRB 1`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## What the network gives -/

/-- Cause: the network sets up an MP indirect path, and configures this UE for it. -/
def pathSetup (role : String) : Act := meetsInRrc "setup of an indirect path of MP" role
/-- What each UE of an indirect path is given: of each line, one field at least. -/
def pathGiven : List (String × List (List String)) :=
  [("L2 U2N Remote UE", [["sl-ConfigDedicatedNR"], ["sl-L2RemoteUE-Config"], ["sl-IndirectPathAddChange"]]), ("L2 U2N Relay UE", [["sl-ConfigDedicatedNR"], ["sl-L2RelayUE-Config"], ["uu-RelayRLC-ChannelToAddModList", "uu-RelayRLC-ChannelToReleaseList"]]),
   ("N3C remote UE", [["n3c-IndirectPathAddChange", "n3c-ExtIndirectPathAddChange"], ["n3c-RelayIdentification"]]),
   ("N3C relay UE", [["n3c-IndirectPathConfigRelay"], ["n3c-MappingToAddModList", "n3c-MappingToReleaseList"], ["uu-RelayRLC-ChannelToAddModList", "uu-RelayRLC-ChannelToReleaseList"]])]
/-- Fact: the network has already given this to the UE. -/
def pathHasGiven (field : String) : Act := networkSees ("UE provided with " ++ field)
/-- What these rules are about: an RRCReconfiguration, as such or in a handover from another RAT. -/
def pathSendings : List Act := [submission rrcReconfiguration, submission "HandoverPreparationInformation"]
/-- The message would give the UE an SL and an N3C indirect path at the same time. -/
def pathTwo {l : List Act} (x : RrcDeed l) : Bool := let sl := reconfSets x.sent "sl-IndirectPathAddChange"; let n3c := reconfSets x.sent "n3c-IndirectPathAddChange" || reconfSets x.sent "n3c-ExtIndirectPathAddChange"; (sl && n3c) || (sl && x.is (networkSees "UE with an N3C indirect path") && !x.sent.says "n3c-IndirectPathAddChange" releaseValue && !x.sent.says "n3c-ExtIndirectPathAddChange" releaseValue) || (n3c && x.is (networkSees "UE with an SL indirect path") && !x.sent.says "sl-IndirectPathAddChange" releaseValue)
/-- When the network sets up an indirect path of MP, its RRCReconfiguration gives each UE of this path what it does not have yet: to the L2 U2N Remote UE the dedicated sidelink configuration, the configuration of an L2 U2N Remote UE and the one of the SL indirect path; to the L2 U2N Relay UE the dedicated sidelink configuration, the configuration of an L2 U2N Relay UE and the one of Uu Relay RLC channels; to the N3C remote UE the configuration of the N3C indirect path, which identifies the relay UEs; to the N3C relay UE the configuration of the N3C indirect path, with the mapping of bearers, and the one of Uu Relay RLC channels. A message that would give a UE two indirect paths is not asked for. -/
abbrev pathNetworkGives : Rule (RrcDeed pathSendings) where
  sources := [⟨"38.331", "5.3.5.17.1"⟩, ⟨"38.331", "5.3.5.17.2.1"⟩, ⟨"38.331", "5.3.5.17.3.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ (pathGiven.any fun p => x.cause == pathSetup p.1) = true ∧ pathTwo x = false
  demands x := x.done = true ∧ (pathGiven.all fun (r, lines) => x.cause != pathSetup r || lines.all fun fs => fs.any fun f => x.sent.has f || x.is (pathHasGiven f)) = true
  respected := upon (pathSetup "N3C relay UE") (submitsRrc (reconfMsg [("n3c-IndirectPathConfigRelay", setupValue), ("n3c-MappingToAddModList", "SRB 1")])) [pathHasGiven "uu-RelayRLC-ChannelToAddModList"]
  broken := upon (pathSetup "N3C remote UE") (submitsRrc (reconfMsg [("sl-ConfigDedicatedNR", present)]))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathNetworkGives.watch : Watch pathNetworkGives where read := rrcDeeds pathSendings

/-- An MP remote UE has one indirect path: the network sets up no SL indirect path for a UE that has an N3C one, or that gets one in the same message, and no N3C indirect path for a UE that has an SL one, unless the message releases the other. -/
abbrev pathOnlyOneIndirect : Rule (RrcDeed pathSendings) where
  sources := [⟨"38.331", "5.3.5.17.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcReconfiguration ∧ pathTwo x = true
  demands x := x.done = false
  respected := reconfSent [("sl-IndirectPathAddChange", setupValue)] [networkSees "UE with an N3C indirect path"] (done := false)
  broken := reconfSent [("sl-IndirectPathAddChange", setupValue), ("n3c-IndirectPathAddChange", setupValue)] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathOnlyOneIndirect.watch : Watch pathOnlyOneIndirect where read := rrcDeeds pathSendings

theorem pathNetworkGives_apart_pathOnlyOneIndirect : Apart pathNetworkGives pathOnlyOneIndirect := ⟨fun _ h k => Bool.noConfusion (h.2.2.symm.trans k.2)⟩

/-! ## The SL indirect path, at the L2 U2N Remote UE -/

/-- The stored value that is the relay UE of the SL indirect path. -/
def pathSlRelay := "L2 U2N Relay UE of the SL indirect path"
def pathKeeps : SiCase := fun x => x.message.has generalWithSync && x.message.has reconfMaintain
def pathSlSetup : SiCase := resumeSetTo "sl-IndirectPathAddChange" setupValue
/-- The path is set up with the relay UE of the message, and the deed is about it. -/
def pathNew : SiCase := fun x => pathSlSetup x && !pathKeeps x
def pathNewRelay : SiCase := fun x => pathNew x && x.message.says "sl-IndirectPathRelayUE-Identity" (reconfItem x)
/-- There was a relay UE, and the message names another one. -/
def pathSlChanges : SiCase := fun x => (x.value pathSlRelay).any fun r => x.message.has "sl-IndirectPathRelayUE-Identity" && !x.message.says "sl-IndirectPathRelayUE-Identity" r
def pathSlCases : List (Act × SiCase) :=
  [(considering "the source L2 U2N Relay UE" "the L2 U2N Relay UE of the indirect path in MP", fun x => pathSlSetup x && pathKeeps x), (considering "the UE of sl-IndirectPathRelayUE-Identity" "the L2 U2N Relay UE", pathNewRelay),
   (informsUpper "trigger of the establishment of the PC5 unicast link with the L2 U2N Relay UE of the indirect path", pathNewRelay), (reconfStarts t421 "t421 of sl-IndirectPathAddChange", pathNew),
   (informsUpper "trigger of the release of the PC5 unicast link with the source L2 U2N Relay UE of the indirect path", fun x => pathNew x && !x.message.has generalWithSync && pathSlChanges x),
   (considering "the SL indirect path" "released", resumeSetTo "sl-IndirectPathAddChange" releaseValue), (releasing "configurations of the SL indirect path", resumeSetTo "sl-IndirectPathAddChange" releaseValue),
   (informsUpper "trigger of the release of the PC5 unicast link with the L2 U2N Relay UE of the released indirect path", resumeSetTo "sl-IndirectPathAddChange" releaseValue)]
/-- Each of these only in its case. With sl-IndirectPathAddChange set to setup, and sl-IndirectPathMaintain in reconfigurationWithSync, the L2 U2N Remote UE takes its source relay UE as the one of the indirect path. Without sl-IndirectPathMaintain, it takes the UE of sl-IndirectPathRelayUE-Identity as its relay UE, asks upper layers to establish the PC5 unicast link with it, and starts T421 with the value t421; if moreover the message has no reconfigurationWithSync and changes the relay UE of the SL indirect path, it asks upper layers to release the PC5 unicast link with the source one.
    With sl-IndirectPathAddChange set to release, it takes the SL indirect path as released, releases its configurations, and asks upper layers to release the PC5 unicast link with the relay UE. -/
abbrev pathSetsSl : Rule (RrcDeed (pathSlCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.17.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x pathSlCases []
  demands x := x.done = siDue x pathSlCases
  respected := siWithValues (reconfAt [("sl-IndirectPathAddChange", setupValue), ("sl-IndirectPathRelayUE-Identity", "r2")] (informsUpper "trigger of the release of the PC5 unicast link with the source L2 U2N Relay UE of the indirect path")) [(pathSlRelay, "r1")]
  broken := reconfAt [("sl-IndirectPathAddChange", setupValue), (generalWithSync, present), (reconfMaintain, "true")] (reconfStarts t421 "t421 of sl-IndirectPathAddChange") [asSecurityOn]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSetsSl.watch : Watch pathSetsSl where read := rrcDeeds (pathSlCases.map (·.1))

/-! ## The failures of an addition or a change -/

/-- Causes: the relay UE of the SL indirect path goes to this serving cell while the path is added or changed; the N3C remote UE finds that the addition or change of the N3C indirect path has failed. -/
def pathRelayMoves (cell : String) : Act := meetsInRrc "change of serving cell of the L2 U2N Relay UE during the addition or change of the SL indirect path" cell
def pathN3cFails := meetsInRrc "failure of the addition or change of the N3C indirect path"
/-- The stored value that is the cell of sl-IndirectPathCellIdentity. -/
def pathTargetCell := "sl-IndirectPathCellIdentity"
def pathSlFailure := initiates "5.7.3c" "SL indirect path addition/change failure"
def pathN3cFailure := initiates "5.7.3c" "N3C indirect path addition/change failure"
def pathSlFails : SiCase := fun x => x.after (expires t421) || (x.after (pathRelayMoves x.cause.value) && x.value pathTargetCell != some x.cause.value)
def pathFailCases : List (Act × SiCase) :=
  [(pathSlFailure, fun x => pathSlFails x && x.isNot reestMcgSuspended), (pathN3cFailure, fun x => x.after pathN3cFails && x.isNot reestMcgSuspended), (actsAs "5.3.7", fun x => (pathSlFails x || x.after pathN3cFails) && x.is reestMcgSuspended)]
/-- When T421 expires, or when, during the addition or change of the SL indirect path, its relay UE goes to another serving cell than the one of sl-IndirectPathCellIdentity, the addition or change has failed; so has the one of the N3C indirect path when the N3C remote UE detects it. The UE then initiates the procedure of 5.7.3c to report this failure if MCG transmission is not suspended, and the connection re-establishment of 5.3.7 if it is, not both. When the relay UE goes to the cell of sl-IndirectPathCellIdentity, it does neither. -/
abbrev pathFails : Rule (RrcDeed (pathFailCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.17.2.3"⟩, ⟨"38.331", "5.3.5.17.3.2a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after (expires t421) ∨ x.after (pathRelayMoves x.cause.value) ∨ x.after pathN3cFails) ∧ siInCases x pathFailCases
  demands x := x.done = siDue x pathFailCases
  respected := upon (expires t421) pathSlFailure
  broken := upon pathN3cFails pathN3cFailure [reestMcgSuspended]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathFails.watch : Watch pathFails where read := rrcDeeds (pathFailCases.map (·.1))

/-! ## The N3C indirect path -/

/-- Kind for `reconfHas`: a relay UE of the N3C indirect path. -/
def pathN3cRelay := "N3C relay UE of the indirect path"
def pathIdentified : SiCase := fun x => x.message.says "n3c-RelayIdentification" (reconfItem x)
def pathN3cSetup : SiCase := resumeSetTo "n3c-IndirectPathAddChange" setupValue
def pathExtSetup : SiCase := resumeSetTo "n3c-ExtIndirectPathAddChange" setupValue
def pathN3cEnds : SiCase := fun x => resumeSetTo "n3c-IndirectPathAddChange" releaseValue x || resumeSetTo "n3c-ExtIndirectPathAddChange" releaseValue x
def pathN3cCases : List (Act × SiCase) :=
  [(considering "the non-3GPP connection with the relay UE" "used for the N3C indirect path", fun x => (pathN3cSetup x || pathExtSetup x) && pathIdentified x), (considering "the source non-3GPP connection" "not used", fun x => pathN3cSetup x && reconfOwns x pathN3cRelay && !pathIdentified x),
   (considering "the configured N3C relay UE" "released", fun x => pathExtSetup x && reconfOwns x pathN3cRelay), (considering "the N3C indirect path" "not used", pathN3cEnds), (releasing "configuration of the N3C indirect path", pathN3cEnds)]
/-- Each of these only in its case. With n3c-IndirectPathAddChange set to setup, the N3C remote UE takes the non-3GPP connection with the relay UE of n3c-RelayIdentification as used for the N3C indirect path, and, when this is a new relay UE, the non-3GPP connection with the former one as not used any more. With n3c-ExtIndirectPathAddChange set to setup, it takes the N3C relay UEs that it was configured with as released, and the relay UEs of this field as used. When either field is set to release, it takes the N3C indirect path as not used and releases its configuration. -/
abbrev pathSetsN3c : Rule (RrcDeed (pathN3cCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.17.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x pathN3cCases []
  demands x := x.done = siDue x pathN3cCases
  respected := reconfAt [("n3c-IndirectPathAddChange", setupValue), ("n3c-RelayIdentification", "b")] (reconfOn (considering "the source non-3GPP connection" "not used") "a") [reconfHas pathN3cRelay "a"]
  broken := reconfAt [("n3c-IndirectPathAddChange", setupValue), ("n3c-RelayIdentification", "a")] (reconfOn (considering "the source non-3GPP connection" "not used") "a") [reconfHas pathN3cRelay "a"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSetsN3c.watch : Watch pathSetsN3c where read := rrcDeeds (pathN3cCases.map (·.1))

def pathRelaySetup : SiCase := resumeSetTo "n3c-IndirectPathConfigRelay" setupValue
def pathRelayEnds : SiCase := resumeSetTo "n3c-IndirectPathConfigRelay" releaseValue
/-- Kind for `reconfHas`: a radio bearer of the remote UE that the N3C relay UE maps to a Uu Relay RLC channel. -/
def pathBearer := "n3c-RemoteUE-RB-Identity with its n3c-RLC-ChannelUu"
def pathRelayCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.17.3.4.1", fun x => pathRelaySetup x && x.message.has "n3c-MappingToReleaseList"), (actsAs "5.3.5.17.3.4.2", fun x => pathRelaySetup x && x.message.has "n3c-MappingToAddModList"),
   (considering "the N3C indirect path with the remote UE" "released", pathRelayEnds), (releasing "configuration of the N3C indirect path with the remote UE", pathRelayEnds),
   (releasing pathBearer, fun x => reconfOwns x pathBearer && (pathRelayEnds x || (pathRelaySetup x && x.message.says "n3c-MappingToReleaseList" (reconfItem x))))]
/-- The release of all mappings when the field is set to release: 5.3.5.17.3.3 does not call the clause that asks for it, so that the call itself is not judged. -/
def pathCallUnsaid {l : List Act} (x : RrcDeed l) : Bool := x.deed == actsAs "5.3.5.17.3.4.1" && x.message.says "n3c-IndirectPathConfigRelay" releaseValue
/-- Each of these only in its case. With n3c-IndirectPathConfigRelay set to setup, the N3C relay UE performs the release of bearer mappings of 5.3.5.17.3.4.1 if n3c-MappingToReleaseList is there, and their addition or modification of 5.3.5.17.3.4.2 if n3c-MappingToAddModList is. Set to release, it takes the indirect path with the remote UE as released and releases its configuration.
    It releases n3c-RLC-ChannelUu and n3c-RemoteUE-RB-Identity for each radio bearer that it has in n3c-MappingToReleaseList, and for all those that it has when n3c-IndirectPathConfigRelay is set to release. -/
abbrev pathSetsN3cRelay : Rule (RrcDeed (pathRelayCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.17.3.3"⟩, ⟨"38.331", "5.3.5.17.3.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ pathCallUnsaid x = false ∧ rcfJudged x pathRelayCases []
  demands x := x.done = siDue x pathRelayCases
  respected := reconfAt [("n3c-IndirectPathConfigRelay", releaseValue)] (reconfOn (releasing pathBearer) "SRB 1") [reconfHas pathBearer "SRB 1"]
  broken := reconfAt [("n3c-IndirectPathConfigRelay", setupValue), ("n3c-MappingToReleaseList", "DRB 1")] (reconfOn (releasing pathBearer) "SRB 1") [reconfHas pathBearer "SRB 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathSetsN3cRelay.watch : Watch pathSetsN3cRelay where read := rrcDeeds (pathRelayCases.map (·.1))

def pathAssociates := "association of a radio bearer of the remote UE with a Uu Relay RLC channel"
def pathUpdates := "update of the Uu Relay RLC channel associated with a radio bearer of the remote UE"
/-- For each n3c-RemoteUE-RB-Identity of n3c-MappingToAddModList, the N3C relay UE associates this radio bearer of the remote UE with the Uu Relay RLC channel of n3c-RLC-ChannelUu if it is new, and changes the associated channel to that one if it is not. It makes no other association and no other change. -/
abbrev pathMapsBearers : Rule (RrcDeed [rcfKind pathAssociates, rcfKind pathUpdates]) where
  sources := [⟨"38.331", "5.3.5.17.3.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x
  demands x := let id := (rcfEntry x).name; x.done = (pathRelaySetup (x.retag []) && x.message.says "n3c-MappingToAddModList" id && (x.deed.name == pathUpdates) == x.is (reconfHas pathBearer id) && (rcfEntry x).get "channel" == x.message.get (resumeEntryOf "n3c-RLC-ChannelUu" id))
  respected := reconfAt [("n3c-IndirectPathConfigRelay", setupValue), ("n3c-MappingToAddModList", "SRB 1"), ("n3c-RLC-ChannelUu of SRB 1", "5")] (rcfAct pathAssociates "SRB 1" [("channel", "5")])
  broken := reconfAt [("n3c-IndirectPathConfigRelay", setupValue), ("n3c-MappingToAddModList", "SRB 1"), ("n3c-RLC-ChannelUu of SRB 1", "5")] (rcfAct pathAssociates "SRB 1" [("channel", "5")]) [reconfHas pathBearer "SRB 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathMapsBearers.watch : Watch pathMapsBearers where read := rrcDeeds [rcfKind pathAssociates, rcfKind pathUpdates]

/-! ## The subjects -/

/-- A UE changes the relay UE of its SL indirect path, and T421 expires; another keeps its relay UE in a path switch; a third, whose MCG is suspended, finds its N3C path failing. -/
def pathSlScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("sl-IndirectPathAddChange", setupValue), ("sl-IndirectPathRelayUE-Identity", "r2")])) [asSecurityOn] [pathSlCases] ["r2"] [(pathSlRelay, "r1")] ++ reconfTurn (expires t421) [] [pathFailCases],
   reconfTurn (receivesRrc (reconfMsg [("sl-IndirectPathAddChange", setupValue), (generalWithSync, present), (reconfMaintain, "true")])) [asSecurityOn] [pathSlCases],
   reconfTurn (receivesRrc (reconfMsg [("sl-IndirectPathAddChange", releaseValue)])) [asSecurityOn] [pathSlCases] ++ reconfTurn pathN3cFails [reestMcgSuspended] [pathFailCases]]
def pathSlSubject : Subject where
  title := "The SL indirect path and its failures"
  members := [⟨pathSetsSl.watch⟩, ⟨pathFails.watch⟩]
  scenario := pathSlScenario
  together := Or.inr (by decide +kernel)

/-- An N3C remote UE changes its relay UE; an N3C relay UE maps one bearer anew and changes another, then loses the path. -/
def pathN3cScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("n3c-IndirectPathAddChange", setupValue), ("n3c-RelayIdentification", "b")])) [asSecurityOn, reconfHas pathN3cRelay "a"] [pathN3cCases] ["a", "b"],
   reconfTurn (receivesRrc (reconfMsg [("n3c-IndirectPathConfigRelay", setupValue), ("n3c-MappingToReleaseList", "DRB 2"), ("n3c-MappingToAddModList", "SRB 1"), ("n3c-RLC-ChannelUu of SRB 1", "5"), ("n3c-MappingToAddModList", "DRB 1"), ("n3c-RLC-ChannelUu of DRB 1", "6")])) [asSecurityOn, reconfHas pathBearer "DRB 1", reconfHas pathBearer "DRB 2"]
     [pathRelayCases] ["DRB 1", "DRB 2"] ++ [(.deed, rcfAct pathAssociates "SRB 1" [("channel", "5")]), (.deed, rcfAct pathUpdates "DRB 1" [("channel", "6")]), (.omission, rcfAct pathAssociates "DRB 1" [("channel", "6")])] ++
   reconfTurn (receivesRrc (reconfMsg [("n3c-IndirectPathConfigRelay", releaseValue)])) [reconfHas pathBearer "DRB 1"] [pathRelayCases.drop 2] ["DRB 1"]]
def pathN3cSubject : Subject where
  title := "The N3C indirect path"
  members := [⟨pathSetsN3c.watch⟩, ⟨pathSetsN3cRelay.watch⟩, ⟨pathMapsBearers.watch⟩]
  scenario := pathN3cScenario
  together := Or.inr (by decide +kernel)

/-- The network sets up an SL indirect path, and keeps from adding an N3C one. -/
def pathNetworkScenario : List Event :=
  FiveG.Nas.story 1 "gNB" (aNetwork ++ uponCause (pathSetup "L2 U2N Remote UE") [submitsRrc (reconfMsg [("sl-ConfigDedicatedNR", present), ("sl-L2RemoteUE-Config", setupValue), ("sl-IndirectPathAddChange", setupValue)])] [submitsRrc (reconfMsg [("sl-IndirectPathAddChange", setupValue), ("n3c-IndirectPathAddChange", setupValue)])] |>.take 3) ++
  FiveG.Nas.story 101 "gNB2" (aNetwork ++ knowing [networkSees "UE with an SL indirect path"] ++ uponCause (meetsInRrc "need to change the connection") [] [submitsRrc (reconfMsg [("n3c-IndirectPathAddChange", setupValue)])] ++ settling)
def pathNetworkSubject : Subject where
  title := "What the network gives the UEs of an indirect path"
  members := [⟨pathNetworkGives.watch⟩, ⟨pathOnlyOneIndirect.watch⟩]
  scenario := pathNetworkScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
