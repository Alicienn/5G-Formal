import FiveG.NrRrc.ReconfMore

/-! The MR-DC release and the full configuration (38.331 5.3.5.10, 5.3.5.11).

* **The MR-DC release** is the deed `actsAs "5.3.5.10"`; its steps follow in the same turn, whatever the cause.
* **The full configuration** is the one of an RRCReconfiguration or an RRCResume that has fullConfig. What it releases is a deed on one thing that the UE has, `reconfHas fullHeld "measConfig"`; the PDU sessions and the MBS multicast sessions are `reconfHas fullPdu "PDU 1"` and `reconfHas fullMbs "MBS 1"`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## MR-DC release -/

def mrdcNrScg : SiCase := siAny [generalNrScg, generalNrScgOfLte]
/-- The release is due to mrdc-ReleaseAndAdd. -/
def mrdcByAdd : SiCase := fun x => x.got rrcReconfiguration && x.message.has "mrdc-ReleaseAndAdd"
def mrdcOther := configuredWith "otherConfig associated with the SCG"
def mrdcPsCellOfPCell := configuredWith "successPSCell-Config configured by the PCell in the otherConfig"
def mrdcBapOf (group : String) : Act := configuredWith "bap-Config" group
def mrdcBapEntity := established "BAP entity"
def mrdcIabOfScg := configuredWith "iab-IP-AddressConfigurationList" "SCG"
def mrdcTimers : List String := ["T346a", "T346b", "T346c", "T346d", "T346e", "T346j", "T346k", "T346p"]
/-- The steps for a UE with an NR SCG, each with its own condition. -/
def mrdcNrCases : List (Act × SiCase) :=
  [(reconfReleasesScg "NR", siAll [generalNrScg]), (reconfReleasesScg "E-UTRA", fun x => x.isNot generalNrScg && x.is generalNrScgOfLte),
   (releasing "otherConfig associated with the SCG except the successPSCell-Config configured by the source PSCell", fun x => mrdcByAdd x && x.is mrdcOther), (releasing "otherConfig associated with the SCG", fun x => !mrdcByAdd x && x.is mrdcOther),
   (releasing "successPSCell-Config configured by the PCell in the otherConfig", fun x => !mrdcByAdd x && x.is mrdcPsCellOfPCell), (releasing "bap-Config associated with the SCG", siAll [mrdcBapOf "SCG"]),
   (releasing "BAP entity as in 38.340", fun x => x.is mrdcBapEntity && x.isNot (mrdcBapOf "MCG")), (releasing "iab-IP-AddressConfigurationList associated with the SCG", siAll [mrdcIabOfScg]),
   (ltmRelease, fun x => reconfItem x == "SCG" && !(x.is reconfByLtm && mrdcByAdd x))] ++ mrdcTimers.map fun t => (stops t, reconfScgTimer t)
def mrdcCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.6.2" "SRB3", siAll [established "SRB3"]), (actsAs "5.3.5.6.2" "SRB5", siAll [established "SRB5"]), (releasing "measConfig associated with the SCG", siAlways),
   (actsAs "36.331 5.3.10.19", fun x => !mrdcNrScg x && x.is generalEutraScg)] ++ mrdcNrCases.map fun (d, c) => (d, fun x => mrdcNrScg x && c x)
/-- The deed is on the MCG, or on no named cell group: another step of the turn may ask for it. -/
def mrdcElsewhere {l : List Act} (x : RrcDeed l) : Bool := (FiveG.NrIdle.kind x.deed == ltmRelease || mrdcTimers.any fun t => FiveG.NrIdle.kind x.deed == stops t) && reconfItem x != "SCG"
/-- In the MR-DC release, which E-UTRA or NR triggers, the UE releases SRB3 and SRB5 as 5.3.5.6.2 says, each if it is established, and the measConfig of the SCG.
    With an NR SCG it releases the SCG as 5.3.5.4 says; the bap-Config and the iab-IP-AddressConfigurationList of the SCG, each if it is configured; the BAP entity, if no bap-Config is left; and it stops T346a to T346e, T346j, T346k and T346p of the SCG, if they run. It releases the otherConfig of the SCG, if it has one: with mrdc-ReleaseAndAdd all but the successPSCell-Config that the source PSCell configured, otherwise all of it, and then also the successPSCell-Config that the PCell configured in otherConfig. It performs the LTM configuration release of 5.3.5.18.7 for the SCG, but not when it applies, in an LTM cell switch, a stored message that has mrdc-ReleaseAndAdd.
    Without an NR SCG and with an E-UTRA SCG, it releases that one as 36.331 5.3.10.19 says. Each of these only in its case. -/
abbrev mrdcReleases : Rule (RrcDeed (mrdcCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier (actsAs "5.3.5.10") ∧ mrdcElsewhere x = false ∧ siInCases x mrdcCases
  demands x := x.done = siDue x mrdcCases
  respected := reconfAt [("mrdc-SecondaryCellGroupConfig", releaseValue)] (reconfReleasesScg "NR") [generalNrScg] (earlier := [actsAs "5.3.5.10"])
  broken := reconfAt [("mrdc-SecondaryCellGroupConfig", setupValue), ("mrdc-ReleaseAndAdd", "true")] (releasing "otherConfig associated with the SCG") [generalNrScg, mrdcOther] (earlier := [actsAs "5.3.5.10"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mrdcReleases.watch : Watch mrdcReleases where read := rrcDeeds (mrdcCases.map (·.1))

/-! ## What the full configuration releases -/

def fullHeeds {l : List Act} (x : RrcDeed l) : Bool := (reconfHeeds x || resumeHeeds x) && reconfFull x
/-- Kind for `reconfHas`: a dedicated radio configuration that the UE has. -/
def fullHeld := "dedicated radio configuration"
/-- What the full configuration does not take away as such. -/
def fullKept : List String :=
  ["C-RNTI of the MCG", "AS security configuration associated with the master key", "SRB1 configuration of radioBearerConfig or radioBearerConfig2", "SRB2 configuration of radioBearerConfig or radioBearerConfig2",
   "DRB configuration of radioBearerConfig or radioBearerConfig2", "multicast MRB configuration of radioBearerConfig or radioBearerConfig2", "logged measurement configuration", "successHO-Config", "successPSCell-Config"]
def fullDrops (thing : String) : Act := reconfOn (releasing fullHeld) thing
/-- In a full configuration the UE releases every dedicated radio configuration that it has, such as measConfig or an RLC bearer, but not these: the C-RNTI of the MCG; the AS security configuration of the master key; the configurations of SRB1, SRB2, DRBs and multicast MRBs that come from radioBearerConfig or radioBearerConfig2; the logged measurement configuration; successHO-Config; successPSCell-Config. -/
abbrev fullReleasesDedicated : Rule (RrcDeed [releasing fullHeld]) where
  sources := [⟨"38.331", "5.3.5.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := fullHeeds x ∧ reconfOwns x fullHeld = true
  demands x := x.done = !fullKept.contains (reconfItem x)
  respected := reconfAt [("fullConfig", "true")] (fullDrops "measConfig") [reconfHas fullHeld "measConfig"]
  broken := reconfAt [("fullConfig", "true")] (fullDrops "successHO-Config") [reconfHas fullHeld "successHO-Config"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullReleasesDedicated.watch : Watch fullReleasesDedicated where read := rrcDeeds [releasing fullHeld]

/-- In a full configuration, a UE with an NR or an E-UTRA SCG also releases the whole configuration of this SCG, by the MR-DC release of 5.3.5.10. -/
abbrev fullReleasesMrDc : Rule (RrcDeed [actsAs "5.3.5.10"]) where
  sources := [⟨"38.331", "5.3.5.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := fullHeeds x ∧ (x.is generalNrScg ∨ x.is generalEutraScg)
  demands x := x.done = true
  respected := reconfAt [("fullConfig", "true")] (actsAs "5.3.5.10") [generalNrScg]
  broken := reconfAt [("fullConfig", "true")] (actsAs "5.3.5.10") [generalEutraScg] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullReleasesMrDc.watch : Watch fullReleasesMrDc where read := rrcDeeds [actsAs "5.3.5.10"]

/-! ## The values to start again from -/

def fullSyncs : SiCase := fun x => reconfSyncs x.message "MCG"
/-- The UE acts as L2 U2N Remote UE once the message is applied: at the target side of a reconfiguration with sync, or as it did, after a re-establishment or in a resume. -/
def fullRemote : SiCase := fun x => if fullSyncs x then x.message.has reconfPathSwitch else x.is remoteUe
def fullStartCases : List (Act × SiCase) :=
  [(releasing "all common radio configurations", fullSyncs), (applying "default value of 9.2.3 for T311", fun x => fullSyncs x && x.message.has reconfPathSwitch),
   (applying "default values of 9.2.3 for T310, T311, N310 and N311", fun x => fullSyncs x && !x.message.has reconfPathSwitch), (applying "T311 of ue-TimersAndConstants of SIB1, in the full configuration", fun x => !fullSyncs x && x.is remoteUe),
   (applying "T301, T310, T311, N310 and N311 of ue-TimersAndConstants of SIB1, in the full configuration", fun x => !fullSyncs x && x.isNot remoteUe),
   (applying "default configuration of SL-RLC1 of 9.2.4, associated with SRB1", fullRemote), (defaultL1, fun x => !fullRemote x), (defaultMacCellGroup, fun x => !fullRemote x)]
/-- In a full configuration, each of these only in its case:
    with reconfigurationWithSync in the spCellConfig of masterCellGroup, the UE releases all common radio configurations and uses the default values of 9.2.3 for T310, T311, N310 and N311, or for T311 only if sl-PathSwitchConfig is there; otherwise, that is after a re-establishment or in a resume, it uses the values of ue-TimersAndConstants of SIB1 for T301, T310, T311, N310 and N311, or for T311 only if it acts as L2 U2N Remote UE;
    an L2 U2N Remote UE, at the target side of the reconfiguration with sync, after a re-establishment or in a resume, applies the default configuration of SL-RLC1 of 9.2.4 and associates it with SRB1; any other UE applies the default L1 parameter values, except those that SIB1 gives, and the default MAC Cell Group configuration of 9.2.2. -/
abbrev fullStartsAgain : Rule (RrcDeed (fullStartCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := fullHeeds x ∧ siInCases x fullStartCases
  demands x := x.done = siDue x fullStartCases
  respected := reconfAt [("fullConfig", "true"), ("masterCellGroup", present), (generalWithSync, present)] (applying "default values of 9.2.3 for T310, T311, N310 and N311") [asSecurityOn]
  broken := reconfAt [("fullConfig", "true")] defaultMacCellGroup [remoteUe]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullStartsAgain.watch : Watch fullStartsAgain where read := rrcDeeds (fullStartCases.map (·.1))

def fullSrbCases : List (Act × SiCase) := [establishing "RLC entity of the SRB", applying "default SRB configuration of 9.2.1"].map fun d => (d, fun x => !fullRemote x && reconfBearerIn "SRB" generalSrbAdd x)
/-- In a full configuration, a UE that is no L2 U2N Remote UE on the side where it will be establishes an RLC entity and applies the default SRB configuration of 9.2.1 for each SRB of srb-ToAddModList, and for no other SRB; such a Remote UE does neither. -/
abbrev fullSetsSrbs : Rule (RrcDeed (fullSrbCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := fullHeeds x ∧ siInCases x fullSrbCases
  demands x := x.done = siDue x fullSrbCases
  respected := reconfAt [("fullConfig", "true"), (generalSrbAdd, "2")] (reconfOn (applying "default SRB configuration of 9.2.1") "SRB 2")
  broken := reconfAt [("fullConfig", "true"), (generalSrbAdd, "2")] (reconfOn (establishing "RLC entity of the SRB") "SRB 2") [remoteUe]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullSetsSrbs.watch : Watch fullSetsSrbs where read := rrcDeeds (fullSrbCases.map (·.1))

def fullAppSteps : List Act :=
  [informsUpper "release of all application layer measurement configurations", releasing "all application layer measurement configurations, with their fields in VarAppLayerIdleConfig and VarAppLayerPLMN-ListConfig",
   discarding "application layer measurement reports received from upper layers", considering "configured to send application layer measurement reports" "not"]
/-- In a full configuration, if the message has no measConfigAppLayerId, and only then, the UE tells upper layers that all application layer measurement configurations are released, releases them with their fields in VarAppLayerIdleConfig and VarAppLayerPLMN-ListConfig, discards the reports that it has received from upper layers, and takes itself as not configured to send such reports. -/
abbrev fullEndsAppLayer : Rule (RrcDeed fullAppSteps) where
  sources := [⟨"38.331", "5.3.5.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := fullHeeds x
  demands x := x.done = !x.message.has "measConfigAppLayerId"
  respected := reconfAt [("fullConfig", "true")] (discarding "application layer measurement reports received from upper layers")
  broken := reconfAt [("fullConfig", "true"), ("measConfigAppLayerId", "1")] (discarding "application layer measurement reports received from upper layers")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullEndsAppLayer.watch : Watch fullEndsAppLayer where read := rrcDeeds fullAppSteps

/-! ## The sessions and their bearers -/

/-- Kinds for `reconfHas`: a PDU session, an MBS session associated with a multicast MRB, in the configuration of the UE. -/
def fullPdu := "PDU session"
def fullMbs := "MBS session with a multicast MRB"
def fullSessionCases : List (Act × SiCase) :=
  [(releasing "SDAP entity of the session, as 37.324", fun x => reconfOwns x fullPdu || reconfOwns x fullMbs), (actsAs "5.3.5.6.4", fun x => reconfOwns x reconfDrbOfSdap), (actsAs "5.3.5.6.6", fun x => reconfOwns x "MRB")]
/-- The release of a bearer that the lists of the message ask for. -/
def fullAskedElsewhere {l : List Act} (x : RrcDeed l) : Bool := x.message.has generalDrbRelease || x.message.has generalMrbRelease
/-- In a full configuration the UE releases, for each PDU session that it has, the SDAP entity and each DRB associated with it, as 5.3.5.6.4 says; for each MBS session that has a multicast MRB, the SDAP entity and each of these MRBs, as 5.3.5.6.6 says. It does so also when the message adds the session again, and does none of this for what it does not have. -/
abbrev fullReleasesSessions : Rule (RrcDeed (fullSessionCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := fullHeeds x ∧ siInCases x fullSessionCases ∧ (siDue x fullSessionCases = true ∨ fullAskedElsewhere x = false)
  demands x := x.done = siDue x fullSessionCases
  respected := reconfAt [("fullConfig", "true")] (reconfOn (actsAs "5.3.5.6.4") "DRB 2") [reconfHas fullPdu "PDU 1", reconfHas reconfDrbOfSdap "DRB 2"]
  broken := reconfAt [("fullConfig", "true"), (generalDrbAdd, "3"), ("pdu-Session of DRB 3", "PDU 1")] (reconfOn (releasing "SDAP entity of the session, as 37.324") "PDU 1") [reconfHas fullPdu "PDU 1"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullReleasesSessions.watch : Watch fullReleasesSessions where read := rrcDeeds (fullSessionCases.map (·.1))

/-- The session is one of the UE, and this message adds no bearer of it. -/
def fullGone {l : List Act} (x : RrcDeed l) (m : RrcMessage) : Bool :=
  (reconfOwns x fullPdu && !m.fields.any fun (f, v) => f.startsWith "pdu-Session of " && v == reconfItem x) || (reconfOwns x fullMbs && !m.fields.any fun (f, v) => f.startsWith "mbs-SessionId of " && v == reconfItem x)
/-- The reconfiguration with sync of a message with fullConfig is completed for the MCG. -/
def fullSynced {l : List Act} (x : RrcDeed l) : Bool := reconfSyncedFor x "MCG" && x.pending.has "fullConfig" && reconfSyncs x.pending "MCG"
def fullTells := informsUpper "release of the user plane resources of a session that the full configuration does not add again"
/-- For each PDU session that the UE has and that drb-ToAddModList of a message with fullConfig does not add again, and for each MBS session with a multicast MRB that mrb-ToAddModList does not add again, the UE tells upper layers that its user plane resources are released: at once, but, if the message has a reconfiguration with sync, only once this one has succeeded. It does not tell it of a session that is added again. -/
abbrev fullTellsSessions : Rule (RrcDeed [fullTells]) where
  sources := [⟨"38.331", "5.3.5.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := fullHeeds x ∨ fullSynced x
  demands x := x.done = if fullHeeds x then fullGone x x.message && !fullSyncs (x.retag []) else fullGone x x.pending
  respected := reconfDoneAt (reconfAccessDone "MCG") [("fullConfig", "true"), ("masterCellGroup", present), (generalWithSync, present)] (reconfOn fullTells "PDU 1") [reconfHas fullPdu "PDU 1"]
  broken := reconfAt [("fullConfig", "true"), ("masterCellGroup", present), (generalWithSync, present)] (reconfOn fullTells "PDU 1") [asSecurityOn, reconfHas fullPdu "PDU 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullTellsSessions.watch : Watch fullTellsSessions where read := rrcDeeds [fullTells]

/-! ## The subjects -/

/-- A UE in NR-DC with an SCG and its configurations loses them; another changes its SCG in an LTM cell switch; a third loses an E-UTRA SCG. -/
def mrdcReleaseScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("mrdc-SecondaryCellGroupConfig", releaseValue)])) [asSecurityOn, generalNrScg, established "SRB3", mrdcOther, mrdcBapEntity, mrdcBapOf "SCG", reconfOn (timerRuns "T346a") "SCG"] [mrdcCases] ["SCG"] [] [actsAs "5.3.5.10"],
   reconfTurn (receivesRrc (reconfMsg [("mrdc-SecondaryCellGroupConfig", setupValue), ("mrdc-ReleaseAndAdd", "true")])) [asSecurityOn, generalNrScg, mrdcOther, reconfByLtm] [mrdcCases] ["SCG"] [] [actsAs "5.3.5.10"],
   reconfTurn (receivesRrc (reconfMsg [("mrdc-SecondaryCellGroupConfig", releaseValue)])) [asSecurityOn, generalEutraScg] [mrdcCases] [] [] [actsAs "5.3.5.10"]]
def mrdcReleaseSubject : Subject where
  title := "MR-DC release"
  members := [⟨mrdcReleases.watch⟩]
  scenario := mrdcReleaseScenario
  together := Or.inr (by decide +kernel)

/-- A UE with an SCG gets a full configuration with sync; an L2 U2N Remote UE gets one after a re-establishment. -/
def fullConfigurationScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("fullConfig", "true"), ("masterCellGroup", present), (generalWithSync, present), (generalSrbAdd, "1"), (generalSrbAdd, "2")])) [asSecurityOn, generalNrScg, reconfHas fullHeld "measConfig", reconfHas fullHeld "C-RNTI of the MCG"]
     [fullStartCases, fullSrbCases, fullAppSteps.map (·, siAlways)] ["SRB 1", "SRB 2"] ++ [(.deed, fullDrops "measConfig"), (.omission, fullDrops "C-RNTI of the MCG"), (.deed, actsAs "5.3.5.10")],
   reconfTurn (receivesRrc (reconfMsg [("fullConfig", "true"), (generalSrbAdd, "2"), ("measConfigAppLayerId", "1")])) [asSecurityOn, remoteUe] [fullStartCases, fullSrbCases, fullAppSteps.map (·, fun _ => false)] ["SRB 2"]]
def fullConfigurationSubject : Subject where
  title := "Full configuration"
  members := [⟨fullReleasesDedicated.watch⟩, ⟨fullReleasesMrDc.watch⟩, ⟨fullStartsAgain.watch⟩, ⟨fullSetsSrbs.watch⟩, ⟨fullEndsAppLayer.watch⟩]
  scenario := fullConfigurationScenario
  together := Or.inr (by decide +kernel)

/-- A UE with two PDU sessions and an MBS session keeps one of them in a full configuration without sync; another loses one in a handover. -/
def fullSessionsScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("fullConfig", "true"), (generalDrbAdd, "3"), ("pdu-Session of DRB 3", "PDU 1")])) [asSecurityOn, reconfHas fullPdu "PDU 1", reconfHas fullPdu "PDU 2", reconfHas fullMbs "MBS 1", reconfHas reconfDrbOfSdap "DRB 1", reconfHas reconfDrbOfSdap "DRB 2", reconfHas "MRB" "MRB 1"]
     [fullSessionCases] ["PDU 1", "PDU 2", "MBS 1", "DRB 1", "DRB 2", "DRB 4", "MRB 1"] ++ [(.omission, reconfOn fullTells "PDU 1"), (.deed, reconfOn fullTells "PDU 2"), (.deed, reconfOn fullTells "MBS 1")],
   rcfTurn (receivesRrc (reconfMsg [("fullConfig", "true"), ("masterCellGroup", present), (generalWithSync, present)])) [reconfHas fullPdu "PDU 1"] [] [reconfOn fullTells "PDU 1"] ++ uponCause (reconfAccessDone "MCG") [reconfOn fullTells "PDU 1"]]
def fullSessionsSubject : Subject where
  title := "Sessions and bearers in a full configuration"
  members := [⟨fullReleasesSessions.watch⟩, ⟨fullTellsSessions.watch⟩]
  scenario := fullSessionsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
