import FiveG.NrRrc.ReconfWords

/-! What the UE does with the fields of RRCReconfiguration (38.331 5.3.5.3, up to the content of the answer). Each rule reads a table: the deeds, each with the condition under which the text asks for it. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word stops)

/-! ## The first steps -/

def reconfDropsCondEntries := discarding "entries of condReconfigList, in the VarConditionalReconfig of the MCG and of the SCG, except those with subsequentCondReconfig"
/-- Facts: the configuration received stays within the temporary restriction that the UE last indicated in musim-CapRestriction; the UE has SDAP and PDCP configurations of the source RAT. -/
def reconfWithinRestriction := fact "receiving a configuration within the restriction of its last musim-CapRestriction"
def reconfHasSourceConfig := fact "with SDAP and PDCP configurations of all RBs from the source E-UTRA"
def reconfReusesSource := applying "SDAP and PDCP configurations of the source RAT, as they were before the handover"
def reconfFirstCases : List (Act × SiCase) :=
  [(reconfDropsCondEntries, fun x => x.is reconfByCond && x.is reconfCondAfterT311), (stops t348, fun x => x.runs t348 && x.is reconfWithinRestriction),
   (reconfReusesSource, fun x => reconfWay x == reconfOtherRat && !reconfFull x && x.is generalTo5gc && x.is reconfHasSourceConfig)] ++ reestDapsDeeds.map (fun d => (d, siField "daps-SourceRelease"))

/-- On RRCReconfiguration, before anything else, each of these only in its case:
    when a conditional reconfiguration is executed upon a cell selection made while T311 ran, the UE removes the entries of both condReconfigList but those with subsequentCondReconfig;
    with daps-SourceRelease, it resets the source MAC and releases its configuration, releases for each DAPS bearer the RLC entities with their logical channel for the source SpCell and reconfigures PDCP to release DAPS, releases for each SRB the PDCP and RLC entities with the logical channel for the source SpCell, releases the physical channel configuration of the source SpCell and discards the keys used there;
    while T348 runs, it stops T348 if the configuration stays within the restriction that it last indicated in musim-CapRestriction; when otherConfig releases musim-CapabilityRestrictionConfig, 5.3.5.9 stops this timer too, and the rule leaves it to that clause;
    in a handover from another RAT without fullConfig, connected to 5GC, it re-uses the SDAP and PDCP configurations that it has from the source RAT. -/
abbrev reconfFirstSteps : Rule (RrcDeed (reconfFirstCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ (x.deed ≠ stops t348 ∨ resumeSetOtherwise "musim-CapabilityRestrictionConfig" setupValue (x.retag []) = false) ∧ siInCases x reconfFirstCases
  demands x := x.done = siDue x reconfFirstCases
  respected := reconfAt [("daps-SourceRelease", "true")] (releasing "physical channel configuration of the source SpCell")
  broken := reconfAt [] (stops t348) [timerRuns t348]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfFirstSteps.watch : Watch reconfFirstSteps where read := rrcDeeds (reconfFirstCases.map (·.1))

/-- On an RRCReconfiguration that does not come from another RAT, the UE performs the full configuration of 5.3.5.11 if the message has fullConfig, and only then; nor does it on one from another RAT without fullConfig. -/
abbrev reconfFullConfiguration : Rule (RrcDeed [actsAs "5.3.5.11"]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ (reconfWay x ≠ reconfOtherRat ∨ reconfFull x = false)
  demands x := x.done = reconfFull x
  respected := reconfAt [("fullConfig", "true")] (actsAs "5.3.5.11")
  broken := reconfAt [] (actsAs "5.3.5.11")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfFullConfiguration.watch : Watch reconfFullConfiguration where read := rrcDeeds [actsAs "5.3.5.11"]

/-! ## Cell groups, keys and bearers -/

/-- The new master key of an LTM cell switch is in place. -/
def reconfLtmKeyUpdated := carriesOut "update of the master key that 5.3.5.18.6 requires"
def reconfScgIs (kind : String) : SiCase := fun x => x.message.says "mrdc-SecondaryCellGroupConfig" setupValue && x.message.says "mrdc-SecondaryCellGroup" kind
def reconfGroupCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.5" "masterCellGroup", siField "masterCellGroup"), (actsAs "5.3.5.5" "secondaryCellGroup", siField "secondaryCellGroup"), (actsAs "5.3.5.7" "masterKeyUpdate", siField "masterKeyUpdate"),
   (actsAs "5.3.5.7" "sk-Counter", fun x => x.message.has "sk-Counter" && (x.isNot reconfByLtm || (x.is reconfLtmNewKey && x.didEarlier reconfLtmKeyUpdated))),
   (actsAs "5.3.5.10", fun x => x.message.says "mrdc-SecondaryCellGroupConfig" releaseValue || (x.message.says "mrdc-SecondaryCellGroupConfig" setupValue && x.message.has "mrdc-ReleaseAndAdd")),
   (actsAs "5.3.5.3" "nr-SCG", reconfScgIs "nr-SCG"), (actsAs "36.331 5.3.5.3" "eutra-SCG", reconfScgIs "eutra-SCG"),
   (actsAs "5.3.5.6" "radioBearerConfig", siField "radioBearerConfig"), (actsAs "5.3.5.6" "radioBearerConfig2", siField "radioBearerConfig2")]

/-- For each of these fields of RRCReconfiguration, and only with it, the UE acts as its clause says: masterCellGroup and secondaryCellGroup, 5.3.5.5; masterKeyUpdate, 5.3.5.7; sk-Counter, 5.3.5.7, but for a message applied in an LTM cell switch only if that one requires a new master key, and only once the master key is updated; radioBearerConfig and radioBearerConfig2, 5.3.5.6.
    When mrdc-SecondaryCellGroupConfig is set to setup, the UE applies the RRCReconfiguration in nr-SCG as 5.3.5.3 says, or the E-UTRA message in eutra-SCG as 36.331 5.3.5.3 says, and with mrdc-ReleaseAndAdd it performs the MR-DC release of 5.3.5.10; it performs that one also when the field is set to release. What the full configuration of 5.3.5.11 releases in this way is left to that clause. -/
abbrev reconfAppliesGroups : Rule (RrcDeed (reconfGroupCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ (reconfFull x && !siDue x reconfGroupCases && x.deed == actsAs "5.3.5.10") = false ∧ siInCases x reconfGroupCases
  demands x := x.done = siDue x reconfGroupCases
  respected := reconfAt [("masterCellGroup", present)] (actsAs "5.3.5.5" "masterCellGroup")
  broken := reconfAt [("mrdc-SecondaryCellGroupConfig", releaseValue)] (actsAs "5.3.5.10") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfAppliesGroups.watch : Watch reconfAppliesGroups where read := rrcDeeds (reconfGroupCases.map (·.1))

/-! ## The other fields -/

/-- The fields that are left to a clause of their own, each with this clause. -/
def reconfFieldClauses : List (String × Act) :=
  [("measConfig", actsAs "5.5.2" "measConfig"), ("dedicatedSIB1-Delivery", actsAs "5.2.2.4.2" "dedicatedSIB1-Delivery"), ("dedicatedSystemInformationDelivery", actsAs "5.2.2.4" "dedicatedSystemInformationDelivery"),
   ("dedicatedPosSysInfoDelivery", actsAs "5.2.2.4.16" "dedicatedPosSysInfoDelivery"), ("otherConfig", actsAs "5.3.5.9"), ("bap-Config", actsAs "5.3.5.12"), ("conditionalReconfiguration", actsAs "5.3.5.13"),
   ("sl-ConfigDedicatedNR", actsAs "5.3.5.14" "sl-ConfigDedicatedNR"), ("sl-L2RelayUE-Config", actsAs "5.3.5.15"), ("sl-L2RemoteUE-Config", actsAs "5.3.5.16" "sl-L2RemoteUE-Config"), ("dedicatedPagingDelivery", actsAs "5.3.2.3"),
   ("sl-ConfigDedicatedEUTRA-Info", actsAs "36.331 5.3.10 and 5.5.2 for V2X sidelink communication"), ("ul-GapFR2-Config", actsAs "5.3.5.13c"), ("musim-GapConfig", actsAs "5.3.5.9a"), ("appLayerMeasConfig", actsAs "5.3.5.13d"),
   ("aerial-Config", applying "aerial-Config"), ("sl-IndirectPathAddChange", actsAs "5.3.5.17.2.2"), ("n3c-IndirectPathConfigRelay", actsAs "5.3.5.17.3.3")]
def reconfOnDemand := "request of SIBs or posSIBs in RRC_CONNECTED of 5.2.2.3.5"
def reconfInList (list inner : String) : SiCase := fun x => x.message.has list && x.message.has inner
def reconfLtmNrDc (f : String) : SiCase := fun x => x.message.says "ltm-ConfigNRDC" setupValue && x.message.has f
/-- The fields that are set to setup or to another value, or that have parts, each with what it asks for. -/
def reconfPartCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.12a.1.1", reconfInList "iab-IP-AddressConfigurationList" "iab-IP-AddressToReleaseList"), (actsAs "5.3.5.12a.1.2", reconfInList "iab-IP-AddressConfigurationList" "iab-IP-AddressToAddModList"),
   (actsAs "5.3.5.17.3.2", fun x => x.message.has "n3c-IndirectPathAddChange" || x.message.has "n3c-ExtIndirectPathAddChange"),
   (resumeToProvide reconfOnDemand, resumeSetTo "onDemandSIB-Request" setupValue), (resumeNotToProvide reconfOnDemand, resumeSetOtherwise "onDemandSIB-Request" setupValue),
   (stops t350, fun x => x.runs t350 && (resumeSetOtherwise "onDemandSIB-Request" setupValue x || ((x.message.has "dedicatedSystemInformationDelivery" || x.message.has "dedicatedPosSysInfoDelivery") && x.is siAllAsked))),
   (actsAs "5.7.14", resumeSetTo "ue-TxTEG-RequestUL-TDOA-Config" setupValue), (releasing "configuration of UE positioning assistance information", resumeSetOtherwise "ue-TxTEG-RequestUL-TDOA-Config" setupValue),
   (actsAs "5.3.5.18.1" "ltm-Config", resumeSetTo "ltm-Config" setupValue), (ltmRelease, fun x => resumeSetOtherwise "ltm-Config" setupValue x || resumeSetOtherwise "ltm-ConfigNRDC" setupValue x),
   (actsAs "5.3.5.18.1" "ltm-ConfigNRDC", reconfLtmNrDc "ltm-ConfigurationSCG"), (actsAs "5.3.5.18.10", reconfLtmNrDc "ltm-SK-CounterConfigToReleaseList"), (actsAs "5.3.5.18.9", reconfLtmNrDc "ltm-SK-CounterConfigToAddModList"),
   (carriesOut "SRS transmission for positioning with bandwidth aggregation, as SRS-PosResourceSetLinkedForAggBW and 38.211 say", resumeSetTo "srs-PosResourceSetAggBW-CombinationList" setupValue),
   (releasing "all the configuration of SRS-PosResourceSetLinkedForAggBW", resumeSetOtherwise "srs-PosResourceSetAggBW-CombinationList" setupValue)]
/-- The three fields by which the UE has to give its gap requirements. -/
def reconfProvisions : List (String × String) := [("needForGapsConfigNR", resumeGapsNr), ("needForGapNCSG-ConfigNR", resumeNcsgNr), ("needForGapNCSG-ConfigEUTRA", resumeNcsgEutra)]
def reconfFieldCases : List (Act × SiCase) :=
  reconfFieldClauses.map (fun (f, d) => (d, siField f)) ++ reconfPartCases ++ reconfProvisions.map (fun (f, w) => (resumeToProvide w, resumeSetTo f setupValue)) ++ reconfProvisions.map (fun (f, w) => (resumeNotToProvide w, resumeSetOtherwise f setupValue))

/-- For each of these fields of RRCReconfiguration, and only with it, the UE acts as its clause says: measConfig, 5.5.2; dedicatedSIB1-Delivery, 5.2.2.4.2; dedicatedSystemInformationDelivery, 5.2.2.4; dedicatedPosSysInfoDelivery, 5.2.2.4.16; otherConfig, 5.3.5.9; bap-Config, 5.3.5.12; conditionalReconfiguration, 5.3.5.13; sl-ConfigDedicatedNR, 5.3.5.14; sl-L2RelayUE-Config, 5.3.5.15; sl-L2RemoteUE-Config, 5.3.5.16; dedicatedPagingDelivery, 5.3.2.3; sl-ConfigDedicatedEUTRA-Info, 36.331 5.3.10 and 5.5.2; ul-GapFR2-Config, 5.3.5.13c; musim-GapConfig, 5.3.5.9a; appLayerMeasConfig, 5.3.5.13d; sl-IndirectPathAddChange, 5.3.5.17.2.2; n3c-IndirectPathAddChange or n3c-ExtIndirectPathAddChange, 5.3.5.17.3.2; n3c-IndirectPathConfigRelay, 5.3.5.17.3.3; in iab-IP-AddressConfigurationList, the list to release, 5.3.5.12a.1.1, and the list to add or modify, 5.3.5.12a.1.2. It applies aerial-Config.
    Set to setup, or else set otherwise: needForGapsConfigNR, needForGapNCSG-ConfigNR and needForGapNCSG-ConfigEUTRA make the UE take itself as configured, or not, to provide that information, and onDemandSIB-Request to request SIBs in RRC_CONNECTED; ue-TxTEG-RequestUL-TDOA-Config makes it perform 5.7.14, or release that configuration; ltm-Config, perform 5.3.5.18.1, or the release of 5.3.5.18.7; ltm-ConfigNRDC, perform 5.3.5.18.1, 5.3.5.18.10 and 5.3.5.18.9 for ltm-ConfigurationSCG, the sk-Counter list to release and the one to add or modify, where they are there, or the release of 5.3.5.18.7; srs-PosResourceSetAggBW-CombinationList, transmit SRS for positioning with that aggregation, or release all its configuration.
    T350 stops, if it runs, when onDemandSIB-Request is not set to setup, and when one of the two deliveries of system information completes what the UE requested in DedicatedSIBRequest. -/
abbrev reconfAppliesFields : Rule (RrcDeed (reconfFieldCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ reconfJudged x reconfFieldCases [ltmRelease, stops t350]
  demands x := x.done = siDue x reconfFieldCases
  respected := reconfAt [("onDemandSIB-Request", releaseValue)] (stops t350) [timerRuns t350]
  broken := reconfAt [("needForGapsConfigNR", releaseValue)] (resumeToProvide resumeGapsNr)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfAppliesFields.watch : Watch reconfAppliesFields where read := rrcDeeds (reconfFieldCases.map (·.1))

def reconfForwardsNas (element : String) : Act := reconfOn (forwardsUpper "element of dedicatedNAS-MessageList") element
def reconfNasBefore {l : List Act} (x : RrcDeed l) : List String := (x.earlier.filter fun a => FiveG.NrIdle.kind a == forwardsUpper "element of dedicatedNAS-MessageList").map fun a => word a.about
/-- The UE forwards to upper layers each element of dedicatedNAS-MessageList, in the order of the list, and no other element. -/
abbrev reconfForwardsNasInOrder : Rule (RrcDeed [forwardsUpper "element of dedicatedNAS-MessageList"]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x
  demands x := if x.done then (reconfNasBefore x ++ [reconfItem x]).isPrefixOf (x.message.all generalNasList) = true else (x.message.all generalNasList).contains (reconfItem x) = false
  respected := reconfAt [(generalNasList, "a"), (generalNasList, "b")] (reconfForwardsNas "b") (earlier := [reconfForwardsNas "a"])
  broken := reconfAt [(generalNasList, "a"), (generalNasList, "b")] (reconfForwardsNas "b")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfForwardsNasInOrder.watch : Watch reconfForwardsNasInOrder where read := rrcDeeds [forwardsUpper "element of dedicatedNAS-MessageList"]

/-! ## Application layer measurements kept from RRC_IDLE or RRC_INACTIVE -/

/-- An application layer measurement configuration with appLayerIdleInactiveConfig ends: the message has appLayerMeasConfig, and the RPLMN is outside the list or the reports are not allowed. -/
def reconfAppLayerEnds : SiCase := fun x => x.is appLayerWithIdle && x.message.has "appLayerMeasConfig" && (x.is setupRplmnOutOfAppList || !x.message.has "idleInactiveReportAllowed")
def reconfAppCases : List (Act × SiCase) := setupAppLayerSteps.map fun d => (d, reconfAppLayerEnds)
/-- When RRCReconfiguration has appLayerMeasConfig, the UE ends each application layer measurement configuration with appLayerIdleInactiveConfig if the RPLMN is not in plmn-IdentityList of VarAppLayerPLMN-ListConfig, or if the message lacks idleInactiveReportAllowed: it forwards measConfigAppLayerId and tells upper layers of the release, releases the configuration with its fields in VarAppLayerIdleConfig and VarAppLayerPLMN-ListConfig, discards the reports not fully submitted and takes itself as not configured to report for it. -/
abbrev reconfEndsAppLayer : Rule (RrcDeed setupAppLayerSteps) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ siDue x reconfAppCases
  demands x := x.done = true
  respected := reconfAt [("appLayerMeasConfig", present)] appLayerDiscardReports [appLayerWithIdle]
  broken := reconfAt [("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")] appLayerForward [appLayerWithIdle, setupRplmnOutOfAppList] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfEndsAppLayer.watch : Watch reconfEndsAppLayer where read := rrcDeeds setupAppLayerSteps

/-- The UE releases its SCG on this message: NR asks for the MR-DC release, or E-UTRA or NR has already triggered the release. -/
def reconfScgGoes {l : List Act} (x : RrcDeed l) : Bool :=
  x.message.says "mrdc-SecondaryCellGroupConfig" releaseValue || x.message.has "mrdc-ReleaseAndAdd" || x.earlier.any fun a => a.name == "5.3.5.4" || a.name == "5.3.5.10"
/-- An RRCReconfiguration with appLayerMeasConfig does not make the UE release with its variables a configuration with appLayerIdleInactiveConfig while the RPLMN is in the list and idleInactiveReportAllowed is there; one without appLayerMeasConfig never does. The release of the SCG is left aside: by 5.3.5.4 it ends the application layer configurations of the SCG. -/
abbrev reconfKeepsAppLayer : Rule (RrcDeed [appLayerReleaseWithVariables]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ x.is appLayerWithIdle ∧ reconfFull x = false ∧ reconfScgGoes x = false ∧ (x.message.has "appLayerMeasConfig" = false ∨ (x.message.has "idleInactiveReportAllowed" ∧ x.isNot setupRplmnOutOfAppList ∧ x.message.has "measConfigAppLayerToReleaseList" = false))
  demands x := x.done = false
  respected := reconfAt [("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")] appLayerReleaseWithVariables [appLayerWithIdle] (done := false)
  broken := reconfAt [] appLayerReleaseWithVariables [appLayerWithIdle]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfKeepsAppLayer.watch : Watch reconfKeepsAppLayer where read := rrcDeeds [appLayerReleaseWithVariables]

/-- When RRCReconfiguration has appLayerMeasConfig and idleInactiveReportAllowed and the UE has an application layer measurement configuration with appLayerIdleInactiveConfig, which the RPLMN has not made it release, it initiates the procedure of 5.7.16.2, and only once RRCReconfigurationComplete is transmitted. Without these conditions RRCReconfiguration makes it initiate no such procedure. -/
abbrev reconfReportsAppLayer : Rule (RrcDeed [resumeReportsIdleLogs]) where
  sources := [⟨"38.331", "5.3.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x
  demands x := if x.is appLayerWithIdle && x.isNot setupRplmnOutOfAppList && resumeAppIdleAllowed (x.retag []) then x.done = true ∧ reconfAnswered x = true else x.done = false
  respected := reconfAt [("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")] resumeReportsIdleLogs [appLayerWithIdle] (earlier := [submitsNamed rrcReconfigurationComplete])
  broken := reconfAt [("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")] resumeReportsIdleLogs [appLayerWithIdle]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfReportsAppLayer.watch : Watch reconfReportsAppLayer where read := rrcDeeds [resumeReportsIdleLogs]

/-! ## The subjects -/

/-- A UE releases the source of a DAPS handover; another comes from E-UTRA with the configurations of its bearers; a third gets a full configuration. -/
def reconfFirstScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("daps-SourceRelease", "true")])) [asSecurityOn] [reconfFirstCases, [(actsAs "5.3.5.11", fun _ => false)]],
   reconfTurn (receivesRrc (reconfMsg [("masterCellGroup", present)]) reconfOtherRat) [asSecurityOn, generalTo5gc, reconfHasSourceConfig] [reconfFirstCases, reconfGroupCases],
   reconfTurn (receivesRrc (reconfMsg [("fullConfig", "true"), ("sk-Counter", "1"), ("masterKeyUpdate", present)])) [asSecurityOn] [[(actsAs "5.3.5.11", siAlways)], reconfGroupCases]]
def reconfFirstSubject : Subject where
  title := "First steps of a reconfiguration, cell groups, keys and bearers"
  members := [⟨reconfFirstSteps.watch⟩, ⟨reconfFullConfiguration.watch⟩, ⟨reconfAppliesGroups.watch⟩]
  scenario := reconfFirstScenario
  together := Or.inr (by decide +kernel)

/-- A UE gets NAS messages, LTM and gap configurations and system information that completes its request; a second ends its application layer configuration; a third reports it once it has answered. -/
def reconfFieldsScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [(generalNasList, "a"), (generalNasList, "b"), ("ltm-Config", setupValue), ("needForGapsConfigNR", setupValue), ("needForGapNCSG-ConfigNR", releaseValue), ("dedicatedSystemInformationDelivery", present)]))
     [asSecurityOn, timerRuns t350, siAllAsked] [reconfFieldCases] ++ [(.deed, reconfForwardsNas "a"), (.deed, reconfForwardsNas "b")],
   reconfTurn (receivesRrc (reconfMsg [("appLayerMeasConfig", present)])) [asSecurityOn, appLayerWithIdle] [reconfFieldCases, reconfAppCases],
   reconfTurn (receivesRrc (reconfMsg [("appLayerMeasConfig", present), ("idleInactiveReportAllowed", "true")])) [asSecurityOn, appLayerWithIdle] [[(appLayerReleaseWithVariables, fun _ => false)]] ++ [(.deed, submitsNamed rrcReconfigurationComplete), (.deed, resumeReportsIdleLogs)]]
def reconfFieldsSubject : Subject where
  title := "The other fields of a reconfiguration"
  members := [⟨reconfAppliesFields.watch⟩, ⟨reconfForwardsNasInOrder.watch⟩, ⟨reconfEndsAppLayer.watch⟩, ⟨reconfKeepsAppLayer.watch⟩, ⟨reconfReportsAppLayer.watch⟩]
  scenario := reconfFieldsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
