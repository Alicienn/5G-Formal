import FiveG.Mac.Control

/-! The MAC CEs that a UE receives, and the queries that it sends (38.321 5.18), without those of IAB nodes and network-controlled repeaters, which are in `CeHandlingIab.lean`.

* A MAC CE is the cause `receivesCe name values cell what`: its name without the words MAC CE, what it carries, the Serving Cell on which or for which it came, and what it acts on when a rule needs it. The format belongs to clause 6: `values` is any numbering of the content.
* The things that a CE activates are named by the words of `initiallyOff` and `ceRows`; `configured thing [] cell` says that RRC configured them.
* A query, once triggered, is stated pending with `pendingFact` until it is cancelled, as the reports of `Reports.lean` are. A bit rate query of a logical channel is about `rateKey lc direction`, a bit rate query of a QoS flow about its number.
* The MAC CEs put in a MAC PDU are the deeds `includesFor item key`; the items are the words of `ceOrder`. `fitsFor item key` says that the resources of the transmission can take the CE of this query with its subheader. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## MAC CEs handed to lower layers -/

def spCsiRsSets := "SP CSI-RS/CSI-IM Resource Set"
def aperiodicTriggerStates := "Aperiodic CSI Trigger State"
def pdschTciStates := "TCI states for PDSCH"
def pdcchTciStates := "TCI state of a CORESET"
def spCsiPucch := "SP CSI reporting on PUCCH"
def spSrsSets := "SP SRS Resource Set"
def srsSpatialInfo := "spatial relation of SRS resources"
def pucchSpatial := "spatial relation of a PUCCH resource"
def zpCsiRsSets := "SP ZP CSI-RS Resource Set"
def srsPathlossRs := "pathloss reference RS of an SRS resource"
def puschPathlossRs := "pathloss reference RS of PUSCH"
def spPosSrsSets := "SP Positioning SRS resource set"
def pucchPowerSets := "PUCCH power control set for multiple TRP PUCCH repetition"
def unifiedTciStates := "unified TCI states"
def bfdResources := "beam failure detection resources"
def psiDiscard := "PSI-based SDU discard"
def candidateTciStates := "TCI states of an LTM candidate cell"
def aggregatedPosSrs := "aggregated SP Positioning SRS resource set"
def candidateCsiSets := "SP CSI-RS/CSI-IM resource sets of an LTM candidate cell"
def pathlossOffsets := "pathloss offset of a joint or UL TCI state"
def cliSets := "SP CLI measurement resource set"
def onDemandSsb := "on-demand SSB"

def candidateTciCe := "Candidate Cell TCI States Activation/Deactivation"
def pathlossOffsetCe := "Pathloss Offset Update"
def onDemandSsbCe := "On-demand SSB Activation/Deactivation"
def spCsiPucchCe := "SP CSI reporting on PUCCH Activation/Deactivation"
def enhSpCsiPucchCe := "Enhanced SP CSI reporting on PUCCH Activation/Deactivation"

def tciLists : List String := ["simultaneousTCI-UpdateList1", "simultaneousTCI-UpdateList2"]
def spatialLists : List String := ["simultaneousSpatial-UpdatedList1", "simultaneousSpatial-UpdatedList2"]
def uTciLists : List String := ["simultaneousU-TCI-UpdateList1", "simultaneousU-TCI-UpdateList2", "simultaneousU-TCI-UpdateList3", "simultaneousU-TCI-UpdateList4"]

/-- One MAC CE whose content goes to lower layers. `target`: what the network activates, selects or updates with it, one of these things for each use that the text gives. `single`: it may concern one Serving Cell. `lists`: the lists of Serving Cells that it may concern as a whole.
From: 38.321 5.18.2, 38.321 5.18.4, 38.321 5.18.16 -/
structure CeRow where
  ce : String
  targets : List String
  single : Bool := true
  lists : List String := []
deriving DecidableEq

/-- The MAC CEs of 5.18.2 to 5.18.9, 5.18.14 to 5.18.17, 5.18.22 to 5.18.25, 5.18.33, 5.18.36 to 5.18.39, 5.18.41 and 5.18.42, in this order. -/
def ceRows : List CeRow := [
  { ce := "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation", targets := [spCsiRsSets] },
  { ce := "Aperiodic CSI Trigger State Subselection", targets := [aperiodicTriggerStates] },
  { ce := "TCI States Activation/Deactivation for UE-specific PDSCH", targets := [pdschTciStates], lists := tciLists },
  { ce := "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH", targets := [pdschTciStates] },
  { ce := "TCI State Indication for UE-specific PDCCH", targets := [pdcchTciStates], lists := tciLists },
  { ce := "Enhanced TCI States Indication for UE-specific PDCCH", targets := [pdcchTciStates], lists := tciLists },
  { ce := "cross-RRH TCI State Indication for UE-specific PDCCH", targets := [pdcchTciStates], lists := tciLists },
  { ce := spCsiPucchCe, targets := [spCsiPucch] },
  { ce := enhSpCsiPucchCe, targets := [spCsiPucch] },
  { ce := "SP SRS Activation/Deactivation", targets := [spSrsSets] },
  { ce := "Enhanced SP/AP SRS Spatial Relation Indication", targets := [spSrsSets, srsSpatialInfo] },
  { ce := "SP/AP SRS TCI State Indication", targets := [spSrsSets] },
  { ce := "PUCCH spatial relation Activation/Deactivation", targets := [pucchSpatial] },
  { ce := "Enhanced PUCCH spatial relation Activation/Deactivation", targets := [pucchSpatial] },
  { ce := "PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition", targets := [pucchSpatial] },
  { ce := "SP ZP CSI-RS Resource Set Activation/Deactivation", targets := [zpCsiRsSets] },
  { ce := "SRS Pathloss Reference RS Update", targets := [srsPathlossRs] },
  { ce := "PUSCH Pathloss Reference RS Update", targets := [puschPathlossRs] },
  { ce := "Serving Cell set based SRS Spatial Relation Indication", targets := [srsSpatialInfo], single := false, lists := spatialLists },
  { ce := "Serving Cell Set based SRS TCI State Indication", targets := [srsSpatialInfo], single := false, lists := spatialLists },
  { ce := "SP Positioning SRS Activation/Deactivation", targets := [spPosSrsSets] },
  { ce := "PUCCH Power Control Set Update for multiple TRP PUCCH repetition", targets := [pucchPowerSets] },
  { ce := "Unified TCI States Activation/Deactivation", targets := [unifiedTciStates], lists := uTciLists },
  { ce := differentialKoffset, targets := [differentialKoffset] },
  { ce := "BFD-RS Indication", targets := [bfdResources] },
  { ce := "Enhanced Unified TCI States Activation/Deactivation", targets := [unifiedTciStates], lists := uTciLists },
  { ce := candidateTciCe, targets := [candidateTciStates] },
  { ce := "Aggregated SP Positioning SRS Activation/Deactivation", targets := [aggregatedPosSrs] },
  { ce := "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell", targets := [candidateCsiSets] },
  { ce := pathlossOffsetCe, targets := [pathlossOffsets] },
  { ce := "SP CLI Measurement Resource Set Activation/Deactivation", targets := [cliSets] },
  { ce := onDemandSsbCe, targets := [onDemandSsb] }]

/-- The MAC CE that this step receives is one of these. -/
def ceIn (names : List String) (s : Step) : Bool := s.saying == .cause && s.act.verb == "receives the MAC CE" && names.contains s.act.name
/-- The Serving Cells of this list, `list`, are configured: the MAC CE is then said to come with `value := list` when it concerns all of them, and with an empty value when it concerns the Serving Cell of `about`. -/
def ceFor (ce : String) (values : List Int) (c : String) (list : String := "") : Act := receivesCe ce values c list
def readCeInfo := look (answering "ceInfo" (ceIn (ceRows.map (·.ce))))

/-- Each MAC CE of `ceRows` that the entity receives makes it give lower layers what this MAC CE carries, whatever it activates, deactivates, selects or updates. -/
abbrev ceToLowerLayers : Rule (Answer "ceInfo") where
  sources := [⟨"38.321", "5.18.2"⟩, ⟨"38.321", "5.18.3"⟩, ⟨"38.321", "5.18.4"⟩, ⟨"38.321", "5.18.5"⟩, ⟨"38.321", "5.18.6"⟩, ⟨"38.321", "5.18.7"⟩, ⟨"38.321", "5.18.8"⟩, ⟨"38.321", "5.18.9"⟩, ⟨"38.321", "5.18.14"⟩, ⟨"38.321", "5.18.15"⟩, ⟨"38.321", "5.18.16"⟩, ⟨"38.321", "5.18.17"⟩, ⟨"38.321", "5.18.22"⟩, ⟨"38.321", "5.18.23"⟩, ⟨"38.321", "5.18.24"⟩, ⟨"38.321", "5.18.25"⟩, ⟨"38.321", "5.18.33"⟩, ⟨"38.321", "5.18.36"⟩, ⟨"38.321", "5.18.37"⟩, ⟨"38.321", "5.18.38"⟩, ⟨"38.321", "5.18.39"⟩, ⟨"38.321", "5.18.41"⟩, ⟨"38.321", "5.18.42"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (ceRows.any fun w => w.ce == x.act.name) = true
  demands x := x.does (indicates lower x.act.name x.act.about x.act.numbers) = true
  respected := answer "ceInfo" (ceFor "SP SRS Activation/Deactivation" [1, 4] "PCell") [indicates lower "SP SRS Activation/Deactivation" "PCell" [1, 4]]
  broken := answer "ceInfo" (ceFor "SP SRS Activation/Deactivation" [1, 4] "PCell") [indicates lower "SP SRS Activation/Deactivation" "PCell" [0, 4]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceToLowerLayers.watch : Watch ceToLowerLayers where read := readCeInfo

/-- This TCI state, or this resource set, is configured for the LTM candidate cell. -/
def candidateHas (what c thing : String) : Act := fact what c thing
/-- What is configured for a candidate cell, or for all when `c` is empty. -/
def candidateThings (m : Memory) (what c : String) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == what && (c == "" || f.value == c)).map (·.about)
/-- The network may use this MAC CE here: on a thing that is configured, for one Serving Cell or for a whole list, as its row says; a Differential Koffset is for a cell of a non-terrestrial network. -/
def ceAllowed (x : Answer "ceInfo") : Bool := ceRows.any fun w => w.ce == x.act.name && (if x.act.value == "" || w.lists == [] then w.single else w.lists.contains x.act.value) &&
  (if w.ce == differentialKoffset then x.m.is (nonTerrestrial x.act.about) else w.targets.any fun t => x.m.has t x.act.about || candidateThings x.m t x.act.value != [])

/-- The network may activate, deactivate, select, indicate or update what is configured with the MAC CE that `ceRows` gives for it, on one Serving Cell or, for the TCI states of PDSCH, PDCCH and the unified ones and for the SRS of a set of cells, on the Serving Cells of one of the lists of the row; and give the Differential Koffset of a Serving Cell of a non-terrestrial network. -/
abbrev networkMaySendCe : Rule (Answer "ceInfo") where
  sources := [⟨"38.321", "5.18.2"⟩, ⟨"38.321", "5.18.3"⟩, ⟨"38.321", "5.18.4"⟩, ⟨"38.321", "5.18.5"⟩, ⟨"38.321", "5.18.6"⟩, ⟨"38.321", "5.18.7"⟩, ⟨"38.321", "5.18.8"⟩, ⟨"38.321", "5.18.9"⟩, ⟨"38.321", "5.18.14"⟩, ⟨"38.321", "5.18.15"⟩, ⟨"38.321", "5.18.16"⟩, ⟨"38.321", "5.18.17"⟩, ⟨"38.321", "5.18.22"⟩, ⟨"38.321", "5.18.23"⟩, ⟨"38.321", "5.18.24"⟩, ⟨"38.321", "5.18.25"⟩, ⟨"38.321", "5.18.33"⟩, ⟨"38.321", "5.18.36"⟩, ⟨"38.321", "5.18.37"⟩, ⟨"38.321", "5.18.38"⟩, ⟨"38.321", "5.18.39"⟩, ⟨"38.321", "5.18.41"⟩, ⟨"38.321", "5.18.42"⟩]
  strength := .may
  actors := ["network"]
  applies x := (ceRows.any fun w => w.ce == x.act.name) = true
  demands x := ceAllowed x = true
  respected := answer "ceInfo" (ceFor "SP SRS Activation/Deactivation" [1, 4] "PCell") [indicates lower "SP SRS Activation/Deactivation" "PCell" [1, 4]] { facts := [configured spSrsSets [] "PCell"] }
  broken := answer "ceInfo" (ceFor "Serving Cell set based SRS Spatial Relation Indication" [3] "PCell") [indicates lower "Serving Cell set based SRS Spatial Relation Indication" "PCell" [3]] { facts := [configured srsSpatialInfo [] "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMaySendCe.watch : Watch networkMaySendCe where read := readCeInfo

/-! ### What some of them add -/

def readOnDemandSsb := look (answering "ceOnDemandSsb" (ceIn [onDemandSsbCe]))
/-- What an On-demand SSB Activation/Deactivation MAC CE carries goes to upper layers too. -/
abbrev onDemandSsbToUpper : Rule (Answer "ceOnDemandSsb") where
  sources := [⟨"38.321", "5.18.42"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = onDemandSsbCe
  demands x := x.does (indicates upper onDemandSsbCe x.act.about x.act.numbers) = true
  respected := answer "ceOnDemandSsb" (ceFor onDemandSsbCe [1] "SCell1") [indicates upper onDemandSsbCe "SCell1" [1], indicates lower onDemandSsbCe "SCell1" [1]]
  broken := answer "ceOnDemandSsb" (ceFor onDemandSsbCe [1] "SCell1") [indicates lower onDemandSsbCe "SCell1" [1]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onDemandSsbToUpper.watch : Watch onDemandSsbToUpper where read := readOnDemandSsb

/-- The entity changes a value that RRC configured. -/
def changesRrcValue (what : String) (c : String := "") : Act := { verb := "changes the value configured by RRC", name := what, about := c }
def readPathlossOffset := look (answering "cePathlossOffset" (ceIn [pathlossOffsetCe]))
/-- The pathloss offsets of a Pathloss Offset Update MAC CE leave those of the RRC configuration as they are. -/
abbrev pathlossOffsetKeepsRrc : Rule (Answer "cePathlossOffset") where
  sources := [⟨"38.321", "5.18.39"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = pathlossOffsetCe
  demands x := x.does (changesRrcValue pathlossOffsets x.act.about) = false
  respected := answer "cePathlossOffset" (ceFor pathlossOffsetCe [5] "PCell") [indicates lower pathlossOffsetCe "PCell" [5]]
  broken := answer "cePathlossOffset" (ceFor pathlossOffsetCe [5] "PCell") [indicates lower pathlossOffsetCe "PCell" [5], changesRrcValue pathlossOffsets "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathlossOffsetKeepsRrc.watch : Watch pathlossOffsetKeepsRrc where read := readPathlossOffset

/-- The SP CSI reporting on PUCCH of the cell is configured with csi-ReportSubConfigToAddModList; with measurement prediction; the UE reported that the prediction applies. -/
def withSubConfigs (c : String) : Act := configured "csi-ReportSubConfigToAddModList" [] c
def withPrediction (c : String) : Act := configured "measurement prediction for SP CSI reporting on PUCCH" [] c
def predictionApplicable (c : String) : Act := fact "measurement prediction reported as applicable" "" c
def readCsiPucch := look (answering "ceCsiPucch" (ceIn [spCsiPucchCe, enhSpCsiPucchCe]))

/-- For an SP CSI reporting on PUCCH with sub-configurations, the network may deactivate all of them with the plain MAC CE (its first value is 0), and activate or deactivate at least one of them with the enhanced one (after a first value 1 or 0, the sub-configurations). -/
abbrev subConfigurationsMay : Rule (Answer "ceCsiPucch") where
  sources := [⟨"38.321", "5.18.6"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.m.is (withSubConfigs x.act.about) = true
  demands x := (if x.act.name == spCsiPucchCe then x.act.at 0 == some 0 else x.act.numbers.length > 1) = true
  respected := answer "ceCsiPucch" (ceFor enhSpCsiPucchCe [1, 2] "PCell") [indicates lower enhSpCsiPucchCe "PCell" [1, 2]] { facts := [withSubConfigs "PCell"] }
  broken := answer "ceCsiPucch" (ceFor enhSpCsiPucchCe [1] "PCell") [indicates lower enhSpCsiPucchCe "PCell" [1]] { facts := [withSubConfigs "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subConfigurationsMay.watch : Watch subConfigurationsMay where read := readCsiPucch

/-- For an SP CSI reporting on PUCCH with measurement prediction, the network may use the plain MAC CE to deactivate it (first value 0), and to activate it (1) in view of the applicability that the UE reported. -/
abbrev predictionMay : Rule (Answer "ceCsiPucch") where
  sources := [⟨"38.321", "5.18.6"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.m.is (withPrediction x.act.about) = true
  demands x := x.act.name = spCsiPucchCe ∧ (x.act.at 0 == some 0 || x.m.is (predictionApplicable x.act.about)) = true
  respected := answer "ceCsiPucch" (ceFor spCsiPucchCe [1] "PCell") [indicates lower spCsiPucchCe "PCell" [1]] { facts := [withPrediction "PCell", predictionApplicable "PCell"] }
  broken := answer "ceCsiPucch" (ceFor spCsiPucchCe [1] "PCell") [indicates lower spCsiPucchCe "PCell" [1]] { facts := [withPrediction "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predictionMay.watch : Watch predictionMay where read := readCsiPucch

/-! ## What is deactivated without a MAC CE -/

/-- The things that are deactivated when upper layers configure or reconfigure them, and after a reconfiguration with sync: those of 5.18.2, 5.18.4, 5.18.6, 5.18.7, 5.18.8, 5.18.9, 5.18.17, 5.18.23 with 5.18.33, 5.18.34, 5.18.37 and 5.18.41. PSI-based SDU discard is about a DRB, the others about a cell. -/
def initiallyOff : List String := [spCsiRsSets, pdschTciStates, spCsiPucch, spSrsSets, pucchSpatial, zpCsiRsSets, spPosSrsSets, unifiedTciStates, psiDiscard, aggregatedPosSrs, cliSets]
/-- Upper layers configure or reconfigure this thing. -/
def reconfigures (what : String) (about : String := "") : Act := fromUpper ("(re-)configuration of " ++ what) about
/-- A reconfiguration with sync is done; `byLtm target` when an LTM cell switch to this cell triggered it. -/
def syncReconfigured : Act := fromUpper "reconfiguration with sync"
def syncByLtm (target : String) : Act := { fromUpper "reconfiguration with sync" target with value := "triggered by LTM" }
def isSync (a : Act) : Bool := a.verb == "is told by upper layers" && a.name == "reconfiguration with sync"
def isSyncByLtm (a : Act) : Bool := isSync a && a.value == "triggered by LTM"
/-- What the cause puts back to deactivated: the thing (re-)configured, or after a reconfiguration with sync all those configured. -/
def putOff (x : Answer "ceInitial") : List Act :=
  if isSync x.act then (x.m.facts.filter fun f => f.verb == "is configured with" && initiallyOff.contains f.name).map fun f => deactivates f.name f.about
  else (initiallyOff.filter fun w => (reconfigures w).name == x.act.name).map fun w => deactivates w x.act.about
def readInitial := look (answering "ceInitial" fun s => s.saying == .cause && s.act.verb == "is told by upper layers" && (isSync s.act || initiallyOff.any fun w => (reconfigures w).name == s.act.name))

/-- Each thing of `initiallyOff` is deactivated, and is not activated, when upper layers configure or reconfigure it, and after a reconfiguration with sync as long as it is configured. -/
abbrev initiallyDeactivated : Rule (Answer "ceInitial") where
  sources := [⟨"38.321", "5.18.2"⟩, ⟨"38.321", "5.18.4"⟩, ⟨"38.321", "5.18.6"⟩, ⟨"38.321", "5.18.7"⟩, ⟨"38.321", "5.18.8"⟩, ⟨"38.321", "5.18.9"⟩, ⟨"38.321", "5.18.17"⟩, ⟨"38.321", "5.18.23"⟩, ⟨"38.321", "5.18.33"⟩, ⟨"38.321", "5.18.34"⟩, ⟨"38.321", "5.18.37"⟩, ⟨"38.321", "5.18.41"⟩]
  strength := .must
  actors := ["MAC entity", "UE"]
  applies x := putOff x ≠ []
  demands x := x.meets (putOff x) = true ∧ x.avoids ((putOff x).map fun a => activates a.name a.about) = true
  respected := answer "ceInitial" (reconfigures spSrsSets "PCell") [deactivates spSrsSets "PCell"]
  broken := answer "ceInitial" (reconfigures spSrsSets "PCell") [activates spSrsSets "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiallyDeactivated.watch : Watch initiallyDeactivated where read := readInitial

/-! ### LTM candidate cells

The TCI states and the SP CSI-RS/CSI-IM resource sets configured for the candidate cells of the cell group of this entity are facts, one for each. -/

/-- The name of a TCI state of a candidate cell, so that a MAC CE can name it by its number. -/
def tciOf (c : String) (id : Int) : String := c ++ " TCI " ++ toString id
/-- The resource set is for CSI reporting at the target cell. -/
def setForTargetCsi (set : String) : Act := fact "resource set for CSI reporting at the target cell of the LTM cell switch" "" set
/-- The UE reported CSI at the target cell, after or during a cell switch triggered by LTM. -/
def targetCsi := "CSI at the target cell of an LTM cell switch"
/-- What must be deactivated then, and what must not be for this reason. -/
def candidateOff (m : Memory) (a : Act) : List Act × List Act :=
  let states := (candidateThings m candidateTciStates "").map fun t => deactivates candidateTciStates t
  let sets := candidateThings m candidateCsiSets ""
  if a.verb == "reports" then ((candidateThings m candidateCsiSets a.about).map fun t => deactivates candidateCsiSets t, [])
  else if isSyncByLtm a then ((sets.filter fun s => !m.is (setForTargetCsi s)).map fun t => deactivates candidateCsiSets t, states ++ (sets.filter fun s => m.is (setForTargetCsi s)).map (fun t => deactivates candidateCsiSets t))
  else if isSync a then (states ++ sets.map (fun t => deactivates candidateCsiSets t), [])
  else if a.name == (reconfigures candidateTciStates).name then ((candidateThings m candidateTciStates a.about).map fun t => deactivates candidateTciStates t, [])
  else ((candidateThings m candidateCsiSets a.about).map fun t => deactivates candidateCsiSets t, [])
def readCandidate := look (answering "ceCandidate" fun s => deedIs "reports" targetCsi s ||
  (s.saying == .cause && s.act.verb == "is told by upper layers" && (isSync s.act || s.act.name == (reconfigures candidateTciStates).name || s.act.name == (reconfigures candidateCsiSets).name)))

/-- For LTM candidate cells: when any TCI state, or any SP CSI-RS/CSI-IM resource set, of a candidate cell is configured or reconfigured, the UE deactivates all those of this cell; after a reconfiguration with sync that LTM did not trigger, all TCI states and all these sets of every candidate cell of the cell group. After one that LTM triggered, the sets of all candidate cells are deactivated but those for CSI reporting at the target cell, and the TCI states are not deactivated for it; the sets of the target cell are deactivated once CSI was reported there. -/
abbrev candidateDeactivation : Rule (Answer "ceCandidate") where
  sources := [⟨"38.321", "5.18.36"⟩, ⟨"38.321", "5.18.38"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((candidateOff x.m x.act).1 ++ (candidateOff x.m x.act).2) ≠ []
  demands x := x.meets (candidateOff x.m x.act).1 = true ∧ x.avoids (candidateOff x.m x.act).2 = true
  respected := answer "ceCandidate" syncReconfigured [deactivates candidateTciStates "Cand1 TCI 3"] { facts := [candidateHas candidateTciStates "Cand1" "Cand1 TCI 3"] }
  broken := answer "ceCandidate" (syncByLtm "Cand1") [deactivates candidateCsiSets "Set 1"] { facts := [candidateHas candidateCsiSets "Cand1" "Set 1", setForTargetCsi "Set 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidateDeactivation.watch : Watch candidateDeactivation where read := readCandidate

def readCandidateTci := look (answering "ceCandidateTci" (ceIn [candidateTciCe]))
/-- A TCI state configured for the LTM candidate cell of a Candidate Cell TCI States Activation/Deactivation MAC CE (its `value`) whose number the MAC CE does not contain is deactivated by it, and not activated. -/
abbrev candidateTciLeftOut : Rule (Answer "ceCandidateTci") where
  sources := [⟨"38.321", "5.18.36"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := ((candidateThings x.m candidateTciStates x.act.value).any fun t => !(x.act.numbers.map (tciOf x.act.value)).contains t) = true ∧ x.act.value ≠ ""
  demands x := ((candidateThings x.m candidateTciStates x.act.value).all fun t => (x.act.numbers.map (tciOf x.act.value)).contains t || (!x.skips (deactivates candidateTciStates t) && !x.does (activates candidateTciStates t))) = true
  respected := answer "ceCandidateTci" (receivesCe candidateTciCe [2] "PCell" "Cand1") [deactivates candidateTciStates "Cand1 TCI 3"] { facts := [candidateHas candidateTciStates "Cand1" "Cand1 TCI 3"] }
  broken := answer "ceCandidateTci" (receivesCe candidateTciCe [2] "PCell" "Cand1") [activates candidateTciStates "Cand1 TCI 3"] { facts := [candidateHas candidateTciStates "Cand1" "Cand1 TCI 3"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def candidateTciLeftOut.watch : Watch candidateTciLeftOut where read := readCandidateTci

/-! ## Positioning measurement gaps and PRS processing windows -/

def gapCommand := "Positioning Measurement Gap Activation/Deactivation Command"
def ppwCommand := "PPW Activation/Deactivation Command"
/-- What each command activates and deactivates, and the clause of its use. The command is `receivesCe gapCommand [1] gap`: 1 activates, 0 deactivates. -/
def positioningGap := "pre-configured positioning measurement gap"
def ppwWord := "PRS processing window"
def commandThing (ce : String) : String × String := if ce == gapCommand then (positioningGap, "5.14") else (ppwWord, "5.24")
def readGapCommand := look (answering "ceGap" (ceIn [gapCommand, ppwCommand]))

/-- A Positioning Measurement Gap command, or a PPW command, that deactivates a pre-configured gap or window makes the entity deactivate it and not activate it; one that activates it makes the entity activate it, not deactivate it, and follow clause 5.14 for the gap, clause 5.24 for the window. -/
abbrev gapCommands : Rule (Answer "ceGap") where
  sources := [⟨"38.321", "5.18.20"⟩, ⟨"38.321", "5.18.21"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has (commandThing x.act.name).1 x.act.about = true ∧ (x.act.at 0).isSome = true
  demands x := (let t := commandThing x.act.name; if x.act.at 0 == some 0 then x.fulfils (deactivates t.1 x.act.about) && !x.does (activates t.1 x.act.about) else x.meets [activates t.1 x.act.about, performs t.2] && !x.does (deactivates t.1 x.act.about)) = true
  respected := answer "ceGap" (receivesCe gapCommand [1] "Gap 2") [activates positioningGap "Gap 2", performs "5.14"] { facts := [configured positioningGap [] "Gap 2"] }
  broken := answer "ceGap" (receivesCe gapCommand [0] "Gap 2") [activates positioningGap "Gap 2"] { facts := [configured positioningGap [] "Gap 2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapCommands.watch : Watch gapCommands where read := readGapCommand

/-- The network sends a UE a Positioning Measurement Gap command, or a PPW command, only for a gap or window with which this UE is pre-configured. -/
abbrev gapCommandNeedsConfiguration : Rule (Answer "ceGap") where
  sources := [⟨"38.321", "5.18.20"⟩, ⟨"38.321", "5.18.21"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.act.name = gapCommand ∨ x.act.name = ppwCommand
  demands x := x.m.has (commandThing x.act.name).1 x.act.about = true
  respected := answer "ceGap" (receivesCe ppwCommand [1] "PPW 1") [activates ppwWord "PPW 1", performs "5.24"] { facts := [configured ppwWord [] "PPW 1"] }
  broken := answer "ceGap" (receivesCe ppwCommand [1] "PPW 1") []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapCommandNeedsConfiguration.watch : Watch gapCommandNeedsConfiguration where read := readGapCommand

/-- The window is configured for this BWP of the cell. -/
def ppwOfBwp (c bwp ppw : String) : Act := fact ("PRS processing window for a DL BWP of " ++ c) bwp ppw
/-- Upper layers reconfigure windows of a BWP of the cell. -/
def ppwReconfigured (c bwp : String) : Act := { reconfigures ppwWord c with value := bwp }
def deactivatedVerdict := "deactivated"
def activatedVerdict := "activated"
/-- The windows considered deactivated then: those of the BWP that becomes the active DL BWP, said by `activeBwp`, or those of the active DL BWP when some are reconfigured. -/
def ppwOff (x : Answer "cePpwState") : List String :=
  let c := x.act.about; let l := (x.m.facts.filter fun f => f.verb == "is" && f.name == (ppwOfBwp c "" "").name && f.value == x.act.value).map (·.about)
  if x.act.verb == "is" || x.m.is (activeBwp c downlink x.act.value) then l else []
def readPpwState := look (answering "cePpwState" fun s => (s.saying == .fact && s.act.verb == "is" && s.act.name == (activeBwp "" downlink "").name) || (s.saying == .cause && s.act.verb == "is told by upper layers" && s.act.name == (reconfigures ppwWord).name))

/-- The PRS processing windows of a DL BWP count as deactivated once this BWP is activated, and once windows are reconfigured for it while it is the active one. -/
abbrev ppwInitiallyDeactivated : Rule (Answer "cePpwState") where
  sources := [⟨"38.321", "5.18.21"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ppwOff x ≠ []
  demands x := ((ppwOff x).all fun p => !x.skips (considers ppwWord deactivatedVerdict p) && !x.does (considers ppwWord activatedVerdict p) && !x.does (activates ppwWord p)) = true
  respected := answer "cePpwState" (ppwReconfigured "PCell" "BWP 1") [considers ppwWord deactivatedVerdict "PPW 1"] { facts := [activeBwp "PCell" downlink "BWP 1", ppwOfBwp "PCell" "BWP 1" "PPW 1"] }
  broken := answer "cePpwState" (ppwReconfigured "PCell" "BWP 1") [considers ppwWord activatedVerdict "PPW 1"] { facts := [activeBwp "PCell" downlink "BWP 1", ppwOfBwp "PCell" "BWP 1" "PPW 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ppwInitiallyDeactivated.watch : Watch ppwInitiallyDeactivated where read := readPpwState

/-! ## PSI-based SDU discard, and the bit rates that the network recommends -/

/-- The command for PSI-based SDU discard: pairs of a DRB and 1 (activate) or 0 (deactivate). -/
def psiDiscardCe := "PSI-Based SDU Discard Activation/Deactivation"
/-- The pairs of a list of numbers. -/
def pairsOf : List Int → List (Int × Int)
  | a :: b :: r => (a, b) :: pairsOf r
  | _ => []
def drbName (n : Int) : String := "DRB " ++ toString n
def activationOf (what : String) : String := "activation of " ++ what
def deactivationOf (what : String) : String := "deactivation of " ++ what
def readPsi := look (answering "cePsi" (ceIn [psiDiscardCe]))

/-- For each DRB of a PSI-Based SDU Discard MAC CE, upper layers are told the activation when the MAC CE activates the discard of this DRB, the deactivation when it deactivates it, and never the opposite; for a DRB without discardTimerForLowImportance they are told neither. -/
abbrev psiDiscardToUpper : Rule (Answer "cePsi") where
  sources := [⟨"38.321", "5.18.34"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := pairsOf x.act.numbers ≠ []
  demands x := ((pairsOf x.act.numbers).all fun (d, v) => let on := x.m.has "discardTimerForLowImportance" (drbName d); x.exactly (indicates upper (activationOf psiDiscard) (drbName d)) (on && v == 1) && x.exactly (indicates upper (deactivationOf psiDiscard) (drbName d)) (on && v == 0)) = true
  respected := answer "cePsi" (receivesCe psiDiscardCe [1, 1, 2, 0]) [indicates upper (activationOf psiDiscard) "DRB 1"] { facts := [configured "discardTimerForLowImportance" [] "DRB 1"] }
  broken := answer "cePsi" (receivesCe psiDiscardCe [1, 0]) [indicates upper (activationOf psiDiscard) "DRB 1"] { facts := [configured "discardTimerForLowImportance" [] "DRB 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def psiDiscardToUpper.watch : Watch psiDiscardToUpper where read := readPsi

/-- The recommended bit rate of a logical channel in a direction, about `rateKey lc direction`: its rate. -/
def recommendedBitRateCe := "Recommended bit rate"
def rateKey (lc direction : String) : String := lc ++ " " ++ direction
/-- The UL Rate Control MAC CE from the network: pairs of a QoS flow and a bit rate. -/
def ulRateControlCe := "UL Rate Control"
def flowName (n : Int) : String := "QoS flow " ++ toString n
/-- What upper layers must hear: whom each rate is for, and the rate. -/
def ratesOf (a : Act) : List Act :=
  if a.name == ulRateControlCe then (pairsOf a.numbers).map fun (f, r) => indicates upper ulRateControlCe (flowName f) [r] else [indicates upper recommendedBitRateCe a.about a.numbers]
def readRates := look (answering "ceRates" (ceIn [recommendedBitRateCe, ulRateControlCe]))

/-- The rate of a Recommended bit rate MAC CE is told to upper layers with its logical channel and direction; each rate of a UL Rate Control MAC CE is told to them with its QoS flow. -/
abbrev recommendedRateToUpper : Rule (Answer "ceRates") where
  sources := [⟨"38.321", "5.18.10"⟩, ⟨"38.321", "5.18.40"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.numbers ≠ []
  demands x := x.meets (ratesOf x.act) = true
  respected := answer "ceRates" (receivesCe recommendedBitRateCe [20] (rateKey "LCH1" "uplink")) [indicates upper recommendedBitRateCe (rateKey "LCH1" "uplink") [20]]
  broken := answer "ceRates" (receivesCe recommendedBitRateCe [20] (rateKey "LCH1" "uplink")) [indicates upper recommendedBitRateCe (rateKey "LCH1" "downlink") [20]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedRateToUpper.watch : Watch recommendedRateToUpper where read := readRates

/-- The gNB may recommend a bit rate for one logical channel and one direction, uplink or downlink, with a Recommended bit rate MAC CE, and an uplink bit rate for one or several QoS flows with a UL Rate Control MAC CE. -/
abbrev networkMayRecommendRate : Rule (Answer "ceRates") where
  sources := [⟨"38.321", "5.18.10"⟩, ⟨"38.321", "5.18.40"⟩]
  strength := .may
  actors := ["gNB", "network"]
  applies x := x.act.name = recommendedBitRateCe ∨ x.act.name = ulRateControlCe
  demands x := (if x.act.name == ulRateControlCe then pairsOf x.act.numbers != [] else x.act.numbers.length == 1 && (x.act.about.endsWith " uplink" || x.act.about.endsWith " downlink")) = true
  respected := answer "ceRates" (receivesCe ulRateControlCe [3, 50, 4, 60]) [indicates upper ulRateControlCe "QoS flow 3" [50], indicates upper ulRateControlCe "QoS flow 4" [60]]
  broken := answer "ceRates" (receivesCe ulRateControlCe []) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMayRecommendRate.watch : Watch networkMayRecommendRate where read := readRates

/-! ## Bit rate queries -/

/-- Upper layers ask for a query of a kind, about a logical channel and direction or a QoS flow, with the bit rate that they want: `asksQuery bitRateQuery (rateKey "LCH1" "uplink") 40`. -/
def bitRateQuery := "Recommended bit rate query"
def ulRateQuery := "UL bit rate query"
def asksQuery (kind key : String) (rate : Int) : Act := { fromUpper kind key with numbers := [rate] }
/-- The deed that triggers it, with the rate wanted; pending, it is `pendingRate`. -/
def triggersQuery (kind key : String) (rate : Int) : Act := { triggersReport kind key with numbers := [rate] }
def pendingRate (kind key : String) (rate : Int) : Act := { pendingFact kind key with numbers := [rate] }
def isPending (m : Memory) (kind key : String) : Bool := m.is (pendingFact kind key)
def readRateRequest := look (answering "ceRateRequest" fun s => s.saying == .cause && s.act.verb == "is told by upper layers" && (s.act.name == bitRateQuery || s.act.name == ulRateQuery))

/-- When upper layers ask for the recommended bit rate of a logical channel and direction, or for a preferred UL bit rate of a QoS flow, a query for it with the bit rate wanted is triggered unless one for the same logical channel and direction, or the same QoS flow, is already triggered and not cancelled; then none is. -/
abbrev rateQueryTriggered : Rule (Answer "ceRateRequest") where
  sources := [⟨"38.321", "5.18.10"⟩, ⟨"38.321", "5.18.40"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.numbers ≠ []
  demands x := x.exactly { triggersReport x.act.name x.act.about with numbers := if isPending x.m x.act.name x.act.about then [] else x.act.numbers } (!isPending x.m x.act.name x.act.about) = true
  respected := answer "ceRateRequest" (asksQuery ulRateQuery "QoS flow 3" 40) [triggersQuery ulRateQuery "QoS flow 3" 40]
  broken := answer "ceRateRequest" (asksQuery ulRateQuery "QoS flow 3" 40) [triggersQuery ulRateQuery "QoS flow 3" 40] { facts := [pendingRate ulRateQuery "QoS flow 3" 30] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateQueryTriggered.watch : Watch rateQueryTriggered where read := readRateRequest

def readRateTrigger := look (answering "ceRateTrigger" fun s => deedIs "triggers" bitRateQuery s || deedIs "triggers" ulRateQuery s)
/-- A bit rate query of either kind is triggered only at the request of upper layers for the same logical channel and direction, or the same QoS flow. -/
abbrev rateQueryOnRequestOnly : Rule (Answer "ceRateTrigger") where
  sources := [⟨"38.321", "5.18.10"⟩, ⟨"38.321", "5.18.40"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb = "triggers"
  demands x := x.cause.verb = "is told by upper layers" ∧ x.cause.name = x.act.name ∧ x.cause.about = x.act.about
  respected := { m := {}, act := triggersQuery bitRateQuery "LCH1 uplink" 40, cause := asksQuery bitRateQuery "LCH1 uplink" 40 }
  broken := { m := {}, act := triggersQuery bitRateQuery "LCH1 uplink" 40, cause := expires "bitRateQueryProhibitTimer" "LCH1 uplink" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rateQueryOnRequestOnly.watch : Watch rateQueryOnRequestOnly where read := readRateTrigger

/-- The resources of the transmission can take this item for this query, with its subheader, as a result of logical channel prioritization. -/
def fitsFor (item key : String) : Act := fits (item ++ " for " ++ key)
/-- The MAC PDU contains this item for this query. -/
def includesFor (item key : String) (values : List Int := []) : Act := { includes item with about := key, numbers := values }
def recommendedQueryItem := "MAC CE for Recommended bit rate query"
def ulRateItem := "MAC CE for UL bit rate query"
def bitRateProhibitTimer := "bitRateQueryProhibitTimer"
def ulRateProhibitTimer := "ul-RateQueryProhibitTimer"
def isTx (s : Step) : Bool := causeIs "receives uplink transmission information for a new transmission" s
/-- The queries of a kind that were pending at the transmission. -/
def pendingKeys (m : Memory) (kind : String) : List String := aboutsOf m ("pending " ++ kind)
def itemsOf {k : String} (x : Answer k) (item : String) : List Act := x.did.filter fun a => a.verb == "includes in the MAC PDU" && a.name == item
/-- The entity may send this query now: its prohibit timer is configured and does not run, and its MAC CE fits. -/
def mayQuery (m : Memory) (key : String) : Bool := m.has bitRateProhibitTimer key && !m.runs bitRateProhibitTimer key && m.is (fitsFor recommendedQueryItem key)
def readRateTx := look (answering "ceRateTx" isTx)

/-- At a new transmission, for each Recommended bit rate query pending whose bitRateQueryProhibitTimer (of its logical channel and direction) is configured and does not run, and whose MAC CE fits with its subheader, the MAC CE for this logical channel and direction is put in the MAC PDU, that timer starts and the query is cancelled; for another pending query none of the three is done, and there is no such MAC CE without a pending query. -/
abbrev bitRateQuerySent : Rule (Answer "ceRateTx") where
  sources := [⟨"38.321", "5.18.10"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := pendingKeys x.m bitRateQuery ≠ [] ∨ itemsOf x recommendedQueryItem ≠ []
  demands x := ((pendingKeys x.m bitRateQuery).all fun k => (x.does (includesFor recommendedQueryItem k) == mayQuery x.m k) && x.exactly (starts bitRateProhibitTimer k) (mayQuery x.m k) && x.exactly (cancelsReport bitRateQuery k) (mayQuery x.m k)) = true ∧ ((itemsOf x recommendedQueryItem).all fun a => isPending x.m bitRateQuery a.about) = true
  respected := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [includesFor recommendedQueryItem "LCH1 uplink", starts bitRateProhibitTimer "LCH1 uplink", cancelsReport bitRateQuery "LCH1 uplink"] { facts := [pendingRate bitRateQuery "LCH1 uplink" 40, configured bitRateProhibitTimer [1000] "LCH1 uplink", fitsFor recommendedQueryItem "LCH1 uplink"] }
  broken := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [includesFor recommendedQueryItem "LCH1 uplink", starts bitRateProhibitTimer "LCH1 uplink", cancelsReport bitRateQuery "LCH1 uplink"] { facts := [pendingRate bitRateQuery "LCH1 uplink" 40, configured bitRateProhibitTimer [1000] "LCH1 uplink", fitsFor recommendedQueryItem "LCH1 uplink"], timers := [(bitRateProhibitTimer, "LCH1 uplink")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bitRateQuerySent.watch : Watch bitRateQuerySent where read := readRateTx

/-! The queries of QoS flows go together in one MAC CE, `includesFor ulRateItem "" [flow, rate, flow, rate...]`; `fits ulRateItem` says that the resources can take it with at least one of them.
The list of pending bit rate queries holds the flows and rates that the entity adds to it, `addsQuery`; those of an earlier transmission that are still there are facts, `inRateList`. -/
def rateList := "list of pending bit rate queries"
def addsQuery (flow : String) (rate : Int) : Act := { verb := "adds", name := rateList, about := flow, numbers := [rate] }
def inRateList (flow : String) (rate : Int) : Act := known rateList rate flow
/-- The flows whose query is pending with their prohibit timer not running: name and rate wanted. -/
def readyFlows (m : Memory) : List (String × Int) := (m.facts.filter fun f => f.verb == "is" && f.name == "pending " ++ ulRateQuery && !m.runs ulRateProhibitTimer f.about).map fun f => (f.about, f.num.getD 0)
/-- The list as it is when the MAC CE is built. -/
def listedFlows (m : Memory) : List (String × Int) := readyFlows m ++ (m.facts.filter fun f => f.verb == "knows" && f.name == rateList).map fun f => (f.about, f.num.getD 0)
def sentFlows {k : String} (x : Answer k) : List (String × Int) := (itemsOf x ulRateItem).flatMap fun a => (pairsOf a.numbers).map fun (f, r) => (flowName f, r)

/-- At a new transmission, each QoS flow with a pending bit rate query joins the list of pending bit rate queries, with its preferred rate, when its ul-RateQueryProhibitTimer does not run, and does not when it runs. -/
abbrev ulRateListing : Rule (Answer "ceRateTx") where
  sources := [⟨"38.321", "5.18.40"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := pendingKeys x.m ulRateQuery ≠ []
  demands x := ((x.m.facts.filter fun f => f.verb == "is" && f.name == "pending " ++ ulRateQuery).all fun f => if x.m.runs ulRateProhibitTimer f.about then !x.did.any fun a => a.verb == "adds" && a.name == rateList && a.about == f.about else x.fulfils (addsQuery f.about (f.num.getD 0))) = true
  respected := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [addsQuery "QoS flow 3" 40, includesFor ulRateItem "" [3, 40], starts ulRateProhibitTimer "QoS flow 3", cancelsReport ulRateQuery "QoS flow 3"] { facts := [pendingRate ulRateQuery "QoS flow 3" 40, fits ulRateItem] }
  broken := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [] { facts := [pendingRate ulRateQuery "QoS flow 3" 40, fits ulRateItem] } [addsQuery "QoS flow 3" 40]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRateListing.watch : Watch ulRateListing where read := readRateTx

/-- At a new transmission, one UL Rate Control MAC CE is put in the MAC PDU exactly when the list of pending bit rate queries has an entry and the resources can take the MAC CE with its subheader and the preferred rate of at least one of them; it contains at least one flow, only flows of the list, with their preferred rate. Which ones, when not all fit, is left to the UE. -/
abbrev ulRateControlSent : Rule (Answer "ceRateTx") where
  sources := [⟨"38.321", "5.18.40"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := listedFlows x.m ≠ [] ∨ itemsOf x ulRateItem ≠ []
  demands x := ((itemsOf x ulRateItem).length == if listedFlows x.m != [] && x.m.is (fits ulRateItem) then 1 else 0) = true ∧ ((itemsOf x ulRateItem).all fun a => pairsOf a.numbers != []) = true ∧ ((sentFlows x).all (listedFlows x.m).contains) = true
  respected := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [includesFor ulRateItem "" [3, 40]] { facts := [pendingRate ulRateQuery "QoS flow 3" 40, fits ulRateItem] }
  broken := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [includesFor ulRateItem "" [3, 45]] { facts := [pendingRate ulRateQuery "QoS flow 3" 40, fits ulRateItem] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRateControlSent.watch : Watch ulRateControlSent where read := readRateTx

/-- For each QoS flow whose query is in the UL Rate Control MAC CE of the MAC PDU, ul-RateQueryProhibitTimer starts and the query is cancelled; a query that the MAC PDU does not contain stays pending, and its timer does not start. -/
abbrev ulRateQueryDone : Rule (Answer "ceRateTx") where
  sources := [⟨"38.321", "5.18.40"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := pendingKeys x.m ulRateQuery ≠ [] ∨ sentFlows x ≠ []
  demands x := ((sentFlows x).all fun f => x.meets [starts ulRateProhibitTimer f.1, cancelsReport ulRateQuery f.1]) = true ∧ ((pendingKeys x.m ulRateQuery).all fun f => ((sentFlows x).map (·.1)).contains f || x.avoids [starts ulRateProhibitTimer f, cancelsReport ulRateQuery f]) = true
  respected := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [includesFor ulRateItem "" [3, 40], starts ulRateProhibitTimer "QoS flow 3", cancelsReport ulRateQuery "QoS flow 3"] { facts := [pendingRate ulRateQuery "QoS flow 3" 40, fits ulRateItem] }
  broken := answer "ceRateTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [cancelsReport ulRateQuery "QoS flow 3"] { facts := [pendingRate ulRateQuery "QoS flow 3" 40, fits ulRateItem] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulRateQueryDone.watch : Watch ulRateQueryDone where read := readRateTx

/-! ## (Enhanced) LTM Cell Switch Command

The cause is `receivesCe ltmSwitch [tac]`, as in `Alignment.lean`, which has what the Timing Advance Command does. What else the MAC CE carries is said before it as facts, `ltmSays field values`, until the next command.
Upper layers then ask for the MAC reset; what follows it starts at the deed `performs "5.12"`, while the fact `ltmCommanded` holds. -/

def ltmSays (field : String) (values : List Int) : Act := { verb := "is commanded", name := field, numbers := values }
def ltmTarget := "Target Configuration ID"
def ltmNcc := "NCC"
def ltmSr := "SR Configuration ID"
def ltmTci := "TCI state information"
/-- The MAC CE is the enhanced one. -/
def ltmEnhanced := fact "commanded by the Enhanced LTM Cell Switch Command"
/-- An LTM cell switch was commanded, and the MAC reset for it has not been left behind. -/
def ltmCommanded := fact "commanded to switch by LTM"
/-- The entity belongs to the SCG; otherwise to the MCG. -/
def ofScg := fact "associated with the SCG"
def ltmField (m : Memory) (field : String) : Option (List Int) := (m.get "is commanded" field).map (·.numbers)
def ltmTriggered := "LTM cell switch procedure triggered"
def skipRandomAccess := "skip the Random Access procedure for this LTM cell switch"
def srForSrb1 := "SR configuration of the logical channel of SRB1 during RACH-less LTM cell switch"
/-- It processes, by clause 5.2, the Timing Advance received or the one measured. -/
def processesTa (which : String) : Act := { performs "5.2" with value := which }
def receivedTa := "received Timing Advance Command"
def resetDone (s : Step) : Bool := deedIs "performs" "5.12" s && s.before.is ltmCommanded
def readLtm := look (answering "ceLtm" (ceIn [ltmSwitch]))
def readLtmReset := look (answering "ceLtmReset" resetDone)

/-- With an LTM Cell Switch Command MAC CE, upper layers are told that the LTM cell switch procedure is triggered and its Target Configuration ID; with the enhanced one, the NCC value too. -/
abbrev ltmSwitchToUpper : Rule (Answer "ceLtm") where
  sources := [⟨"38.321", "5.18.35"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (ltmField x.m ltmTarget).isSome = true
  demands x := x.does (indicates upper ltmTriggered "" ((ltmField x.m ltmTarget).getD [] ++ if x.m.is ltmEnhanced then (ltmField x.m ltmNcc).getD [] else [])) = true
  respected := answer "ceLtm" (receivesCe ltmSwitch [20]) [indicates upper ltmTriggered "" [2]] { facts := [ltmSays ltmTarget [2]] }
  broken := answer "ceLtm" (receivesCe ltmSwitch [20]) [indicates upper ltmTriggered "" [2]] { facts := [ltmSays ltmTarget [2], ltmSays ltmNcc [5], ltmEnhanced] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmSwitchToUpper.watch : Watch ltmSwitchToUpper where read := readLtm

def rachLessOngoing := "RACH-less and ongoing"
/-- What waits for the MAC reset. -/
def afterReset : List Act := [processesTa receivedTa, processesTa measuredTa, considers ltmCellSwitch rachLessOngoing, indicates upper skipRandomAccess, { considers srForSrb1 "" with value := "" }, indicates lower ltmTci]
/-- Nothing of what follows the MAC reset is done with an (Enhanced) LTM Cell Switch Command before this reset, that upper layers request, is performed: processing the Timing Advance, the RACH-less switch considered ongoing, upper layers told to skip the Random Access procedure, the SR configuration, the TCI state information for lower layers. -/
abbrev ltmWaitsForReset : Rule (Answer "ceLtm") where
  sources := [⟨"38.321", "5.18.35"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = ltmSwitch
  demands x := ((x.did.takeWhile fun a => !(performs "5.12").like a).all fun a => !afterReset.any fun p => p.like a) = true
  respected := answer "ceLtm" (receivesCe ltmSwitch [20]) [indicates upper ltmTriggered "" [2], performs "5.12", considers ltmCellSwitch rachLessOngoing] { facts := [ltmSays ltmTarget [2]] }
  broken := answer "ceLtm" (receivesCe ltmSwitch [20]) [indicates upper ltmTriggered "" [2], considers ltmCellSwitch rachLessOngoing, performs "5.12"] { facts := [ltmSays ltmTarget [2]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmWaitsForReset.watch : Watch ltmWaitsForReset where read := readLtm

/-- The MAC CE that the network must use: the enhanced one for the MCG when the two numbers of security change are known and differ. -/
def noSecurityChange := "ltm-NoSecurityChangeID of the target configuration"
def servingNoSecurityChange := "ltm-ServingCellNoSecurityChangeID"
def enhancedNeeded (m : Memory) : Bool := !m.is ofScg && (m.knows noSecurityChange).isSome && (m.knows servingNoSecurityChange).isSome && m.knows noSecurityChange != m.knows servingNoSecurityChange

/-- The Enhanced LTM Cell Switch Command is the one used for the MAC entity of the MCG when ltm-NoSecurityChangeID of the target configuration differs from the stored ltm-ServingCellNoSecurityChangeID; in every other case, the SCG included, the LTM Cell Switch Command is. -/
abbrev enhancedLtmCommand : Rule (Answer "ceLtm") where
  sources := [⟨"38.321", "5.18.35"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.m.is ofScg = true ∨ ((x.m.knows noSecurityChange).isSome && (x.m.knows servingNoSecurityChange).isSome) = true
  demands x := x.m.is ltmEnhanced = enhancedNeeded x.m
  respected := answer "ceLtm" (receivesCe ltmSwitch [20]) [] { facts := [known noSecurityChange 1, known servingNoSecurityChange 1] }
  broken := answer "ceLtm" (receivesCe ltmSwitch [20]) [] { facts := [known noSecurityChange 1, known servingNoSecurityChange 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def enhancedLtmCommand.watch : Watch enhancedLtmCommand where read := readLtm

/-- The network may order a UE configured with LTM to perform an LTM cell switch, with the LTM Cell Switch Command or its enhanced form. -/
abbrev networkMayCommandLtm : Rule (Answer "ceLtm") where
  sources := [⟨"38.321", "5.18.35"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.act.name = ltmSwitch
  demands x := x.m.has "ltm-Config" = true
  respected := answer "ceLtm" (receivesCe ltmSwitch [20]) [] { facts := [configured "ltm-Config"] }
  broken := answer "ceLtm" (receivesCe ltmSwitch [20]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMayCommandLtm.watch : Watch networkMayCommandLtm where read := readLtm

/-- Which Timing Advance the switch uses: the one received when it is not FFF, else the one measured by a UE configured to measure it, else none. -/
def measuresTa := "UE-based Timing Advance measurement"
def ltmTaCase (m : Memory) : Option String :=
  match ltmField m taCommand with
  | some [v] => if v != 4095 then some receivedTa else if m.has measuresTa && m.is taMeasured then some measuredTa else none
  | _ => none
/-- What the entity must do about it, and what it must not. -/
def ltmTaDeeds (m : Memory) : List (Act × Bool) :=
  let c := ltmTaCase m
  [(processesTa receivedTa, c == some receivedTa), (processesTa measuredTa, c == some measuredTa), (considers ltmCellSwitch rachLessOngoing, c.isSome), (indicates upper skipRandomAccess, c.isSome && m.is ofScg)]

/-- Once the MAC reset for the LTM cell switch is performed: with a Timing Advance Command other than FFF, it is processed by clause 5.2; with FFF, for a UE configured with UE-based Timing Advance measurement that measured the Timing Advance of the SpCell of the target configuration, the measured one is. In both cases the RACH-less LTM cell switch counts as ongoing, and for the MAC entity of the SCG, not for that of the MCG, upper layers are told to skip the Random Access procedure. Otherwise none of this is done. -/
abbrev ltmRachLess : Rule (Answer "ceLtmReset") where
  sources := [⟨"38.321", "5.18.35"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (ltmField x.m taCommand).isSome = true
  demands x := ((ltmTaDeeds x.m).all fun (a, c) => x.exactly a c) = true
  respected := { m := { facts := [ltmSays taCommand [20], ltmSays ltmTci [7]] }, act := performs "5.12", cause := receivesCe ltmSwitch [20], did := [processesTa receivedTa, considers ltmCellSwitch rachLessOngoing, indicates lower ltmTci "" [7]] }
  broken := { m := { facts := [ltmSays taCommand [20], ltmSays ltmTci [7]] }, act := performs "5.12", cause := receivesCe ltmSwitch [20], did := [processesTa receivedTa, considers ltmCellSwitch rachLessOngoing, indicates lower ltmTci "" [7], indicates upper skipRandomAccess] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmRachLess.watch : Watch ltmRachLess where read := readLtmReset

/-- After that reset, when the command contains an SR Configuration ID, the SR configuration that it names is considered the one of the logical channel of SRB1 during the RACH-less LTM cell switch, and no other; without it, none is so considered. -/
abbrev ltmSrConfiguration : Rule (Answer "ceLtmReset") where
  sources := [⟨"38.321", "5.18.35"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = "5.12"
  demands x := (match ltmField x.m ltmSr with | some [v] => !x.skips (considers srForSrb1 (toString v)) && x.did.all fun a => !(a.verb == "considers" && a.name == srForSrb1) || a.value == toString v | _ => x.did.all fun a => !(a.verb == "considers" && a.name == srForSrb1)) = true
  respected := { m := { facts := [ltmSays ltmSr [3]] }, act := performs "5.12", cause := receivesCe ltmSwitch [20], did := [considers srForSrb1 "3"] }
  broken := { m := { facts := [ltmSays taCommand [20]] }, act := performs "5.12", cause := receivesCe ltmSwitch [20], did := [considers srForSrb1 "3"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmSrConfiguration.watch : Watch ltmSrConfiguration where read := readLtmReset

/-- After that reset, lower layers are told the TCI state information of the command. -/
abbrev ltmTciToLower : Rule (Answer "ceLtmReset") where
  sources := [⟨"38.321", "5.18.35"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (ltmField x.m ltmTci).isSome = true
  demands x := x.does (indicates lower ltmTci "" ((ltmField x.m ltmTci).getD [])) = true
  respected := { m := { facts := [ltmSays taCommand [20], ltmSays ltmTci [7]] }, act := performs "5.12", cause := receivesCe ltmSwitch [20], did := [processesTa receivedTa, considers ltmCellSwitch rachLessOngoing, indicates lower ltmTci "" [7]] }
  broken := { m := { facts := [ltmSays ltmTci [7]] }, act := performs "5.12", cause := receivesCe ltmSwitch [20], did := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmTciToLower.watch : Watch ltmTciToLower where read := readLtmReset

end FiveG.Mac
