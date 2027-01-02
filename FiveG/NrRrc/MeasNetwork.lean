import FiveG.NrRrc.MeasReporting
import FiveG.NrRrc.MeasFiltering
import FiveG.NrRrc.ReconfNetwork

/-! What the network may and may not configure for the measurements (38.331 5.5.1, 5.5.2.1, 5.5.2.3, 5.5.3.1, 5.5.3.3, 5.5.3.4).

The deeds are the sending of an RRCReconfiguration or an RRCResume with `measConfig`. The facts before it describe what the UE would have once it has applied this message, in the words of `MeasWords.lean`; so a sentence on the whole configuration is judged on them. An object configured by E-UTRA, in 36.331, is a `measObject` whose identity starts with "LTE". -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)

def measSendings : List Act := [submission rrcReconfiguration, submission rrcResume]
/-- The network sends a measConfig. -/
def measSent {l : List Act} (x : RrcDeed l) : Bool := x.sent.has "measConfig" && (x.submits rrcReconfiguration || x.submits rrcResume)
/-- To write a situation shortly: the network has, or has not, sent a measConfig that has this result. -/
def measGives {l : List Act} (known : List Act) (done : Bool := true) (fields : List (String × String) := []) : RrcDeed l := reconfSent (("measConfig", present) :: fields) known done
/-- The node that configured an object: the MCG, the SCG, or E-UTRA. -/
def measNode (object : String) : String := if object.startsWith "LTE" then "LTE" else measGroup object

/-! ## The identities -/

/-- The kind of a report configuration: of the objects of NR, CLI and Rx-Tx time difference, of the sidelink, and, for reportConfigInterRAT, by its event or its quantity, of UTRA-FDD, of relay UEs or of E-UTRA. -/
def measRatOf (r : RrcMessage) : List String :=
  if r.says "reportConfig" "reportConfigNR" then if measSays r "reportType" ["cli-Periodical", "cli-EventTriggered"] then ["measObjectCLI"] else if r.says "reportType" "rxTxPeriodical" then ["measObjectRxTxDiff"] else ["measObjectNR"]
  else if r.says "reportConfig" "reportConfigNR-SL" then ["measObjectNR-SL"]
  else if r.has "reportQuantityUTRA-FDD" || measSays r "eventId" ["eventB1-UTRA-FDD", "eventB2-UTRA-FDD"] then ["measObjectUTRA-FDD"]
  else if r.has "reportQuantityRelay" || measSays r "eventId" ["eventY1-Relay", "eventY2-Relay", "eventZ1-Relay"] then ["measObjectRelay"] else ["measObjectEUTRA"]
/-- Fact: the quantityConfig of the VarMeasConfig of this cell group: the number of entries of quantityConfigNR-List, and the other configurations that are there. -/
def measQuantityConfig (group : String) (nr : Nat) (others : List String) : Act := measHolds measQuantityKind group (others.map (·, present)) [("quantityConfigNR-List", nr)]
/-- The quantity configuration that goes with an object is there. For the sidelink and the Rx-Tx time difference, quantityConfig has none, and nothing is asked. -/
def measQuantityThere (q o : RrcMessage) : Bool :=
  if o.says "measObject" "measObjectNR" then (o.number "quantityConfigIndex").any fun i => 1 ≤ i && i ≤ (q.number "quantityConfigNR-List").getD 0
  else [("measObjectEUTRA", "quantityConfigEUTRA"), ("measObjectUTRA-FDD", "quantityConfigUTRA-FDD"), ("measObjectCLI", "quantityConfigCLI")].all fun p => !o.says "measObject" p.1 || q.has p.2
/-- This measId has all that it needs: an object and a report configuration that exist, of the same kind, and their quantity configuration. -/
def measLinkOk {l : List Act} (x : RrcDeed l) (a : Act) : Bool :=
  let o := measHeld x measObjectKind (Nas.word a.about)
  measHas x measObjectKind (Nas.word a.about) && measHas x measReportKind a.value && (measRatOf (measHeld x measReportKind a.value)).any (o.says "measObject") && measQuantityThere (measHeld x measQuantityKind (measGroup a.name)) o
def measLinksWrong {l : List Act} (x : RrcDeed l) : Bool := (reconfMeasIds x).any fun a => !measLinkOk x a
/-- The network does not configure a measId unless the measurement object, the report configuration and the quantity configuration that go with it are configured; and it links an object only with a report configuration of the same type of RAT. -/
abbrev measNetworkLinks : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.2.3"⟩, ⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measLinksWrong x
  demands x := x.done = false
  respected := measGives [inConnected, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportConfig", "reportConfigNR")]] false
  broken := measGives [inConnected, reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("reportConfig", "reportConfigInterRAT"), ("eventId", "eventB1")], measObject "MCG 2" [("measObject", "measObjectNR")] [("quantityConfigIndex", 1)], measQuantityConfig "MCG" 1 []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkLinks.watch : Watch measNetworkLinks where read := rrcDeeds measSendings

/-- How many measIds, of all cell groups, use a report configuration with this property. -/
def measUsing {l : List Act} (x : RrcDeed l) (test : RrcMessage → Bool) : Nat := ((reconfMeasIds x).filter fun a => test (measHeld x measReportKind a.value)).length
/-- Two measIds use a report configuration with this field and the same node that hosts the PDCP entity, `node hosting PDCP`. -/
def measTwicePerNode {l : List Act} (x : RrcDeed l) (field : String) : Bool :=
  (reconfMeasIds x).any fun a => let r := measHeld x measReportKind a.value; r.has field && 1 < measUsing x fun s => s.has field && s.get "node hosting PDCP" == r.get "node hosting PDCP"
def measOnceWrong {l : List Act} (x : RrcDeed l) : Bool := decide (1 < measUsing x (·.says "reportType" "reportCGI")) || measTwicePerNode x "ul-DelayValueConfig" || measTwicePerNode x "ul-ExcessDelayConfig" || (x.isNot reconfSeesEnDc && decide (1 < measUsing x (·.says "reportType" "reportSFTD")))
/-- The network configures at most one measurement identity across all cell groups with the reportType reportCGI; at most one per node hosting the PDCP entity with ul-DelayValueConfig, and at most one with ul-ExcessDelayConfig; and, when the UE is in NE-DC, in NR-DC or in NR standalone, at most one across all cell groups with the reportType reportSFTD. -/
abbrev measNetworkOnce : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.2.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measOnceWrong x
  demands x := x.done = false
  respected := measGives [inConnected, reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "SCG 3" "SCG 1" "SCG 2", measReport "MCG 1" [("reportType", "reportCGI")], measReport "SCG 1" [("reportType", "reportCGI")]] false
  broken := measGives [inConnected, reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "MCG 4" "MCG 5" "MCG 2", measReport "MCG 1" [("ul-DelayValueConfig", setupValue), ("node hosting PDCP", "MN")], measReport "MCG 5" [("ul-DelayValueConfig", setupValue), ("node hosting PDCP", "MN")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkOnce.watch : Watch measNetworkOnce where read := rrcDeeds measSendings

/-- Fact: an execution condition of a conditional reconfiguration, with its measIds in the fields `measId`. -/
def measConditionKind := "execution condition"
def measCondition (id : String) (measIds : List String) : Act := measHolds measConditionKind id (measIds.map (("measId", ·))) []
def measConditionWrong {l : List Act} (x : RrcDeed l) (c : RrcMessage) : Bool :=
  let reports := (c.all "measId").map (measReportOf x)
  2 < (c.all "measId").length || 2 < (reports.flatMap (·.all "trigger quantity")).eraseDups.length || 1 < (reports.filterMap (·.get "rsType")).eraseDups.length || reports.any fun r => !r.says "reportType" "condTriggerConfig"
def measConditionsWrong {l : List Act} (x : RrcDeed l) : Bool := (measNamesOf x measConditionKind).any fun c => measConditionWrong x (measHeld x measConditionKind c)
/-- The network links at most two measurement identities to an execution condition of a conditional reconfiguration, each with a report configuration that is a trigger of conditional reconfiguration; it configures at most two quantities for it, all with the same RS type. -/
abbrev measNetworkConditions : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.1"⟩, ⟨"38.331", "5.5.3.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measConditionsWrong x
  demands x := x.done = false
  respected := measGives [inConnected, measCondition "1" ["MCG 3", "MCG 4", "MCG 5"]] false
  broken := measGives [inConnected, measCondition "1" ["MCG 3", "MCG 4"], reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "MCG 4" "MCG 5" "MCG 2", measReport "MCG 1" [("reportType", "condTriggerConfig"), ("rsType", "ssb")], measReport "MCG 5" [("reportType", "condTriggerConfig"), ("rsType", "csi-rs")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkConditions.watch : Watch measNetworkConditions where read := rrcDeeds measSendings

/-! ## The objects -/

/-- Fact: the UE has a measConfig associated with this cell group. -/
def measHasConfigOf (group : String) : Act := configuredWith "measConfig" group
/-- This serving cell, `measServingWith`, lacks its object: it is the SpCell of a cell group with a measConfig, or an SCell of it that is to be measured, by the fields `SpCell` and `to be measured`. -/
def measLacksObject {l : List Act} (x : RrcDeed l) (cell : String) : Bool :=
  let c := measHeld x measServingKind cell
  x.is (measHasConfigOf (measGroup cell)) && (c.has "SpCell" || c.has "to be measured") && !(["servingCellMO", "servingCellMO-OD"].flatMap c.all).any fun o => measGroup o == measGroup cell && measHas x measObjectKind o
def measServingWrong {l : List Act} (x : RrcDeed l) : Bool := (measNamesOf x measServingKind).any (measLacksObject x)
/-- Whenever the UE has a measConfig associated with a cell group, the network sees to it that this measConfig has a measurement object for the SpCell and for each NR SCell of this cell group that is to be measured; servingCellMO, in the configuration of the serving cell, tells which. -/
abbrev measNetworkServing : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.2.1"⟩, ⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measServingWrong x
  demands x := x.done = false
  respected := measGives [inConnected, measHasConfigOf "MCG", measServingWith "MCG 0" [("SpCell", present)] []] false
  broken := measGives [inConnected, measHasConfigOf "MCG", measServingWith "MCG 1" [("to be measured", present), ("servingCellMO", "MCG 2")] []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkServing.watch : Watch measNetworkServing where read := rrcDeeds measSendings

def measObjects {l : List Act} (x : RrcDeed l) : List RrcMessage := (measNamesOf x measObjectKind).map (measHeld x measObjectKind)
/-- Two different objects with the same ssbFrequency stand in this relation. -/
def measPair {l : List Act} (x : RrcDeed l) (test : RrcMessage → RrcMessage → Bool) : Bool :=
  let all := (measObjects x).filter (·.has "ssbFrequency")
  all.any fun a => all.any fun b => a.name != b.name && a.get "ssbFrequency" == b.get "ssbFrequency" && test a b
def measSameConfig (a b : RrcMessage) : Bool := measNode a.name == measNode b.name && measNode a.name != "LTE"
def measSmtcs : List String := ["smtc1", "smtc2", "smtc3list", "smtc4list", "smtc5list"]
def measFrequenciesWrong {l : List Act} (x : RrcDeed l) : Bool := measPair x (fun a b => (measSameConfig a b && ((a.has "ssb-ConfigMobility" && b.has "ssb-ConfigMobility") || measSmtcs.any fun f => a.has f && b.has f && a.get f != b.get f)) || a.get "ssbSubcarrierSpacing" != b.get "ssbSubcarrierSpacing")
/-- In the measConfig of a cell group, the network has at most one measurement object with the same ssbFrequency for all the measurements based on SSB, those with ssb-ConfigMobility; and the objects with the same ssbFrequency that have smtc1 have the same value of it, and so for smtc2, for smtc3list, for smtc4list and for smtc5list. All the objects with the same ssbFrequency, whether configured by 38.331 or by 36.331, have the same ssbSubcarrierSpacing. -/
abbrev measNetworkFrequencies : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.2.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measFrequenciesWrong x
  demands x := x.done = false
  respected := measGives [inConnected, measObject "MCG 2" [("ssbFrequency", "640000"), ("ssbSubcarrierSpacing", "kHz30"), ("ssb-ConfigMobility", present)], measObject "MCG 4" [("ssbFrequency", "640000"), ("ssbSubcarrierSpacing", "kHz30"), ("ssb-ConfigMobility", present)]] false
  broken := measGives [inConnected, measObject "MCG 2" [("ssbFrequency", "640000"), ("ssbSubcarrierSpacing", "kHz30")], measObject "LTE 4" [("ssbFrequency", "640000"), ("ssbSubcarrierSpacing", "kHz15")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkFrequencies.watch : Watch measNetworkFrequencies where read := rrcDeeds measSendings

/-- The subframes of 160 ms that the windows of an object take, by its numbers `smtc1 periodicity`, `smtc1 offset` and `smtc1 duration`, in subframes; for an object of 36.331 they are those of its smtc. None without these numbers. -/
def measSmtcWindow (o : RrcMessage) : Option (List Nat) := (o.number "smtc1 periodicity").bind fun p => (o.number "smtc1 offset").bind fun s => (o.number "smtc1 duration").map fun d => (List.range 160).filter fun t => (t + p - s % p) % p < d
def measNested (a b : RrcMessage) : Bool := ((measSmtcWindow a).bind fun u => (measSmtcWindow b).map fun v => u.all v.contains || v.all u.contains).getD true
/-- The values of the same slots, the i-th bit of each, are the same, and so is endSymbol. -/
def measSameSlots (a b : RrcMessage) : Bool := ((((a.get "measurementSlots").getD "").toList.zip ((b.get "measurementSlots").getD "").toList).all fun (u, v) => u == v) && a.get "endSymbol" == b.get "endSymbol"
def measWindowsWrong {l : List Act} (x : RrcDeed l) : Bool := measPair x (fun a b => measNode a.name != measNode b.name && (!measNested a b || (a.has "used for RSSI" && b.has "used for RSSI" && !measSameSlots a b)))
/-- When an object of the MCG has the same ssbFrequency as an object of the SCG, or an object of 38.331 the same as an object of 36.331, the window of smtc1 of the one includes the window of the other, which for 36.331 is that of its smtc; and, if both are used for RSSI measurements, the bits of measurementSlots for the same slot are the same in both, and so is endSymbol.
    The windows are compared in whole subframes of a timing common to both cell groups; the tolerance that the text gives, the maximum receive timing difference of 38.133, is below one subframe. The bits are compared one by one from the first. -/
abbrev measNetworkWindows : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.2.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measWindowsWrong x
  demands x := x.done = false
  respected := measGives [inConnected, measObject "MCG 2" [("ssbFrequency", "640000")] [("smtc1 periodicity", 20), ("smtc1 offset", 0), ("smtc1 duration", 5)], measObject "SCG 2" [("ssbFrequency", "640000")] [("smtc1 periodicity", 20), ("smtc1 offset", 10), ("smtc1 duration", 5)]] false
  broken := measGives [inConnected, measObject "MCG 2" [("ssbFrequency", "640000"), ("used for RSSI", present), ("measurementSlots", "1100"), ("endSymbol", "1")], measObject "LTE 2" [("ssbFrequency", "640000"), ("used for RSSI", present), ("measurementSlots", "1010"), ("endSymbol", "1")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkWindows.watch : Watch measNetworkWindows where read := rrcDeeds measSendings

/-- The CSI-RS resources of an object, in the fields `CSI-RS resource`, each with its startPRB and its nrofPRBs; the number `maximum of 38.214` is the most of them that 38.214 allows. -/
def measCentre (o : RrcMessage) (resource : String) : Option Nat := (o.number (resumeEntryOf "startPRB" resource)).bind fun s => (o.number (resumeEntryOf "nrofPRBs" resource)).map fun n => s + n / 2
def measCsiWrong (o : RrcMessage) : Bool :=
  let all := o.all "CSI-RS resource"; let centres := all.filterMap (measCentre o)
  centres.any (· != centres.headD 0) || (o.number "maximum of 38.214").any (· < all.length)
def measCsiRsWrong {l : List Act} (x : RrcDeed l) : Bool := (measObjects x).any measCsiWrong
/-- All the CSI-RS resources configured in a measurement object have the same centre frequency, startPRB plus the half of nrofPRBs rounded down; and their number does not exceed the maximum that 38.214 gives. -/
abbrev measNetworkCsiRs : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.2.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measCsiRsWrong x
  demands x := x.done = false
  respected := measGives [inConnected, measObject "MCG 2" [("CSI-RS resource", "1"), ("CSI-RS resource", "2")] [("startPRB of 1", 0), ("nrofPRBs of 1", 48), ("startPRB of 2", 4), ("nrofPRBs of 2", 48)]] false
  broken := measGives [inConnected, measObject "MCG 2" [("CSI-RS resource", "1"), ("CSI-RS resource", "2")] [("maximum of 38.214", 1)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkCsiRs.watch : Watch measNetworkCsiRs where read := rrcDeeds measSendings

/-! ## The configuration as a whole -/

def measFiltersWrong {l : List Act} (x : RrcDeed l) : Bool := ["MCG", "SCG"].any fun g => decide (2 < ((measHeld x measQuantityKind g).number "quantityConfigNR-List").getD 0)
/-- The network configures at most two quantity configurations for NR, in each cell group. -/
abbrev measNetworkFilters : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measFiltersWrong x
  demands x := x.done = false
  respected := measGives [inConnected, measQuantityConfig "MCG" 3 []] false
  broken := measGives [inConnected, measQuantityConfig "SCG" 3 []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkFilters.watch : Watch measNetworkFilters where read := rrcDeeds measSendings

/-- The configurations for the CBR and for the Rx-Tx time difference: an object of the sidelink or of this difference, or a report configuration for them. -/
def measMcgOnly (m : RrcMessage) : Bool := measSays m "measObject" ["measObjectNR-SL", "measObjectRxTxDiff"] || m.says "reportConfig" "reportConfigNR-SL" || m.says "reportType" "rxTxPeriodical"
def measGroupsWrong {l : List Act} (x : RrcDeed l) : Bool := [measObjectKind, measReportKind].any fun k => (measNamesOf x k).any fun n => measGroup n == "SCG" && measMcgOnly (measHeld x k n)
/-- The measConfig associated with the SCG has nothing that concerns CBR measurements or the measurement of the Rx-Tx time difference: the network puts that only in the measConfig associated with the MCG. -/
abbrev measNetworkMcgOnly : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measGroupsWrong x
  demands x := x.done = false
  respected := measGives [inConnected, measObject "SCG 2" [("measObject", "measObjectRxTxDiff")]] false
  broken := measGives [inConnected, measReport "SCG 1" [("reportConfig", "reportConfigNR-SL")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkMcgOnly.watch : Watch measNetworkMcgOnly where read := rrcDeeds measSendings

/-- The messages of the network that do not give a measurement configuration. -/
def measOtherMessages : List String := [rrcSetup, rrcRelease, rrcReject, rrcReestablishment, securityModeCommand, mobilityFromNRCommand]
/-- The network gives the measurement configuration in an RRCReconfiguration or an RRCResume: no other message to the UE has a measConfig. -/
abbrev measNetworkCarries : Rule (RrcDeed (measOtherMessages.map submission)) where
  sources := [⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.sent.has "measConfig" ∧ measOtherMessages.any x.submits = true
  demands x := x.done = false
  respected := upon (meetsInRrc "need to change the connection") (submitsRrc { name := rrcSetup, fields := [("measConfig", present)] }) [] false
  broken := upon (meetsInRrc "need to change the connection") (submitsRrc { name := rrcRelease, fields := [("measConfig", present)] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkCarries.watch : Watch measNetworkCarries where read := rrcDeeds (measOtherMessages.map submission)

/-- A situation where nothing goes, and where the network refrains: an SpCell without object, two objects that do not fit, CSI-RS resources beyond the maximum, a filter too many, two measIds for the CGI without object, a condition of three measIds, the sidelink in the SCG, and a measConfig of the MCG on SRB3. -/
def measNothingFits : RrcDeed measSendings := measGives
  [inConnected, generalScgInNrDc, reconfOnSrb3, measHasConfigOf "MCG", measServingWith "MCG 0" [("SpCell", present)] [], measQuantityConfig "SCG" 3 [], measReport "SCG 1" [("reportConfig", "reportConfigNR-SL"), ("reportType", "reportCGI")], measReport "MCG 1" [("reportType", "reportCGI")],
   reconfMeasId "MCG 3" "MCG 1" "MCG 9", reconfMeasId "SCG 3" "SCG 1" "SCG 9", measCondition "1" ["MCG 3", "MCG 4", "MCG 5"],
   measObject "MCG 2" [("ssbFrequency", "640000"), ("ssbSubcarrierSpacing", "kHz30"), ("CSI-RS resource", "1"), ("CSI-RS resource", "2")] [("smtc1 periodicity", 20), ("smtc1 offset", 0), ("smtc1 duration", 5), ("maximum of 38.214", 1)],
   measObject "SCG 2" [("ssbFrequency", "640000"), ("ssbSubcarrierSpacing", "kHz15")] [("smtc1 periodicity", 20), ("smtc1 offset", 10), ("smtc1 duration", 5)]] false [("cell group of measConfig", "MCG")]
def measWaysWrong {l : List Act} (x : RrcDeed l) : Bool := x.is generalScgInNrDc && ((x.sent.says "cell group of measConfig" "MCG" && (x.is reconfOnSrb3 || x.sent.has "embedded")) || (x.sent.says "cell group of measConfig" "SCG" && x.isNot reconfOnSrb3 && !x.sent.has "embedded"))
/-- In NR-DC, the measConfig that an RRCReconfiguration sent on SRB3 brings is not the one associated with the MCG: this one comes in the RRCReconfiguration sent on SRB1, and that of the SCG on SRB3, or in an RRCReconfiguration embedded in one sent on SRB1. The field `cell group of measConfig` of the message says which one it is, and `embedded` that the message is inside another one. -/
abbrev measNetworkWays : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := measSent x ∧ measWaysWrong x
  demands x := x.done = false
  respected := measNothingFits
  broken := measGives [inConnected, generalScgInNrDc] true [("cell group of measConfig", "SCG")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkWays.watch : Watch measNetworkWays where read := rrcDeeds measSendings

/-! ## What the network may do -/

/-- What the rules above forbid is in the configuration. -/
def measWrongly {l : List Act} (x : RrcDeed l) : Bool :=
  measLinksWrong x || measConditionsWrong x || measServingWrong x || measFrequenciesWrong x || measWindowsWrong x || measCsiRsWrong x || measFiltersWrong x || measGroupsWrong x || measOnceWrong x || measWaysWrong x

/-- Fact: the UE is in RRC_CONNECTED, or this message takes it there. -/
def measConnected {l : List Act} (x : RrcDeed l) : Bool := x.is inConnected || x.submits rrcResume
/-- What a measurement configuration may ask for. Each name stands as the value of the field `asks for` of the message. -/
def measMayAsk : List String :=
  ["NR measurements", "inter-RAT measurements of E-UTRA frequencies", "inter-RAT measurements of UTRA-FDD frequencies", "NR sidelink measurements of L2 U2N Relay UEs", "CBR measurements for NR sidelink and V2X sidelink",
   "reports", "evaluation of conditional reconfigurations", "evaluation of LTM cell switch conditions",
   "results per SS/PBCH block", "results per cell based on SS/PBCH blocks", "SS/PBCH block indexes", "results per CSI-RS resource", "results per cell based on CSI-RS resources", "CSI-RS resource measurement identifiers",
   "results per SRS resource", "SRS resource indexes", "results per CLI-RSSI resource", "CLI-RSSI resource indexes", "UE Rx-Tx time difference based on CSI-RS for tracking or PRS",
   "cell-specific offsets", "exclude-listed cells", "allow-listed NR cells", "RSRP, RSRQ and SINR per NR cell with the parameters of measObject and reportConfig", "sidelink results of the serving and candidate L2 U2N Relay UEs with measObjectRelay"]
/-- As long as it keeps to the rules above, the network may configure a UE in RRC_CONNECTED, with a measConfig, to perform measurements: of NR, of E-UTRA and UTRA-FDD frequencies, of L2 U2N Relay UEs on the NR sidelink, and of the CBR of the NR and V2X sidelinks. It may have them reported, or used to evaluate conditional reconfigurations or the conditions of an LTM cell switch.
    It may ask for results per SS/PBCH block, per cell based on them, and for their indexes; the same on CSI-RS resources, with their identifiers; results per SRS resource and per CLI-RSSI resource, with their indexes; the Rx-Tx time difference on the CSI-RS for tracking or the PRS. It may give, with an object, cell-specific offsets, exclude-listed cells, and for NR allow-listed cells. It may have RSRP, RSRQ and SINR of NR cells derived with the parameters of the object and of the report configuration, and the results of the serving and candidate relay UEs with measObjectRelay. -/
abbrev measNetworkMay : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.1"⟩, ⟨"38.331", "5.5.3.1"⟩, ⟨"38.331", "5.5.3.3"⟩, ⟨"38.331", "5.5.3.4"⟩]
  strength := .may
  actors := ["network"]
  applies x := measSent x ∧ measConnected x ∧ measWrongly x = false ∧ x.sent.all "asks for" ≠ [] ∧ (x.sent.all "asks for").all measMayAsk.contains = true
  demands x := x.done = true
  respected := measGives [inConnected] true [("asks for", "NR measurements"), ("asks for", "SS/PBCH block indexes")]
  broken := measGives [inConnected] false [("asks for", "NR measurements")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkMay.watch : Watch measNetworkMay where read := rrcDeeds measSendings

/-- The quantities that may trigger a report and those that a report may give: for cells, for CLI. -/
def measCellQuantities : List String := ["RSRP", "RSRQ", "SINR", "RSCP", "EcN0"]
def measCliQuantities : List String := ["srs-RSRP", "cli-RSSI"]
def measCombinations : List (List String) := [["RSRP"], ["RSRQ"], ["SINR"], ["RSRP", "RSRQ"], ["RSRP", "SINR"], ["RSRQ", "SINR"], ["RSRP", "RSRQ", "SINR"], ["RSCP"], ["EcN0"], ["RSCP", "EcN0"]]
def measSameSet (a b : List String) : Bool := a.eraseDups.length == b.length && a.all b.contains
/-- A report configuration is among those that the network may give: the trigger quantity, if there is one, is any of its kind, and the reporting quantities are one of the combinations listed, whatever the trigger quantity. -/
def measQuantitiesFree (r : RrcMessage) : Bool :=
  let trigger := r.all "trigger quantity"; let cells := ["reportQuantityCell", "reportQuantity", "reportQuantityUTRA-FDD"].flatMap r.all; let beams := r.all "reportQuantityRS-Indexes"; let cli := r.all "reportQuantityCLI"
  if cli != [] || trigger.any measCliQuantities.contains then trigger.all measCliQuantities.contains && cli.all measCliQuantities.contains && cli.length ≤ 1 && cells == [] && beams == []
  else trigger.all measCellQuantities.contains && measCombinations.any (measSameSet cells) && (beams == [] || measCombinations.any (measSameSet beams))
/-- As long as it keeps to the rules above, the network may configure for cells RSRP, RSRQ, SINR, RSCP or EcN0 as the trigger quantity, and as the reporting quantities of cells and of beams any of these combinations, whatever the trigger quantity: one, two or three of RSRP, RSRQ and SINR; one or both of RSCP and EcN0. For CLI, it may configure SRS-RSRP or CLI-RSSI as the trigger quantity, and either of them as the reporting quantity. It may also ask for information per beam: the results with the identifiers, or the identifiers only. -/
abbrev measNetworkQuantities : Rule (RrcDeed measSendings) where
  sources := [⟨"38.331", "5.5.3.1"⟩]
  strength := .may
  actors := ["network"]
  applies x := measSent x ∧ measConnected x ∧ measWrongly x = false ∧ measHas x measReportKind (x.sent.get "the report configuration" |>.getD "") ∧ measQuantitiesFree (measHeld x measReportKind (x.sent.get "the report configuration" |>.getD ""))
  demands x := x.done = true
  respected := measGives [inConnected, measReport "MCG 1" [("trigger quantity", "SINR"), ("reportQuantityCell", "RSRP"), ("reportQuantityCell", "RSRQ")]] true [("the report configuration", "MCG 1")]
  broken := measGives [inConnected, measReport "MCG 1" [("trigger quantity", "srs-RSRP"), ("reportQuantityCLI", "cli-RSSI")]] false [("the report configuration", "MCG 1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measNetworkQuantities.watch : Watch measNetworkQuantities where read := rrcDeeds measSendings

/-! ## The subjects -/

def measNeed := meetsInRrc "need to change the connection"
def measNot : List Act := [submitsRrc (reconfMsg [("measConfig", present)])]
/-- A network gives a measurement of NR cells with two quantities, and refrains from measIds without an object, twice for the CGI, and three in a condition. -/
def measNetworkScenario : List Event := siCourse
  [siPlain measNeed [inConnected, measReport "MCG 1" [("trigger quantity", "RSRP"), ("reportQuantityCell", "RSRP"), ("reportQuantityCell", "RSRQ")]] [submitsRrc (reconfMsg [("measConfig", present), ("asks for", "NR measurements"), ("the report configuration", "MCG 1")])],
   siPlain measNeed [inConnected, reconfMeasId "MCG 3" "MCG 1" "MCG 2", reconfMeasId "SCG 3" "SCG 1" "SCG 2", measReport "MCG 1" [("reportType", "reportCGI")], measReport "SCG 1" [("reportType", "reportCGI")], measCondition "1" ["MCG 3", "MCG 4", "MCG 5"]] [] measNot]
def measNetworkSubject : Subject where
  title := "What the network configures for the measurements: identities"
  members := [⟨measNetworkMay.watch⟩, ⟨measNetworkQuantities.watch⟩, ⟨measNetworkLinks.watch⟩, ⟨measNetworkOnce.watch⟩, ⟨measNetworkConditions.watch⟩]
  scenario := measNetworkScenario
  together := Or.inr (by decide +kernel)

/-- A network refrains from objects that do not go together. -/
def measObjectsScenario : List Event := siCourse
  [siPlain measNeed [inConnected, measHasConfigOf "MCG", measServingWith "MCG 0" [("SpCell", present)] [], measObject "MCG 2" [("ssbFrequency", "640000"), ("ssbSubcarrierSpacing", "kHz30"), ("CSI-RS resource", "1"), ("CSI-RS resource", "2")] [("smtc1 periodicity", 20), ("smtc1 offset", 0), ("smtc1 duration", 5), ("maximum of 38.214", 1)],
      measObject "SCG 2" [("ssbFrequency", "640000"), ("ssbSubcarrierSpacing", "kHz15")] [("smtc1 periodicity", 20), ("smtc1 offset", 10), ("smtc1 duration", 5)]] [] measNot]
def measObjectsSubject : Subject where
  title := "What the network configures for the measurements: objects"
  members := [⟨measNetworkServing.watch⟩, ⟨measNetworkFrequencies.watch⟩, ⟨measNetworkWindows.watch⟩, ⟨measNetworkCsiRs.watch⟩]
  scenario := measObjectsScenario
  together := Or.inr (by decide +kernel)

/-- A network refrains from a measConfig with too many filters, from CBR in the SCG, from a measConfig of the MCG on SRB3, and from one in RRCRelease. -/
def measWholeScenario : List Event := siCourse
  [siPlain measNeed [inConnected, generalScgInNrDc, reconfOnSrb3, measQuantityConfig "SCG" 3 [], measReport "SCG 1" [("reportConfig", "reportConfigNR-SL")]] [] [submitsRrc (reconfMsg [("measConfig", present), ("cell group of measConfig", "MCG")])],
   siPlain measNeed [inConnected] [] [submitsRrc { name := rrcRelease, fields := [("measConfig", present)] }]]
def measWholeSubject : Subject where
  title := "What the network configures for the measurements: the whole"
  members := [⟨measNetworkFilters.watch⟩, ⟨measNetworkMcgOnly.watch⟩, ⟨measNetworkCarries.watch⟩, ⟨measNetworkWays.watch⟩]
  scenario := measWholeScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
