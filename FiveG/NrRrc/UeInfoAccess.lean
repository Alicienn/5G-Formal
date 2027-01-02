import FiveG.NrRrc.UeInfoWords

/-! The random access report: when the UE adds an entry to VarRA-Report and what it writes there (38.331 5.7.10.4), and ra-InformationCommon, which other reports use too (5.7.10.5), with the field descriptions of UEInformationResponse on both.

* **The random access procedure** that the report is about is what the UE holds on the matter `ueInfoAccess`.
* **Runs.** perRAInfoList has an entry for each run of successive attempts on one beam, an SS/PBCH block or a CSI-RS; `run 1` is the name of such a run, and `try 1` that of an attempt in it. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-! ## 5.7.10.4: an entry in VarRA-Report -/

/-- Causes: what makes the UE go through 5.7.10.4. -/
def ueInfoOccasions : List Act :=
  [meetsInRrc "successful completion of a random access procedure initialized with 4-step or 2-step RA type"] ++
  ["failed", "successfully completed"].flatMap fun how => [meetsInRrc "on-demand system information acquisition in RRC_IDLE or RRC_INACTIVE" how, meetsInRrc "RA-SDT operation" how]
def ueInfoAfterAccess {l : List Act} (x : RrcDeed l) : Bool := ueInfoOccasions.any x.after
def ueInfoAccess := "random access procedure"
def ueInfoRaVar := "VarRA-Report"
/-- Fact: VarRA-Report is not empty, and the RPLMN or the PLMN that upper layers selected among those of SIB1 is not in its plmn-IdentityList, or the registered SNPN or the SNPN selected so is not in its snpn-IdentityList. -/
def ueInfoRaForeign := fact "with a VarRA-Report that is not empty and does not list the registered or the selected network"
def ueInfoClearsRa := discarding "content of VarRA-Report"
/-- After a successful random access procedure initialized with 4-step or 2-step RA type, an on-demand acquisition of system information in RRC_IDLE or RRC_INACTIVE, failed or successful, or an RA-SDT operation, failed or successful, the UE clears VarRA-Report if it is not empty and does not list the network: the RPLMN or the PLMN selected by upper layers among those of SIB1, in plmn-IdentityList; the registered SNPN or the SNPN selected so, in snpn-IdentityList. It does not clear it otherwise. -/
abbrev ueInfoClearsForeign : Rule (RrcDeed [ueInfoClearsRa]) where
  sources := [⟨"38.331", "5.7.10.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAfterAccess x
  demands x := x.done = x.is ueInfoRaForeign
  respected := upon (meetsInRrc "RA-SDT operation" "failed") ueInfoClearsRa [ueInfoRaForeign]
  broken := upon (meetsInRrc "RA-SDT operation" "failed") ueInfoClearsRa
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoClearsForeign.watch : Watch ueInfoClearsForeign where read := rrcDeeds [ueInfoClearsRa]

/-- The names that go with the network of the UE: PLMNs, or SNPNs in SNPN access mode. -/
def ueInfoListName {l : List Act} (x : RrcDeed l) : String := if x.is establishmentSnpnMode then "snpn-IdentityList" else "plmn-IdentityList"
/-- The list of equivalent networks that the UE stores, with the registered one. -/
def ueInfoEquivalents := "equivalent network"
/-- The networks that VarRA-Report lists now: none once it is cleared. -/
def ueInfoRaListed {l : List Act} (x : RrcDeed l) : List String := if x.is ueInfoRaForeign then [] else (ueInfoHeld x ueInfoRaVar).all (ueInfoListName x)
def ueInfoRaRoom {l : List Act} (x : RrcDeed l) : Bool :=
  let entries := if x.is ueInfoRaForeign then 0 else ((ueInfoHeld x ueInfoRaVar).all "ra-ReportList").length; let listed := ueInfoRaListed x
  decide (entries < 8) && (decide (listed.length < 12) || (listed.length == 12 && ((ueInfoHeld x ueInfoAccess).all ueInfoEquivalents).all listed.contains))
/-- Deed: the UE appends an entry to VarRA-Report, with these fields; the identities go in the list of the variable. -/
def ueInfoAppends (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := { storing "new entry of VarRA-Report" with about := pack ({ fields := fields, numbers := numbers } : RrcMessage) }
def ueInfoAppending : List Act := [storing "new entry of VarRA-Report"]
/-- On these occasions the UE appends an entry on the procedure to VarRA-Report, if ra-ReportList has fewer than 8 entries, and the list of identities of the variable, PLMNs outside SNPN access mode and SNPNs in it, has fewer than 12, or has 12 and all the equivalent networks that the UE stores are among them. It appends none otherwise. What is cleared first on the same occasion does not count. -/
abbrev ueInfoAppendsIfRoom : Rule (RrcDeed ueInfoAppending) where
  sources := [⟨"38.331", "5.7.10.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAfterAccess x
  demands x := x.done = ueInfoRaRoom x
  respected := upon (meetsInRrc "RA-SDT operation" "successfully completed") (ueInfoAppends []) [ueInfoHolds ueInfoRaVar ((List.range 8).map fun n => ("ra-ReportList", "old " ++ toString n))] false
  broken := upon (meetsInRrc "RA-SDT operation" "successfully completed") (ueInfoAppends []) [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoAppendsIfRoom.watch : Watch ueInfoAppendsIfRoom where read := rrcDeeds ueInfoAppending

/-- The UE appends an entry on one of these occasions. -/
def ueInfoAppended {l : List Act} (x : RrcDeed l) : Bool := ueInfoAfterAccess x && x.done
/-- To write a situation shortly: the UE knows this of the procedure, has these other facts, and appends this entry. -/
def ueInfoAppendedWith {l : List Act} (own : List (String × String)) (ownNumbers : List (String × Nat)) (known : List Act) (fields : List (String × String)) (numbers : List (String × Nat) := []) : RrcDeed l :=
  upon (meetsInRrc "successful completion of a random access procedure initialized with 4-step or 2-step RA type") (ueInfoAppends fields numbers) (ueInfoHolds ueInfoAccess own ownNumbers :: known)

/-- With an entry, the UE sets the list of identities of VarRA-Report: to have the list of equivalent networks that it stores, the registered one among them, of which it takes 12 at most; if it stores none, the one that upper layers selected among those of SIB1. These are PLMNs, in plmn-IdentityList, outside SNPN access mode, and SNPNs, in snpn-IdentityList, in this mode; no identity goes in the other list. No other identity is there, but those that the variable had already. -/
abbrev ueInfoEntryNetwork : Rule (RrcDeed ueInfoAppending) where
  sources := [⟨"38.331", "5.7.10.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAppended x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x; let here := ueInfoListName x; let given := m.all here; let all := own.all ueInfoEquivalents; let due := if all.isEmpty then own.all "selected network" else all
  !m.has (if here == "snpn-IdentityList" then "plmn-IdentityList" else "snpn-IdentityList") && given.all (fun n => due.contains n || (ueInfoRaListed x).contains n) && decide (given.length ≤ 12) && (own.all "registered network").all (fun n => !all.contains n || given.contains n) &&
  if decide (due.length ≤ 12) then due.all given.contains else (due.filter given.contains).length == 12) = true
  respected := ueInfoAppendedWith [(ueInfoEquivalents, "208 01"), (ueInfoEquivalents, "208 10"), ("registered network", "208 01"), (ueInfoGlobal "the cell", "a"), ("raPurpose", "accessRelated")] [] [] [("plmn-IdentityList", "208 01"), ("plmn-IdentityList", "208 10"), ("cellId", "a"), ("raPurpose", "accessRelated"), ("ra-InformationCommon", present)]
  broken := ueInfoAppendedWith [("selected network", "208 01 b")] [] [establishmentSnpnMode] [("plmn-IdentityList", "208 01")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoEntryNetwork.watch : Watch ueInfoEntryNetwork where read := rrcDeeds ueInfoAppending

/-- The global identity that spCellID has to have: see the comment of the rule. -/
def ueInfoSpCell (own m : RrcMessage) : Option String :=
  let pCell := own.get (ueInfoGlobal "the PCell"); let psCell := own.get (ueInfoGlobal "the PSCell")
  if own.says "performed on" "SCell of the MCG" then pCell else if own.says "performed on" "SCell of the SCG" then psCell.orElse fun _ => pCell
  else if own.says "performed on" "PSCell" && !(psCell.isSome && m.get "cellId" == psCell) then pCell else none
/-- In the entry, cellId is the cell where the preamble was transmitted: its global cell identity, with the tracking area code if the UE has it, and failing this its physical cell identity and carrier frequency.
    A UE that supports the indication of the SpCell sets spCellID to the global cell identity of the PCell for a procedure on an SCell of the MCG; for one on an SCell of the SCG, to that of the PSCell, and failing this of the PCell; for one on the PSCell, to that of the PCell, if cellId is not the global cell identity of the PSCell. In the other cases spCellID is absent. -/
abbrev ueInfoEntryCells : Rule (RrcDeed ueInfoAppending) where
  sources := [⟨"38.331", "5.7.10.4"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAppended x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x; let cell := if own.says "performed on" "PSCell" then "the PSCell" else "the cell"
  m.has "cellId" && ueInfoIs m "cellId" (ueInfoCell own cell) && ueInfoIs m "spCellID" (if x.is (supporting "spCell ID indication") then ueInfoSpCell own m else none)) = true
  respected := ueInfoAppendedWith [("selected network", "208 01"), ("performed on", "SCell of the SCG"), (ueInfoLocal "the cell", "c"), (ueInfoGlobal "the PCell", "a"), ("raPurpose", "schedulingRequestFailure")] [] [supporting "spCell ID indication"]
    [("plmn-IdentityList", "208 01"), ("cellId", "c"), ("spCellID", "a"), ("raPurpose", "schedulingRequestFailure"), ("ra-InformationCommon", present)]
  broken := ueInfoAppendedWith [("performed on", "PSCell"), (ueInfoGlobal "the PSCell", "b"), (ueInfoGlobal "the PCell", "a")] [] [supporting "spCell ID indication"] [("cellId", "b"), ("spCellID", "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoEntryCells.watch : Watch ueInfoEntryCells where read := rrcDeeds ueInfoAppending

/-- Why SDT failed, and the value that says it. The two other values of the field, configuredGrantTimer and cg-SDT-TimeAlignmentTimer, are not used in this release. -/
def ueInfoSdtCauses : List (String × String) :=
  [("expiry of T319a", "t319a-expiry"), ("indication from RLC that the maximum of retransmissions is reached", "maxRetxThreshold"), ("indication from MAC that preambleTransMax is reached", "preambleTransMax"), ("cell re-selection of the UE", "cellReselection")]
/-- In the entry, sdt-Failed is there if the procedure was started for SDT and the SDT transmission failed. A UE that supports SDT information in this report then also sets sdt-FailureCause: t319a-expiry on the expiry of T319a, maxRetxThreshold when RLC reached its maximum of retransmissions during the SDT procedure, preambleTransMax when MAC reached that number of preambles, cellReselection when the UE re-selected a cell; it does not use configuredGrantTimer and cg-SDT-TimeAlignmentTimer.
    If the conditions to start MO-SDT were evaluated as 38.321 says and not fulfilled, such a UE sets sdt-DL-Rsrp-Info and sdt-UL-DataVolume to the RSRP measured and to the UL data volume at that evaluation, the volume over the radio bearers configured for SDT, in bytes, 96000 if it is larger. Each of the four is absent otherwise. -/
abbrev ueInfoEntrySdt : Rule (RrcDeed ueInfoAppending) where
  sources := [⟨"38.331", "5.7.10.4"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAppended x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x; let failed := own.says "started for" "SDT" && own.has "failure of the SDT"; let more := x.is (supporting "RA report for SDT related information"); let unmet := more && own.has "conditions to start MO-SDT evaluated and not fulfilled"
  ueInfoFlag m "sdt-Failed" failed && ueInfoIs m "sdt-FailureCause" (if failed && more then (own.get "failure of the SDT").bind (fun w => ueInfoSdtCauses.lookup w) else none) && (!(failed && more) || m.has "sdt-FailureCause") &&
  ueInfoCounts m "sdt-DL-Rsrp-Info" (if unmet then own.number "RSRP at the evaluation of SDT" else none) && ueInfoCounts m "sdt-UL-DataVolume" (if unmet then ueInfoCapped 96000 (own.number "UL data volume at the evaluation of SDT") else none)) = true
  respected := ueInfoAppendedWith [("selected network", "208 01"), (ueInfoGlobal "the cell", "a"), ("raPurpose", "accessRelated"), ("started for", "SDT"), ("failure of the SDT", "expiry of T319a")] [] [supporting "RA report for SDT related information"]
    [("plmn-IdentityList", "208 01"), ("cellId", "a"), ("raPurpose", "accessRelated"), ("ra-InformationCommon", present), ("sdt-Failed", "true"), ("sdt-FailureCause", "t319a-expiry")]
  broken := ueInfoAppendedWith [("conditions to start MO-SDT evaluated and not fulfilled", "true")] [("RSRP at the evaluation of SDT", 40), ("UL data volume at the evaluation of SDT", 120000)] [supporting "RA report for SDT related information"] [] [("sdt-DL-Rsrp-Info", 40), ("sdt-UL-DataVolume", 120000)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoEntrySdt.watch : Watch ueInfoEntrySdt where read := rrcDeeds ueInfoAppending

/-- Why a random access procedure was started, and the value of raPurpose that says it. -/
def ueInfoPurposes : List (String × String) :=
  [("initial access from RRC_IDLE", "accessRelated"), ("RRC re-establishment", "accessRelated"), ("transition from RRC_INACTIVE", "accessRelated"), ("beam failure recovery in the SpCell", "beamFailureRecovery"), ("reconfiguration with sync other than an MCG LTM cell switch", "reconfigurationWithSync"),
   ("RACH-based MCG LTM cell switch", "ltm"), ("DL or UL data in RRC_CONNECTED in the SpCell while timeAlignmentTimer of the PTAG does not run", "ulUnSynchronized"), ("PDCCH order in a serving cell", "ulUnSynchronized"), ("failure of scheduling requests", "schedulingRequestFailure"),
   ("no valid PUCCH resource for scheduling requests", "noPUCCHResourceAvailable"), ("request of system information on demand with Msg1", "requestForOtherSI"), ("request of system information on demand with Msg3", "msg3RequestForOtherSI"), ("consistent uplink LBT failures in the SpCell", "lbt-Failure")]
/-- The purposes of a random access procedure that is about the SCG. -/
def ueInfoScgPurposes : List String := ["beamFailureRecovery", "reconfigurationWithSync", "ulUnSynchronized", "schedulingRequestFailure", "noPUCCHResourceAvailable", "lbt-Failure"]
/-- In the entry, ra-InformationCommon is there, set as 5.7.10.5 says, and raPurpose says why the procedure was started: accessRelated for initial access from RRC_IDLE, re-establishment or the transition from RRC_INACTIVE; beamFailureRecovery for a successful recovery from beam failure in the SpCell; reconfigurationWithSync for a reconfiguration with sync, but ltm if this is an MCG LTM cell switch with random access; ulUnSynchronized for DL or UL data that arrive in the SpCell in RRC_CONNECTED while timeAlignmentTimer does not run in the PTAG, or for a PDCCH order in a serving cell; schedulingRequestFailure for failures of scheduling requests; noPUCCHResourceAvailable without valid PUCCH resources for them; requestForOtherSI and msg3RequestForOtherSI for a request of system information on demand with Msg1 and with Msg3; lbt-Failure for consistent uplink LBT failures in the SpCell.
    On the SCG, only the purposes beamFailureRecovery, reconfigurationWithSync, ulUnSynchronized, schedulingRequestFailure, noPUCCHResourceAvailable and lbt-Failure are used. -/
abbrev ueInfoEntryPurpose : Rule (RrcDeed ueInfoAppending) where
  sources := [⟨"38.331", "5.7.10.4"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoAppended x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x
  m.has "raPurpose" && m.has "ra-InformationCommon" && ((own.get "reason").bind fun w => ueInfoPurposes.lookup w).all (m.says "raPurpose") && (!["PSCell", "SCell of the SCG"].any (own.says "performed on") || (m.get "raPurpose").any ueInfoScgPurposes.contains)) = true
  respected := ueInfoAppendedWith [("selected network", "208 01"), (ueInfoGlobal "the cell", "a"), ("reason", "RACH-based MCG LTM cell switch")] [] [] [("plmn-IdentityList", "208 01"), ("cellId", "a"), ("raPurpose", "ltm"), ("ra-InformationCommon", present)]
  broken := ueInfoAppendedWith [("reason", "RACH-based MCG LTM cell switch")] [] [] [("raPurpose", "reconfigurationWithSync"), ("ra-InformationCommon", present)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoEntryPurpose.watch : Watch ueInfoEntryPurpose where read := rrcDeeds ueInfoAppending

/-- The UE variables with a report that it may drop after a time, each with the fact that says that it is old enough. -/
def ueInfoOld (what : String) : Act := fact ("48 hours or more after the last " ++ what ++ " was added to its variable")
def ueInfoAges : List (Act × List Act) :=
  [(discarding "VarRA-Report", [ueInfoOld "random access information"]), (discarding "VarSuccessHO-Report", [ueInfoOld "successful handover information"]),
   (discarding "VarSuccessPSCell-Report", [ueInfoOld "information on a successful PSCell change or addition", fact "upon deregistration from the network, as 23.502 says"])]
/-- The UE may discard these reports, and release their variable, 48 hours after it last added information there: VarRA-Report, after that on a successful random access procedure, or on an on-demand acquisition of system information or an RA-SDT procedure, failed or successful; VarSuccessHO-Report; VarSuccessPSCell-Report. It may also discard this last one upon deregistration from the network. -/
abbrev ueInfoMayForget : Rule (RrcDeed (ueInfoAges.map (·.1))) where
  sources := [⟨"38.331", "5.7.10.4"⟩, ⟨"38.331", "5.7.10.6"⟩, ⟨"38.331", "5.7.10.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.after (meetsInRrc "time passing") ∧ ueInfoAges.any fun (deed, ages) => x.deed == deed && ages.any x.is
  demands x := x.done = true
  respected := upon (meetsInRrc "time passing") (discarding "VarRA-Report") [ueInfoOld "random access information"]
  broken := upon (meetsInRrc "time passing") (discarding "VarSuccessHO-Report") [ueInfoOld "successful handover information"] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoMayForget.watch : Watch ueInfoMayForget where read := rrcDeeds (ueInfoAges.map (·.1))

/-! ## 5.7.10.5: ra-InformationCommon -/

/-- Deed: the UE sets the content of ra-InformationCommon, for the last random access procedure, completed or failed. Cause: a report needs it. -/
def ueInfoSetsCommon (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := { verb := "sets the content of ra-InformationCommon", about := pack ({ fields := fields, numbers := numbers } : RrcMessage) }
def ueInfoCommonWanted := meetsInRrc "determination of ra-InformationCommon"
/-- A determination of the content of ra-InformationCommon, done or not, with its situation.
From: none, it is a name for what the rules of these files judge -/
abbrev ueInfoCommonDeed := RrcDeed [FiveG.NrIdle.kind (ueInfoSetsCommon [])]
def ueInfoSetCommon {l : List Act} (x : RrcDeed l) : Bool := x.after ueInfoCommonWanted && x.done
/-- An uplink bandwidth part, for the examples. -/
def ueInfoPlaceFields : List (String × String) := [("absoluteFrequencyPointA", "620000"), ("locationAndBandwidth", "1099"), ("subcarrierSpacing", "kHz30")]
/-- To write a situation shortly: of this procedure in that bandwidth part, this ra-InformationCommon. -/
def ueInfoCommonOf {l : List Act} (own : List (String × String)) (ownNumbers : List (String × Nat)) (fields : List (String × String)) (numbers : List (String × Nat) := []) : RrcDeed l :=
  upon ueInfoCommonWanted (ueInfoSetsCommon (ueInfoPlaceFields ++ fields) numbers) [ueInfoHolds ueInfoAccess (ueInfoPlaceFields ++ own) ownNumbers]
def ueInfoBwpFields : List String := ["locationAndBandwidth", "subcarrierSpacing"]

/-- ra-InformationCommon is about the last random access procedure that was completed or failed. It has absoluteFrequencyPointA, the absolute frequency of the reference resource block, Common RB 0, of the random access resources used, and locationAndBandwidth and subcarrierSpacing of the UL BWP of these resources. -/
abbrev ueInfoCommonPlace : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := ["absoluteFrequencyPointA", "locationAndBandwidth", "subcarrierSpacing"].all fun f => (generalContent x).has f && assistSame (generalContent x) (ueInfoHeld x ueInfoAccess) f f
  respected := ueInfoCommonOf [] [] []
  broken := upon ueInfoCommonWanted (ueInfoSetsCommon [("absoluteFrequencyPointA", "620000"), ("locationAndBandwidth", "1099"), ("subcarrierSpacing", "kHz15")]) [ueInfoHolds ueInfoAccess ueInfoPlaceFields]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonPlace.watch : Watch ueInfoCommonPlace where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- A parameter of the random access resources used, contention based or contention free; it is there only if resources of that kind, with 2 or 4 steps as the name says, were used. -/
def ueInfoBased (p : String) : String := p ++ " of the contention based resources"
def ueInfoFree (p : String) : String := p ++ " of the contention free resources"
/-- The value, unless the other field is there with the same one. -/
def ueInfoUnless (v other : Option String) : Option String := if v.isSome && v == other then none else v
/-- What the UE has to write of the place in frequency of the resources. -/
def ueInfoPlaces (own : RrcMessage) : List (String × Option String) :=
  let b (p : String) := own.get (ueInfoBased p); let f (p : String) := own.get (ueInfoFree p)
  [("msgA-RO-FrequencyStart", b "msgA-RO-FrequencyStart"), ("msgA-RO-FDM", b "msgA-RO-FDM"), ("msg1-FrequencyStart", ueInfoUnless (b "msg1-FrequencyStart") (b "msgA-RO-FrequencyStart")), ("msg1-FDM", ueInfoUnless (b "msg1-FDM") (b "msgA-RO-FDM"))] ++
  ["msg1-FrequencyStart", "msg1-FDM", "msgA-RO-FrequencyStart", "msgA-RO-FDM"].map (fun p => (p ++ "CFRA", f p)) ++ ["msgA-MCS", "nrofPRBs-PerMsgA-PO", "msgA-PUSCH-TimeDomainAllocation", "frequencyStartMsgA-PUSCH", "nrofMsgA-PO-FDM"].map fun p => (p, f p)
/-- ra-InformationCommon has where the random access resources used are in frequency, each field with the value of these resources, and absent if none of that kind was used.
    Contention based: msgA-RO-FrequencyStart and msgA-RO-FDM for 2 steps; msg1-FrequencyStart and msg1-FDM for 4 steps, each left out if its value is that of the matching field for 2 steps, which is there.
    Contention free: msg1-FrequencyStartCFRA and msg1-FDMCFRA for 4 steps; msgA-RO-FrequencyStartCFRA and msgA-RO-FDMCFRA for 2 steps, with msgA-MCS, nrofPRBs-PerMsgA-PO, msgA-PUSCH-TimeDomainAllocation, frequencyStartMsgA-PUSCH and nrofMsgA-PO-FDM.
    A start is the lowest resource block, counted from PRB 0; a number of occasions is that of those multiplexed in frequency at one time. -/
abbrev ueInfoCommonResources : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (ueInfoPlaces (ueInfoHeld x ueInfoAccess)).all fun (f, v) => ueInfoIs (generalContent x) f v
  respected := ueInfoCommonOf [(ueInfoBased "msgA-RO-FrequencyStart", "0"), (ueInfoBased "msgA-RO-FDM", "one"), (ueInfoBased "msg1-FrequencyStart", "0"), (ueInfoBased "msg1-FDM", "two")] [] [("msgA-RO-FrequencyStart", "0"), ("msgA-RO-FDM", "one"), ("msg1-FDM", "two")]
  broken := ueInfoCommonOf [(ueInfoFree "msg1-FrequencyStart", "0"), (ueInfoFree "msg1-FDM", "one")] [] [("msg1-FrequencyStart", "0"), ("msg1-FDM", "one")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonResources.watch : Watch ueInfoCommonResources where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- The subcarrier spacing derived from a PRACH configuration index, where no spacing is configured for the resources. -/
def ueInfoDerived (p : String) : String := "subcarrier spacing derived from " ++ p
/-- What the UE has to write of the subcarrier spacing of the resources: the steps for contention based resources, then those for contention free ones, whose values for the same field come last and count. -/
def ueInfoSpacings (own : RrcMessage) : List (String × Option String) :=
  let onlyTwo := own.has "UL BWP with 2-step resources only"; let either (p q : Option String) := p.orElse fun _ => q
  let two (w : String → String) := own.get (w "msgA-SubcarrierSpacing"); let twoFrom (w : String → String) := if (two w).isNone && onlyTwo then own.get (w (ueInfoDerived "msgA-PRACH-ConfigurationIndex")) else none
  let four := own.get (ueInfoBased "msg1-SubcarrierSpacing"); let kept := ueInfoUnless four (two ueInfoBased); let free := own.get (ueInfoFree "msg1-SubcarrierSpacing"); let from4 (w : String → String) := own.get (w (ueInfoDerived "prach-ConfigurationIndex"))
  [("msgA-SubcarrierSpacing", either (two ueInfoFree) (two ueInfoBased)), ("msgA-SCS-From-prach-ConfigurationIndex", either (twoFrom ueInfoFree) (twoFrom ueInfoBased)), ("msg1-SubcarrierSpacing", either (if (two ueInfoFree).isNone && !onlyTwo then free else none) kept),
   ("msg1-SCS-From-prach-ConfigurationIndex", if kept.isNone then ueInfoUnless (from4 ueInfoBased) (twoFrom ueInfoBased) else none), ("msg1-SubcarrierSpacingCFRA", free), ("msg1-SCS-From-prach-ConfigurationIndexCFRA", if free.isNone then from4 ueInfoFree else none)]
/-- ra-InformationCommon has the subcarrier spacing of the random access resources used, each field absent outside its case.
    For contention based resources, and for contention free ones: msgA-SubcarrierSpacing, that of the 2-step resources, if it is available; failing this, if the UL BWP has 2-step resources only, msgA-SCS-From-prach-ConfigurationIndex, derived from msgA-PRACH-ConfigurationIndex; failing both, msg1-SubcarrierSpacing, that of the 4-step resources.
    For contention based resources also: msg1-SubcarrierSpacing, that of the 4-step resources, if it is available and not equal to an msgA-SubcarrierSpacing that is there; otherwise msg1-SCS-From-prach-ConfigurationIndex, derived from prach-ConfigurationIndex, if not equal to an msgA-SCS-From-prach-ConfigurationIndex that is there.
    For contention free resources also: msg1-SubcarrierSpacingCFRA if the spacing of the 4-step resources is available, and otherwise msg1-SCS-From-prach-ConfigurationIndexCFRA, derived from prach-ConfigurationIndex. -/
abbrev ueInfoCommonSpacing : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (ueInfoSpacings (ueInfoHeld x ueInfoAccess)).all fun (f, v) => ueInfoIs (generalContent x) f v
  respected := ueInfoCommonOf [(ueInfoBased "msgA-SubcarrierSpacing", "kHz30"), (ueInfoBased "msg1-SubcarrierSpacing", "kHz15")] [] [("msgA-SubcarrierSpacing", "kHz30"), ("msg1-SubcarrierSpacing", "kHz15")]
  broken := ueInfoCommonOf [(ueInfoBased (ueInfoDerived "prach-ConfigurationIndex"), "kHz1dot25")] [] [("msg1-SubcarrierSpacing", "kHz1dot25")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonSpacing.watch : Watch ueInfoCommonSpacing where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- For a procedure initialized with RA_TYPE set to 2-stepRA, ra-InformationCommon has dlPathlossRSRP, the RSRP of the DL pathloss reference measured when the type was selected at the initialization; msgA-TransMax, if it was configured: the one of RACH-ConfigDedicated, if it was configured there for this procedure and raPurpose is reconfigurationWithSync or ltm, and otherwise the one of RACH-ConfigCommonTwoStepRA; and msgA-PUSCH-PayloadSize, the index in the table of buffer sizes of 38.321 for the whole payload in the buffer of the UE when it started the 2-step procedure. Each is absent for another procedure. -/
abbrev ueInfoCommonTwoStep : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x; let dedicated := own.get "msgA-TransMax of RACH-ConfigDedicated"
  if own.says "RA_TYPE" "2-stepRA" then ["dlPathlossRSRP", "msgA-PUSCH-PayloadSize"].all (fun f => m.has f && assistSame m own f f) &&
    ueInfoIs m "msgA-TransMax" (if dedicated.isSome && ["reconfigurationWithSync", "ltm"].any (own.says "raPurpose") then dedicated else own.get "msgA-TransMax of RACH-ConfigCommonTwoStepRA")
  else ["dlPathlossRSRP", "msgA-TransMax", "msgA-PUSCH-PayloadSize"].all fun f => !m.has f) = true
  respected := ueInfoCommonOf [("RA_TYPE", "2-stepRA"), ("raPurpose", "ltm"), ("msgA-TransMax of RACH-ConfigDedicated", "n4"), ("msgA-TransMax of RACH-ConfigCommonTwoStepRA", "n8")] [("dlPathlossRSRP", 50), ("msgA-PUSCH-PayloadSize", 7)] [("msgA-TransMax", "n4")] [("dlPathlossRSRP", 50), ("msgA-PUSCH-PayloadSize", 7)]
  broken := ueInfoCommonOf [("RA_TYPE", "2-stepRA"), ("raPurpose", "accessRelated"), ("msgA-TransMax of RACH-ConfigDedicated", "n4"), ("msgA-TransMax of RACH-ConfigCommonTwoStepRA", "n8")] [("dlPathlossRSRP", 50), ("msgA-PUSCH-PayloadSize", 7)] [("msgA-TransMax", "n4")] [("dlPathlossRSRP", 50), ("msgA-PUSCH-PayloadSize", 7)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonTwoStep.watch : Watch ueInfoCommonTwoStep where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- For a procedure that requests system information on demand, with raPurpose requestForOtherSI or msg3RequestForOtherSI, ra-InformationCommon has intendedSIBs, the SIBs that the UE wanted to receive among those of the SI messages requested, posSIB standing for one or more positioning SIBs; ssbsForSI-Acquisition, the SS/PBCH blocks that it used to receive the SI message; and onDemandSISuccess, true, if it acquired this system information. Each is absent for another purpose, and the last one without success. -/
abbrev ueInfoCommonSi : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x; let si := ["requestForOtherSI", "msg3RequestForOtherSI"].any (own.says "raPurpose")
  ["intendedSIBs", "ssbsForSI-Acquisition"].all (fun f => if si then assistSame m own f f else !m.has f) && (!si || m.has "intendedSIBs") && ueInfoFlag m "onDemandSISuccess" (si && own.has "system information acquired")) = true
  respected := ueInfoCommonOf [("raPurpose", "requestForOtherSI"), ("intendedSIBs", "sibType4"), ("ssbsForSI-Acquisition", "3"), ("system information acquired", "true")] [] [("intendedSIBs", "sibType4"), ("ssbsForSI-Acquisition", "3"), ("onDemandSISuccess", "true")]
  broken := ueInfoCommonOf [("raPurpose", "msg3RequestForOtherSI"), ("intendedSIBs", "sibType4"), ("ssbsForSI-Acquisition", "3")] [] [("intendedSIBs", "sibType4"), ("ssbsForSI-Acquisition", "3"), ("onDemandSISuccess", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonSi.watch : Watch ueInfoCommonSi where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- Each feature with the field that stands for it; slicing has nsag, with the NSAG identities. -/
def ueInfoFeatures : List (String × String) := [("RedCap", "redCap"), ("SDT", "smallData"), ("Msg3 repetitions", "msg3-Repetitions"), ("Msg1 repetitions", "msg1-Repetitions"), ("eRedCap", "eRedCap"), ("slicing", "nsag")]
/-- The combination of features in this field: one flag for each, and the identities for slicing. `list`: where the UE holds the features, `ids`: the NSAG identities. -/
def ueInfoCombination (m own : RrcMessage) (field list ids : String) : Bool :=
  ueInfoFeatures.all fun (feature, f) => if f == "nsag" then m.all (resumeEntryOf f field) == (if own.says list feature then own.all ids else []) && (!own.says list feature || m.has (resumeEntryOf f field)) else ueInfoFlag m (resumeEntryOf f field) (own.says list feature)
/-- When one or more of RedCap, slicing, SDT, Msg3 repetitions, Msg1 repetitions and eRedCap apply to the procedure, ra-InformationCommon has triggeredFeatureCombination, with those that triggered it: redCap, smallData for SDT, msg3-Repetitions, msg1-Repetitions, eRedCap, and for slicing nsag, with the NSAG identities applied, and triggered-S-NSSAI-List, with every S-NSSAI of the slices that triggered the access. If the feature or the combination of features of the resources used is another one, it also has usedFeatureCombination, one or more features in the same way, with in nsag the NSAG identities configured for that combination; and not if it is the same. Without such a feature both are absent. -/
abbrev ueInfoCommonFeatures : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x; let t := "triggeredFeatureCombination"; let u := "usedFeatureCombination"; let triggers := own.all "feature that triggered it"; let used := own.all "feature of the resources used"
  let differs := !(triggers.all used.contains && used.all triggers.contains && own.all "NSAG applied" == own.all "NSAG configured for the resources used")
  if triggers.isEmpty then !m.has t && !m.has u else
    m.has t && ueInfoCombination m own t "feature that triggered it" "NSAG applied" && m.all (resumeEntryOf "triggered-S-NSSAI-List" t) == (if triggers.contains "slicing" then own.all "S-NSSAI of the slices that triggered it" else []) &&
    ueInfoFlag m u differs && (!differs || ueInfoCombination m own u "feature of the resources used" "NSAG configured for the resources used")) = true
  respected := ueInfoCommonOf [("feature that triggered it", "RedCap"), ("feature that triggered it", "slicing"), ("NSAG applied", "5"), ("S-NSSAI of the slices that triggered it", "1"), ("feature of the resources used", "RedCap"), ("startPreambleForThisPartition", "4"), ("numberOfPreamblesPerSSB-ForThisPartition", "8")] []
    [("triggeredFeatureCombination", present), ("redCap of triggeredFeatureCombination", "true"), ("nsag of triggeredFeatureCombination", "5"), ("triggered-S-NSSAI-List of triggeredFeatureCombination", "1"), ("usedFeatureCombination", present), ("redCap of usedFeatureCombination", "true"), ("startPreambleForThisPartition", "4"), ("numberOfPreamblesPerSSB-ForThisPartition", "8")]
  broken := ueInfoCommonOf [("feature that triggered it", "SDT"), ("feature of the resources used", "SDT")] [] [("triggeredFeatureCombination", present), ("smallData of triggeredFeatureCombination", "true"), ("usedFeatureCombination", present), ("smallData of usedFeatureCombination", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonFeatures.watch : Watch ueInfoCommonFeatures where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- In the same case, startPreambleForThisPartition and numberOfPreamblesPerSSB-ForThisPartition have the values of the FeatureCombinationPreambles last used, which goes with the combination of features used: the first preamble of that combination, and how many consecutive preambles it has for each SS/PBCH block. Without a feature that applies, or without such preambles, they are absent. -/
abbrev ueInfoCommonPartition : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := ["startPreambleForThisPartition", "numberOfPreamblesPerSSB-ForThisPartition"].all fun f => if (ueInfoHeld x ueInfoAccess).has "feature that triggered it" then assistSame (generalContent x) (ueInfoHeld x ueInfoAccess) f f else !(generalContent x).has f
  respected := ueInfoCommonOf [("startPreambleForThisPartition", "4")] [] []
  broken := ueInfoCommonOf [("feature that triggered it", "SDT"), ("startPreambleForThisPartition", "4"), ("numberOfPreamblesPerSSB-ForThisPartition", "8")] [] [("startPreambleForThisPartition", "8"), ("numberOfPreamblesPerSSB-ForThisPartition", "8")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonPartition.watch : Watch ueInfoCommonPartition where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-! ### The attempts, beam by beam -/

def ueInfoRuns := "perRAInfoList"
/-- The two kinds of beams, each with its index field and its number field. -/
def ueInfoBeams : List (String × String × String) := [("SS/PBCH block", "ssb-Index", "numberOfPreamblesSentOnSSB"), ("CSI-RS", "csi-RS-Index", "numberOfPreamblesSentOnCSI-RS")]
/-- Every preamble of the run was blocked by LBT. -/
def ueInfoBlocked (own : RrcMessage) (run : String) : Bool := own.number (resumeEntryOf "attempts" run) == own.number (resumeEntryOf "attempts blocked by LBT" run)
/-- ra-InformationCommon has in perRAInfoList an entry for each run of successive attempts on one beam, in the order of the attempts. For a run on an SS/PBCH block: ssb-Index and, in numberOfPreamblesSentOnSSB, the number of successive attempts; for one on a CSI-RS: csi-RS-Index and numberOfPreamblesSentOnCSI-RS. allPreamblesBlocked is there if LBT blocked every preamble of the run, and the number of attempts is then left to the UE; if it did not, lbt-Detected is there if lower layers indicated an LBT failure for the last attempt of the run, before the UE changed beam. Neither is there otherwise. -/
abbrev ueInfoCommonRuns : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x
  m.all ueInfoRuns == own.all ueInfoRuns && (own.all ueInfoRuns).all fun r => ueInfoFlag m (resumeEntryOf "allPreamblesBlocked" r) (ueInfoBlocked own r) && ueInfoFlag m (resumeEntryOf "lbt-Detected" r) (!ueInfoBlocked own r && own.has (resumeEntryOf "last attempt blocked by LBT" r)) &&
    ueInfoBeams.all fun (beam, index, number) => if own.says (resumeEntryOf "beam" r) beam then m.has (resumeEntryOf index r) && m.get (resumeEntryOf index r) == own.get (resumeEntryOf "index" r) && (ueInfoBlocked own r || (m.number (resumeEntryOf number r)).isSome && m.number (resumeEntryOf number r) == own.number (resumeEntryOf "attempts" r))
      else !m.has (resumeEntryOf index r) && !m.has (resumeEntryOf number r)) = true
  respected := ueInfoCommonOf [(ueInfoRuns, "run 1"), ("beam of run 1", "SS/PBCH block"), ("index of run 1", "3"), ("last attempt blocked by LBT of run 1", "true"), (ueInfoRuns, "run 2"), ("beam of run 2", "CSI-RS"), ("index of run 2", "7")]
    [("attempts of run 1", 3), ("attempts blocked by LBT of run 1", 1), ("attempts of run 2", 1), ("attempts blocked by LBT of run 2", 0)]
    [(ueInfoRuns, "run 1"), ("ssb-Index of run 1", "3"), ("lbt-Detected of run 1", "true"), (ueInfoRuns, "run 2"), ("csi-RS-Index of run 2", "7")] [("numberOfPreamblesSentOnSSB of run 1", 3), ("numberOfPreamblesSentOnCSI-RS of run 2", 1)]
  broken := ueInfoCommonOf [(ueInfoRuns, "run 1"), ("beam of run 1", "SS/PBCH block"), ("index of run 1", "3")] [("attempts of run 1", 2), ("attempts blocked by LBT of run 1", 2)] [(ueInfoRuns, "run 1"), ("ssb-Index of run 1", "3"), ("lbt-Detected of run 1", "true")] [("numberOfPreamblesSentOnSSB of run 1", 2)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonRuns.watch : Watch ueInfoCommonRuns where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- The attempt used contention based resources; it was one of 2 steps, and fell back to 4. -/
def ueInfoContends (own : RrcMessage) (a : String) : Bool := own.says (resumeEntryOf "resources" a) "contention based"
def ueInfoTwoSteps (own : RrcMessage) (a : String) : Bool := own.says (resumeEntryOf "type" a) "2-step"
def ueInfoFellBack (own : RrcMessage) (a : String) : Bool := ueInfoTwoSteps own a && own.has (resumeEntryOf "fallback to 4 steps" a)
/-- contentionDetected of an attempt: see the comment of the rule. -/
def ueInfoContention (own m : RrcMessage) (a : String) : Bool :=
  let f := resumeEntryOf "contentionDetected" a; let said := ueInfoIs m f (some (if own.has (resumeEntryOf "contention resolution successful" a) then "false" else "true"))
  if !ueInfoContends own a || own.says "raPurpose" "requestForOtherSI" then !m.has f else if ueInfoTwoSteps own a && !ueInfoFellBack own a then said || !m.has f else said
/-- For a run on an SS/PBCH block whose preambles were not all blocked by LBT, perRAAttemptInfoList has an entry for each attempt in the order of the attempts, except those for which lower layers indicated an LBT failure. In the entry:
    contentionDetected, for an attempt on contention based resources when raPurpose is not requestForOtherSI: true if the contention resolution was not successful for the preamble, false if it was; absent for the other attempts. For a 2-step attempt that did not fall back to 4 steps, the steps of the clause ask for this field and its description excludes it: the rule takes both.
    fallbackToFourStepRA, true, for a 2-step attempt that fell back to 4 steps, and absent for the others;
    dlRSRPAboveThreshold, for an attempt on contention based resources, or on contention free ones in a procedure started by a PDCCH order: true if the RSRP of the SS/PBCH block is above the threshold, and false if not; absent for the others. -/
abbrev ueInfoCommonAttempts : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x
  (own.all ueInfoRuns).all fun r => !own.says (resumeEntryOf "beam" r) "SS/PBCH block" || ueInfoBlocked own r || (let tries := (own.all (resumeEntryOf "attempt" r)).filter fun a => !own.has (resumeEntryOf "blocked by LBT" a)
    m.all (resumeEntryOf "perRAAttemptInfoList" r) == tries && tries.all fun a => ueInfoContention own m a && ueInfoFlag m (resumeEntryOf "fallbackToFourStepRA" a) (ueInfoFellBack own a) &&
      ueInfoIs m (resumeEntryOf "dlRSRPAboveThreshold" a) (if ueInfoContends own a || own.has "started by a PDCCH order" then some (if own.has (resumeEntryOf "RSRP above the threshold" a) then "true" else "false") else none))) = true
  respected := ueInfoCommonOf [(ueInfoRuns, "run 1"), ("beam of run 1", "SS/PBCH block"), ("index of run 1", "3"), ("attempt of run 1", "try 1"), ("blocked by LBT of try 1", "true"), ("attempt of run 1", "try 2"), ("resources of try 2", "contention based"), ("type of try 2", "4-step"), ("RSRP above the threshold of try 2", "true")]
    [("attempts of run 1", 2), ("attempts blocked by LBT of run 1", 1)]
    [(ueInfoRuns, "run 1"), ("ssb-Index of run 1", "3"), ("perRAAttemptInfoList of run 1", "try 2"), ("contentionDetected of try 2", "true"), ("dlRSRPAboveThreshold of try 2", "true")] [("numberOfPreamblesSentOnSSB of run 1", 2)]
  broken := ueInfoCommonOf [(ueInfoRuns, "run 1"), ("beam of run 1", "SS/PBCH block"), ("attempt of run 1", "try 1"), ("resources of try 1", "contention free"), ("type of try 1", "4-step")] [("attempts of run 1", 1), ("attempts blocked by LBT of run 1", 0)]
    [(ueInfoRuns, "run 1"), ("perRAAttemptInfoList of run 1", "try 1"), ("contentionDetected of try 1", "false")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonAttempts.watch : Watch ueInfoCommonAttempts where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- The threshold that dlRSRPAboveThreshold is about: see the comment of the rule. -/
def ueInfoThreshold (own : RrcMessage) (a : String) : String :=
  let two := ueInfoTwoSteps own a; let feature := own.has "feature that triggered it"; let base := if two then "msgA-RSRP-ThresholdSSB" else "rsrp-ThresholdSSB"; let common := if two then "RACH-ConfigCommonTwoStepRA" else "RACH-ConfigCommon"
  if !two && own.says "raPurpose" "beamFailureRecovery" then "rsrp-ThresholdSSB of beamFailureRecoveryConfig" else if feature && own.has "rsrp-ThresholdSSB of the FeatureCombinationPreambles used" then "rsrp-ThresholdSSB of the FeatureCombinationPreambles used"
  else base ++ " of the " ++ common ++ if feature then " with the FeatureCombinationPreambles used" else " of the UL BWP selected"
/-- Deed: the UE compares the RSRP of the SS/PBCH block of this attempt with this threshold, for dlRSRPAboveThreshold. -/
def ueInfoCompares (try_ threshold : String) : Act := { verb := "compares for dlRSRPAboveThreshold", name := threshold, about := letters try_ }
def ueInfoThresholds : List String := ["rsrp-ThresholdSSB of beamFailureRecoveryConfig", "rsrp-ThresholdSSB of the FeatureCombinationPreambles used"] ++
  [("rsrp-ThresholdSSB", "RACH-ConfigCommon"), ("msgA-RSRP-ThresholdSSB", "RACH-ConfigCommonTwoStepRA")].flatMap fun (t, c) => [t ++ " of the " ++ c ++ " with the FeatureCombinationPreambles used", t ++ " of the " ++ c ++ " of the UL BWP selected"]
/-- The threshold of dlRSRPAboveThreshold is one of these, the first whose case holds. In a 4-step attempt: for the recovery from beam failure, the rsrp-ThresholdSSB of beamFailureRecoveryConfig in the UL BWP selected; for feature specific random access, the rsrp-ThresholdSSB of the FeatureCombinationPreambles used, if it is there, and failing this that of the RACH-ConfigCommon that holds these preambles; otherwise that of the rach-ConfigCommon of the UL BWP selected. In a 2-step attempt: for feature specific random access, the same rsrp-ThresholdSSB of the FeatureCombinationPreambles used, if it is there, and failing this the msgA-RSRP-ThresholdSSB of the RACH-ConfigCommonTwoStepRA that holds these preambles; otherwise that of the rach-ConfigCommonTwoStepRA of the UL BWP selected. -/
abbrev ueInfoWhichThreshold : Rule (RrcDeed (ueInfoThresholds.map (ueInfoCompares ""))) where
  sources := [⟨"38.331", "UEInformationResponse"⟩, ⟨"38.331", "5.7.10.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after ueInfoCommonWanted ∧ x.done
  demands x := x.deed.name = ueInfoThreshold (ueInfoHeld x ueInfoAccess) (word x.deed.about)
  respected := upon ueInfoCommonWanted (ueInfoCompares "try 1" "msgA-RSRP-ThresholdSSB of the RACH-ConfigCommonTwoStepRA of the UL BWP selected") [ueInfoHolds ueInfoAccess [("type of try 1", "2-step")]]
  broken := upon ueInfoCommonWanted (ueInfoCompares "try 1" "rsrp-ThresholdSSB of the RACH-ConfigCommon of the UL BWP selected") [ueInfoHolds ueInfoAccess [("type of try 1", "4-step"), ("raPurpose", "beamFailureRecovery")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoWhichThreshold.watch : Watch ueInfoWhichThreshold where read := rrcDeeds (ueInfoThresholds.map (ueInfoCompares ""))

/-- When perRAInfoList-v1660 or perRAInfoList-v1800 is there, it has as many entries as perRAInfoList, in the same order. A CSI-RS whose index is larger than 95 has in csi-RS-Index and csi-RS-Index-v1660 two values whose sum is the index; for the recovery from beam failure the index is the NZP-CSI-RS-ResourceId. -/
abbrev ueInfoCommonExtensions : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x
  ["perRAInfoList-v1660", "perRAInfoList-v1800"].all (fun f => !m.has f || m.all f == m.all ueInfoRuns) && (own.all ueInfoRuns).all fun r => (own.number (resumeEntryOf "CSI-RS index" r)).all fun n =>
    n ≤ 95 || (m.number (resumeEntryOf "csi-RS-Index" r)).getD 0 + (m.number (resumeEntryOf "csi-RS-Index-v1660" r)).getD 0 == n) = true
  respected := ueInfoCommonOf [(ueInfoRuns, "run 1"), ("beam of run 1", "SS/PBCH block"), ("index of run 1", "3")] [("attempts of run 1", 1), ("attempts blocked by LBT of run 1", 1)] [(ueInfoRuns, "run 1"), ("perRAInfoList-v1800", "run 1"), ("ssb-Index of run 1", "3"), ("allPreamblesBlocked of run 1", "true")]
  broken := ueInfoCommonOf [(ueInfoRuns, "run 1"), (ueInfoRuns, "run 2")] [] [(ueInfoRuns, "run 1"), (ueInfoRuns, "run 2"), ("perRAInfoList-v1800", "run 2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonExtensions.watch : Watch ueInfoCommonExtensions where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

/-- ra-InformationCommon has numberOfLBT-Failures if lower layers indicated one LBT failure or more during the procedure: the number of attempts for which they did, 128 if there were more; it is absent if there was none. It has attemptedBWP-InfoList with the locationAndBandwidth and the subcarrierSpacing of each UL BWP where consistent LBT failures were triggered and not cancelled before the procedure succeeded, or before the radio link or handover failure, in the order in which the UE selected these BWPs; without one it is absent. -/
abbrev ueInfoCommonLbt : Rule ueInfoCommonDeed where
  sources := [⟨"38.331", "5.7.10.5"⟩, ⟨"38.331", "UEInformationResponse"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ueInfoSetCommon x
  demands x := (let own := ueInfoHeld x ueInfoAccess; let m := generalContent x; let n := (own.number "attempts with an LBT failure indication").getD 0
  ueInfoCounts m "numberOfLBT-Failures" (if n == 0 then none else some (min n 128)) && m.all "attemptedBWP-InfoList" == own.all "UL BWP with consistent LBT failures" && (m.all "attemptedBWP-InfoList").all fun b => ueInfoBwpFields.all fun f => m.has (resumeEntryOf f b) && ueInfoSame m own [resumeEntryOf f b]) = true
  respected := ueInfoCommonOf [("UL BWP with consistent LBT failures", "bwp 1"), ("locationAndBandwidth of bwp 1", "1099"), ("subcarrierSpacing of bwp 1", "kHz30")] [("attempts with an LBT failure indication", 130)] [("attemptedBWP-InfoList", "bwp 1"), ("locationAndBandwidth of bwp 1", "1099"), ("subcarrierSpacing of bwp 1", "kHz30")] [("numberOfLBT-Failures", 128)]
  broken := ueInfoCommonOf [] [("attempts with an LBT failure indication", 2)] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueInfoCommonLbt.watch : Watch ueInfoCommonLbt where read := rrcDeeds [FiveG.NrIdle.kind (ueInfoSetsCommon [])]

end FiveG.NrRrc
