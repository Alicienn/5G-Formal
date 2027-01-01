import FiveG.F1ap.Elements

/-! F1AP, served cells, their carriers and their slices: the tables of these information elements of 38.473 clause 9.3, where the messages have them, and what their semantics columns, their conditions and their sentences say. Written by a program from the tables; the statements under each table are by hand. How to read a row: `Tables.lean`; a statement: `Statements.lean`; a place: `Elements.lean`. -/
namespace FiveG.F1ap

open FiveG.Ngap (num word raw below group list)

/-! ## 9.3.1.10 Served Cell Information -/

/-- The table of 9.3.1.10. -/
def servedCellInformationIeTable : List Row := [
  must_ "NR CGI" (.elsewhere "38.473 9.3.1.12"),
  must_ "NR PCI" (.integer [(0, 1007)]),
  may_ "5GS TAC" (.elsewhere "38.473 9.3.1.29"),
  may_ "Configured EPS TAC" (.elsewhere "38.473 9.3.1.29a"),
  .list "Served PLMNs" .mandatory none "" none 1 6 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    may_ "TAI Slice Support List" (.elsewhere "38.473 9.3.1.37") (some .ignore),
    may_ "NPN Support Information" (.elsewhere "38.473 9.3.1.156") (some .reject),
    may_ "Extended TAI Slice Support List" (.elsewhere "38.473 9.3.1.165") (some .reject),
    may_ "TAI NSAG Support List" (.elsewhere "38.473 9.3.1.273") (some .ignore)],
  .choice "NR-Mode-Info" .mandatory none [
    .group "FDD" .alternative none [
      .group "FDD Info" .mandatory none [
        must_ "UL FreqInfo" (.elsewhere "38.473 9.3.1.17"),
        must_ "DL FreqInfo" (.elsewhere "38.473 9.3.1.17"),
        must_ "UL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15"),
        must_ "DL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15"),
        may_ "UL Carrier List" (.elsewhere "38.473 9.3.1.137") (some .ignore),
        may_ "DL Carrier List" (.elsewhere "38.473 9.3.1.137") (some .ignore)]],
    .group "TDD" .alternative none [
      .group "TDD Info" .mandatory none [
        must_ "NR FreqInfo" (.elsewhere "38.473 9.3.1.17"),
        must_ "Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15"),
        may_ "Intended TDD DL-UL Configuration" (.elsewhere "38.473 9.3.1.89") (some .ignore),
        may_ "TDD UL-DL Configuration Common NR" (.octets none) (some .ignore),
        may_ "Carrier List" (.elsewhere "38.473 9.3.1.137") (some .ignore),
        .group "Transmission Bandwidth asymmetric" .optional (some .ignore) [
          must_ "UL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15"),
          must_ "DL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15")],
        may_ "SBFD Frequency Configuration" (.octets none) (some .ignore)]],
    .group "NR-U" .alternative (some .ignore) [
      .list "NR-U Channel Info List" .mandatory none "NR-U Channel Info Item" none 1 16 [
        must_ "NR-U Channel ID" (.integer [(1, 16)]),
        must_ "NR-U ARFCN" (.integer [(0, 3279165)]),
        must_ "NR-U Channel Bandwidth" (.words ["10MHz", "20MHz", "40MHz", "60 MHz", "80 MHz", "100MHz"])]]],
  must_ "Measurement Timing Configuration" (.octets none),
  may_ "RANAC" (.elsewhere "38.473 9.3.1.57") (some .ignore),
  .list "Extended Served PLMNs List" .optional (some .ignore) "Extended Served PLMNs Item" none 1 6 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14"),
    may_ "TAI Slice Support List" (.elsewhere "38.473 9.3.1.37"),
    may_ "NPN Support Information" (.elsewhere "38.473 9.3.1.156") (some .reject),
    may_ "Extended TAI Slice Support List" (.elsewhere "38.473 9.3.1.165") (some .reject),
    may_ "TAI NSAG Support List" (.elsewhere "38.473 9.3.1.273") (some .ignore)],
  may_ "Cell Direction" (.elsewhere "38.473 9.3.1.78") (some .ignore),
  .list "Broadcast PLMN Identity Info List" .optional (some .ignore) "" none 1 12 [
    must_ "PLMN Identity List" (.elsewhere "38.473 9.3.1.65"),
    may_ "Extended PLMN Identity List" (.elsewhere "38.473 9.3.1.76"),
    may_ "5GS-TAC" (.octets (some (3, 3))),
    must_ "NR Cell Identity" (.bits 36 36),
    may_ "RANAC" (.elsewhere "38.473 9.3.1.57"),
    may_ "Configured TAC Indication" (.elsewhere "38.473 9.3.1.87a") (some .ignore),
    may_ "NPN Broadcast Information" (.elsewhere "38.473 9.3.1.157") (some .reject)],
  may_ "Cell Type" (.elsewhere "38.473 9.3.1.87") (some .ignore),
  may_ "Configured TAC Indication" (.elsewhere "38.473 9.3.1.87a") (some .ignore),
  may_ "Aggressor gNB Set ID" (.elsewhere "38.473 9.3.1.93") (some .ignore),
  may_ "Victim gNB Set ID" (.elsewhere "38.473 9.3.1.93") (some .ignore),
  may_ "IAB Info IAB-DU" (.elsewhere "38.473 9.3.1.106") (some .ignore),
  may_ "SSB Positions In Burst" (.elsewhere "38.473 9.3.1.138") (some .ignore),
  may_ "NR PRACH Configuration" (.elsewhere "38.473 9.3.1.139") (some .ignore),
  may_ "SFN Offset" (.elsewhere "38.473 9.3.1.208") (some .ignore),
  may_ "NPN Broadcast Information" (.elsewhere "38.473 9.3.1.157") (some .reject),
  .list "Supported MBS FSA ID List" .optional (some .ignore) "" none 1 256 [
    must_ "MBS Frequency Selection Area Identity" (.octets (some (3, 3)))],
  may_ "RedCap Broadcast Information" (.bits 8 8) (some .ignore),
  may_ "eRedCap Broadcast Information" (.bits 8 8) (some .ignore),
  may_ "XR Broadcast Information" (.words ["true"]) (some .ignore),
  may_ "Barring Exemption for Emergency Call Information" (.words ["true"]) (some .ignore),
  may_ "NZP CSI-RS Resources Configuration" (.elsewhere "38.473 9.3.1.356") (some .ignore),
  may_ "SRS Resource Configuration" (.elsewhere "38.473 9.3.1.357") (some .ignore),
  .choice "on-demand SIB1" .optional (some .ignore) [
    .group "Provision" .alternative none [
      must_ "On-demand SIB1 Config" (.octets none)],
    or_ "Stop provision" .parts]]

/-- The IEs of the messages that are this element. -/
def servedCellInformationIePlaces : ElementPlaces := { ends := [["Served Cell Information"]] }

/-- When these IEs of 9.3.1.10 are there. -/
def servedCellInformationIeConditions : List PresenceCondition := [
    { ie := ["Extended Served PLMNs List"], when := (.fact "there are more than 6 Served PLMNs to signal") }]

/-- What these IEs of 9.3.1.10 have in them. -/
def servedCellInformationIeContents : List Content := [
    { ie := ["Measurement Timing Configuration"], held := (.holds ["MeasurementTimingConfiguration"]) },
    { ie := ["TDD", "TDD Info", "TDD UL-DL Configuration Common NR"], held := (.holds ["tdd-UL-DL-ConfigurationCommon"]) },
    { ie := ["TDD", "TDD Info", "SBFD Frequency Configuration"], held := (.holds ["SBFD-Subband-Allocation-r19"]) },
    { ie := ["Provision", "On-demand SIB1 Config"], held := (.holds ["OD-SIB1-Config"]) }]

/-- What the sender says by the element of 9.3.1.10. -/
def servedCellInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the configuration of a cell of the gNB-DU" },
    { ie := ["NR PCI"], written := .any, fact := "this is the physical cell ID of the cell" },
    { ie := ["5GS TAC"], written := .any, fact := "this is the 5GS Tracking Area Code of the cell" },
    { ie := ["Served PLMNs"], written := .any, fact := "SIB1 broadcasts these PLMNs with the NR Cell Identity of the NR CGI" },
    { ie := ["Served PLMNs", "TAI Slice Support List"], written := .any, fact := "these S-NSSAIs are supported, for this PLMN or SNPN" },
    { ie := ["Extended Served PLMNs List", "TAI Slice Support List"], written := .any, fact := "these S-NSSAIs are supported, for this PLMN or SNPN" },
    { ie := ["Served PLMNs", "NPN Support Information"], written := .any, fact := "these NPNs are supported, for this PLMN" },
    { ie := ["Extended Served PLMNs List", "NPN Support Information"], written := .any, fact := "these NPNs are supported, for this PLMN" },
    { ie := ["Served PLMNs", "Extended TAI Slice Support List"], written := .any, fact := "these further S-NSSAIs are supported, for this PLMN or SNPN" },
    { ie := ["Extended Served PLMNs List", "Extended TAI Slice Support List"], written := .any, fact := "these further S-NSSAIs are supported, for this PLMN or SNPN" },
    { ie := ["Served PLMNs", "TAI NSAG Support List"], written := .any, fact := "this NSAG information goes with the slices, for this TAC, PLMN or SNPN" },
    { ie := ["Extended Served PLMNs List", "TAI NSAG Support List"], written := .any, fact := "this NSAG information goes with the slices, for this TAC, PLMN or SNPN" },
    { ie := ["TDD", "TDD Info", "Transmission Bandwidth asymmetric"], written := .any, fact := "the transmission bandwidths of UL and DL are these, and differ" },
    { ie := ["NR-U", "NR-U Channel Info List", "NR-U Channel ID"], written := .any, fact := "it is the number, from 1 on, of the part of the NR-U Channel Bandwidth where one channel access procedure is done, a run of resource blocks in a shared spectrum" },
    { ie := ["NR-U", "NR-U Channel Info List", "NR-U ARFCN"], written := .any, fact := "it is the middle frequency of the NR-U Channel Bandwidth, one of those that TS 38.101-1 allows in 5.4.2.3 for shared spectrum channel access" },
    { ie := ["Broadcast PLMN Identity Info List"], written := .any, fact := "it has all of the PLMN-IdentityInfoList and, if there is one, of the NPN-IdentityInfoList of SIB1, in the order of SIB1; in a cell for NPNs only, nothing of the PLMN-IdentityInfoList" },
    { ie := ["Broadcast PLMN Identity Info List", "PLMN Identity List"], written := .any, fact := "SIB1 broadcasts these PLMN IDs with this NR Cell Identity" },
    { ie := ["Broadcast PLMN Identity Info List", "Configured TAC Indication"], written := .any, fact := "it is about the 5GS-TAC of the same item" },
    { ie := ["Configured TAC Indication"], written := .any, fact := "it is about the 5GS TAC of the cell itself, not about one of the lists" },
    { ie := ["Aggressor gNB Set ID"], written := .any, fact := "this is the aggressor gNB Set ID of the cell" },
    { ie := ["Victim gNB Set ID"], written := .any, fact := "this is the victim gNB Set ID of the cell" },
    { ie := ["Supported MBS FSA ID List"], written := .any, fact := "these are all the MBS Frequency Selection Area Identities that go with the NR CGI" },
    { ie := ["RedCap Broadcast Information"], written := .any, fact := "SIB1 of the cell broadcasts intraFreqReselectionRedCap" },
    { ie := ["RedCap Broadcast Information"], written := (.bit 1 true), fact := "SIB1 lets RedCap UEs with 1 Rx access the cell" },
    { ie := ["RedCap Broadcast Information"], written := (.bit 1 false), fact := "SIB1 lets RedCap UEs with 1 Rx access the cell", so := false },
    { ie := ["RedCap Broadcast Information"], written := (.bit 2 true), fact := "SIB1 lets RedCap UEs with 2 Rx access the cell" },
    { ie := ["RedCap Broadcast Information"], written := (.bit 2 false), fact := "SIB1 lets RedCap UEs with 2 Rx access the cell", so := false },
    { ie := ["RedCap Broadcast Information"], written := (.bit 3 true), fact := "SIB1 lets RedCap UEs in half duplex access the cell" },
    { ie := ["RedCap Broadcast Information"], written := (.bit 3 false), fact := "SIB1 lets RedCap UEs in half duplex access the cell", so := false },
    { ie := ["eRedCap Broadcast Information"], written := .any, fact := "SIB1 of the cell broadcasts intraFreqReselection-eRedCap" },
    { ie := ["eRedCap Broadcast Information"], written := (.bit 1 true), fact := "SIB1 lets eRedCap UEs with 1 Rx access the cell" },
    { ie := ["eRedCap Broadcast Information"], written := (.bit 1 false), fact := "SIB1 lets eRedCap UEs with 1 Rx access the cell", so := false },
    { ie := ["eRedCap Broadcast Information"], written := (.bit 2 true), fact := "SIB1 lets eRedCap UEs with 2 Rx access the cell" },
    { ie := ["eRedCap Broadcast Information"], written := (.bit 2 false), fact := "SIB1 lets eRedCap UEs with 2 Rx access the cell", so := false },
    { ie := ["eRedCap Broadcast Information"], written := (.bit 3 true), fact := "SIB1 lets eRedCap UEs in half duplex access the cell" },
    { ie := ["eRedCap Broadcast Information"], written := (.bit 3 false), fact := "SIB1 lets eRedCap UEs in half duplex access the cell", so := false },
    { ie := ["XR Broadcast Information"], written := .any, fact := "it has the value of cellBarred2RxXR in SIB1 of TS 38.331" },
    { ie := ["Barring Exemption for Emergency Call Information"], written := .any, fact := "it has the value of barringExemptEmergencyCall in SIB1 of TS 38.331" }]

/-- What the receiver does with the element of 9.3.1.10, or with these IEs of it. -/
def servedCellInformationIeDuties : List ReceiverDuty := [
    { ie := ["FDD", "FDD Info", "UL FreqInfo"], deed := "uses the IE", when := (.top (.is "Cell Direction" ["dl-only"])), yes := false },
    { ie := ["FDD", "FDD Info", "UL Transmission Bandwidth"], deed := "uses the IE", when := (.either (.top (.is "Cell Direction" ["dl-only"])) (.has "UL Carrier List")), yes := false },
    { ie := ["FDD", "FDD Info", "DL FreqInfo"], deed := "uses the IE", when := (.top (.is "Cell Direction" ["ul-only"])), yes := false },
    { ie := ["FDD", "FDD Info", "DL Transmission Bandwidth"], deed := "uses the IE", when := (.either (.top (.is "Cell Direction" ["ul-only"])) (.has "DL Carrier List")), yes := false },
    { ie := ["TDD", "TDD Info", "Transmission Bandwidth"], deed := "uses the IE", when := (.either (.has "Transmission Bandwidth asymmetric") (.has "Carrier List")), yes := false },
    { ie := ["Broadcast PLMN Identity Info List", "PLMN Identity List"], deed := "uses the IE", when := (.has "NPN Broadcast Information"), yes := false },
    { ie := ["Broadcast PLMN Identity Info List", "Extended PLMN Identity List"], deed := "uses the IE", when := (.has "NPN Broadcast Information"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def servedCellInformationIeExample : ElementSent "Served Cell Information" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [num "NR CGI" 7, num "NR PCI" 1, raw "5GS TAC" [1, 1, 1], list "Served PLMNs" [[raw "PLMN Identity" [1, 1, 1]]], group "TDD" [group "TDD Info" [num "NR FreqInfo" 7, num "Transmission Bandwidth" 7, group "TDD UL-DL Configuration Common NR" [group "tdd-UL-DL-ConfigurationCommon" []], group "Transmission Bandwidth asymmetric" [num "UL Transmission Bandwidth" 7, num "DL Transmission Bandwidth" 7], group "SBFD Frequency Configuration" [group "SBFD-Subband-Allocation-r19" []]]], group "Measurement Timing Configuration" [group "MeasurementTimingConfiguration" []], list "Extended Served PLMNs List" [[raw "PLMN Identity" [1, 1, 1]]], list "Broadcast PLMN Identity Info List" [[list "PLMN Identity List" [[raw "PLMN Identity" [1, 1, 1]]], list "Extended PLMN Identity List" [[raw "PLMN Identity" [1, 1, 1]]], word "NR Cell Identity" "000000000000000000000000000000000000", num "NPN Broadcast Information" 7]]]
  criticality := [("Served PLMNs > TAI Slice Support List", .ignore), ("Served PLMNs > NPN Support Information", .reject)]
  facts := [
    { what := "there are more than 6 Served PLMNs to signal" },
    { what := "it is about the configuration of a cell of the gNB-DU" },
    { what := "this is the physical cell ID of the cell", ie := ["NR PCI"] },
    { what := "this is the 5GS Tracking Area Code of the cell", ie := ["5GS TAC"] }]

/-! ## 9.3.1.15 Transmission Bandwidth -/

/-- The table of 9.3.1.15. -/
def transmissionBandwidthIeTable : List Row := [
  must_ "NR SCS" (.words ["scs15", "scs30", "scs60", "scs120", "scs480", "scs960"]),
  must_ "NRB" (.words ["nrb11", "nrb18", "nrb24", "nrb25", "nrb31", "nrb32", "nrb38", "nrb51", "nrb52", "nrb65", "nrb66", "nrb78", "nrb79", "nrb93", "nrb106", "nrb107", "nrb121", "nrb132", "nrb133", "nrb135", "nrb160", "nrb162", "nrb189", "nrb216", "nrb217", "nrb245", "nrb264", "nrb270", "nrb273", "nrb33", "nrb62", "nrb124", "nrb148", "nrb248", "nrb44", "nrb58", "nrb92", "nrb119", "nrb188", "nrb242", "nrb15", "nrb35"])]

/-- The IEs of the messages that are this element. -/
def transmissionBandwidthIePlaces : ElementPlaces := { ends := [["SUL Transmission Bandwidth"], ["Served Cell Information", "FDD", "FDD Info", "UL Transmission Bandwidth"], ["Served Cell Information", "FDD", "FDD Info", "DL Transmission Bandwidth"], ["Served Cell Information", "TDD", "TDD Info", "Transmission Bandwidth"], ["Transmission Bandwidth asymmetric", "UL Transmission Bandwidth"], ["Transmission Bandwidth asymmetric", "DL Transmission Bandwidth"], ["IAB-DU Cell Resource Configuration-Mode-Info", "FDD", "FDD Info", "UL Transmission Bandwidth"], ["IAB-DU Cell Resource Configuration-Mode-Info", "FDD", "FDD Info", "DL Transmission Bandwidth"], ["IAB-DU Cell Resource Configuration-Mode-Info", "TDD", "TDD Info", "Transmission Bandwidth"], ["Serving Cells List", "FDD", "FDD Info", "UL Transmission Bandwidth"], ["Serving Cells List", "FDD", "FDD Info", "DL Transmission Bandwidth"], ["Serving Cells List", "TDD", "TDD Info", "Transmission Bandwidth"]] }

/-- What the sender says by the element of 9.3.1.15. -/
def transmissionBandwidthIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the UL or the DL transmission bandwidth" },
    { ie := ["NR SCS"], written := (.word "scs15"), fact := "the subcarrier spacing of TS 38.104 is 15 kHz" },
    { ie := ["NR SCS"], written := (.word "scs30"), fact := "the subcarrier spacing of TS 38.104 is 30 kHz" },
    { ie := ["NR SCS"], written := (.word "scs60"), fact := "the subcarrier spacing of TS 38.104 is 60 kHz" },
    { ie := ["NR SCS"], written := (.word "scs120"), fact := "the subcarrier spacing of TS 38.104 is 120 kHz" },
    { ie := ["NR SCS"], written := (.word "scs480"), fact := "the subcarrier spacing of TS 38.104 is 480 kHz" },
    { ie := ["NR SCS"], written := (.word "scs960"), fact := "the subcarrier spacing of TS 38.104 is 960 kHz" },
    { ie := ["NRB"], written := .any, fact := "the transmission bandwidth is this number of resource blocks, NRB of TS 38.104" }]

/-- An example of this element, with what the sender of the message knows. -/
def transmissionBandwidthIeExample : ElementSent "Transmission Bandwidth" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "NR SCS" "scs15", word "NRB" "nrb11"]
  facts := [
    { what := "this is the UL or the DL transmission bandwidth" },
    { what := "the subcarrier spacing of TS 38.104 is 15 kHz", ie := ["NR SCS"] },
    { what := "the transmission bandwidth is this number of resource blocks, NRB of TS 38.104", ie := ["NRB"] }]

/-! ## 9.3.1.17 NR Frequency Info -/

/-- The table of 9.3.1.17. -/
def nrFrequencyInfoIeTable : List Row := [
  must_ "NR ARFCN" (.integer [(0, 3279165)]),
  may_ "SUL Information" (.elsewhere "38.473 9.3.1.28"),
  .list "Frequency Band List" .mandatory none "Frequency Band Item" none 1 32 [
    must_ "NR Frequency Band" (.integer [(1, 1024)]),
    .list "Supported SUL band List" .mandatory none "" none 0 32 [
      must_ "Supported SUL band Item" (.integer [(1, 1024)])]],
  may_ "Frequency Shift 7p5khz" (.words ["false", "true"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def nrFrequencyInfoIePlaces : ElementPlaces := { ends := [["UL FreqInfo"], ["DL FreqInfo"], ["NR FreqInfo"], ["FDD Info", "UL Frequency Info"], ["DL Frequency Info"], ["NR Frequency Info"]] }

/-- What the sender says by the element of 9.3.1.17. -/
def nrFrequencyInfoIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is the carrier frequency of the cell, for UL or DL in FDD, for both in TDD, or for an SUL carrier" },
    { ie := ["NR ARFCN"], written := .any, fact := "it is the RF reference frequency of TS 38.104 5.4.2.1, and the place of Point A: the lowest subcarrier of common resource block 0 of the carrier" },
    { ie := ["Frequency Band List", "NR Frequency Band"], written := .any, fact := "this is the number of the NR operating band of TS 38.104 5.4.2.3: 1 for n1, 2 for n2, and so on" },
    { ie := ["Frequency Band List", "Supported SUL band List", "Supported SUL band Item"], written := .any, fact := "this is the number of a supplementary NR operating band of TS 38.104 5.4.2.3 that serves for SUL duplex mode as TS 38.101-1 has it: 80 for n80, 81 for n81, and so on" },
    { ie := ["Frequency Shift 7p5khz"], written := (.word "false"), fact := "the shift in the calculation of the shifted reference frequency is 0 kHz" },
    { ie := ["Frequency Shift 7p5khz"], written := (.word "true"), fact := "the shift in the calculation of the shifted reference frequency is 7.5 kHz" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrFrequencyInfoIeExample : ElementSent "NR Frequency Info" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "NR ARFCN" 1, list "Frequency Band List" [[num "NR Frequency Band" 1, list "Supported SUL band List" [[num "Supported SUL band Item" 1]]]]]
  criticality := [("Frequency Shift 7p5khz", .ignore)]
  facts := [
    { what := "this is the carrier frequency of the cell, for UL or DL in FDD, for both in TDD, or for an SUL carrier" },
    { what := "it is the RF reference frequency of TS 38.104 5.4.2.1, and the place of Point A: the lowest subcarrier of common resource block 0 of the carrier", ie := ["NR ARFCN"] },
    { what := "this is the number of the NR operating band of TS 38.104 5.4.2.3: 1 for n1, 2 for n2, and so on", ie := ["Frequency Band List", "NR Frequency Band"], place := [1] }]

/-! ## 9.3.1.28 SUL Information -/

/-- The table of 9.3.1.28. -/
def sulInformationIeTable : List Row := [
  must_ "SUL ARFCN" (.integer [(0, 3279165)]),
  must_ "SUL Transmission Bandwidth" (.elsewhere "38.473 9.3.1.15"),
  may_ "Carrier List" (.elsewhere "38.473 9.3.1.137") (some .ignore),
  may_ "Frequency Shift 7p5khz" (.words ["false", "true"]) (some .ignore)]

/-- The IEs of the messages that are this element. -/
def sulInformationIePlaces : ElementPlaces := { ends := [["SUL Information"]] }

/-- What the sender says by the element of 9.3.1.28. -/
def sulInformationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is about the SUL carrier" },
    { ie := ["SUL ARFCN"], written := .any, fact := "it is the RF reference frequency of TS 38.104 5.4.2.1, and the place of Point A: the lowest subcarrier of common resource block 0 of the SUL carrier" },
    { ie := ["Frequency Shift 7p5khz"], written := (.word "false"), fact := "the shift in the calculation of the shifted reference frequency is 0 kHz" },
    { ie := ["Frequency Shift 7p5khz"], written := (.word "true"), fact := "the shift in the calculation of the shifted reference frequency is 7.5 kHz" }]

/-- What the receiver does with the element of 9.3.1.28, or with these IEs of it. -/
def sulInformationIeDuties : List ReceiverDuty := [
    { ie := ["SUL Transmission Bandwidth"], deed := "uses the IE", when := (.has "Carrier List"), yes := false }]

/-- An example of this element, with what the sender of the message knows. -/
def sulInformationIeExample : ElementSent "SUL Information" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "SUL ARFCN" 1, num "SUL Transmission Bandwidth" 7, list "Carrier List" [[word "NR SCS" "scs15", num "Offset to Carrier" 1, num "Carrier Bandwidth" 1]], word "Frequency Shift 7p5khz" "false"]
  criticality := [("Carrier List", .ignore), ("Frequency Shift 7p5khz", .ignore)]
  facts := [
    { what := "it is about the SUL carrier" },
    { what := "it is the RF reference frequency of TS 38.104 5.4.2.1, and the place of Point A: the lowest subcarrier of common resource block 0 of the SUL carrier", ie := ["SUL ARFCN"] },
    { what := "the shift in the calculation of the shifted reference frequency is 0 kHz", ie := ["Frequency Shift 7p5khz"] }]

/-! ## 9.3.1.33 Cell UL Configured -/

/-- The table of 9.3.1.33. The element is this row: the message writes it once, under its own name for it. -/
def cellUlConfiguredIeTable : List Row := [
  must_ "Cell UL Configured" (.words ["none", "UL", "SUL", "UL and SUL"])]

/-- The IEs of the messages that are this element. -/
def cellUlConfiguredIePlaces : ElementPlaces := { ends := [["SpCell UL Configured"], ["SCell UL Configured"]], shape := .single "Cell UL Configured" }

/-- What the sender says by the element of 9.3.1.33. -/
def cellUlConfiguredIeMeanings : List MessageMeaning := [
    { ie := ["Cell UL Configured"], written := .any, fact := "this is the uplink that the gNB-CU asks the gNB-DU to configure for this UE in this cell: none, UL, SUL or both" }]

/-- An example of this element, with what the sender of the message knows. -/
def cellUlConfiguredIeExample : ElementSent "Cell UL Configured" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "Cell UL Configured" "none"]
  facts := [
    { what := "this is the uplink that the gNB-CU asks the gNB-DU to configure for this UE in this cell: none, UL, SUL or both", ie := ["Cell UL Configured"] }]

/-! ## 9.3.1.37 Slice Support List -/

/-- The table of 9.3.1.37. The element is this row: the message writes it once, under its own name for it. -/
def sliceSupportListIeTable : List Row := [
  .list "Slice Support Item IEs" .mandatory none "" none 1 1024 [
    must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38")]]

/-- The IEs of the messages that are this element. -/
def sliceSupportListIePlaces : ElementPlaces := { ends := [["TAI Slice Support List"]], shape := .listed "Slice Support Item IEs" }

/-- What the sender says by the element of 9.3.1.37. -/
def sliceSupportListIeMeanings : List MessageMeaning := [
    { ie := ["Slice Support Item IEs"], written := .any, fact := "these slices are supported" }]

/-- An example of this element, with what the sender of the message knows. -/
def sliceSupportListIeExample : ElementSent "Slice Support List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Slice Support Item IEs" [[num "S-NSSAI" 7]]]
  facts := [
    { what := "these slices are supported", ie := ["Slice Support Item IEs"] }]

/-! ## 9.3.1.38 S-NSSAI -/

/-- The table of 9.3.1.38. -/
def sNssaiIeTable : List Row := [
  must_ "SST" (.octets (some (1, 1))),
  may_ "SD" (.octets (some (3, 3)))]

/-- The IEs of the messages that are this element. -/
def sNssaiIePlaces : ElementPlaces := { ends := [["S-NSSAI"]] }

/-- What the sender says by the element of 9.3.1.38. -/
def sNssaiIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "this is an S-NSSAI of TS 23.003" }]

/-- An example of this element, with what the sender of the message knows. -/
def sNssaiIeExample : ElementSent "S-NSSAI" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [raw "SST" [1]]
  facts := [
    { what := "this is an S-NSSAI of TS 23.003" }]

/-! ## 9.3.1.65 Available PLMN List -/

/-- The table of 9.3.1.65. The element is this row: the message writes it once, under its own name for it. -/
def availablePlmnListIeTable : List Row := [
  .list "Available PLMN Item IEs" .mandatory none "" none 1 6 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14")]]

/-- The IEs of the messages that are this element. -/
def availablePlmnListIePlaces : ElementPlaces := { ends := [["PLMN Identity List"], ["Available PLMN List"]], shape := .listed "Available PLMN Item IEs" }

/-- What the sender says by the element of 9.3.1.65. -/
def availablePlmnListIeMeanings : List MessageMeaning := [
    { ie := ["Available PLMN Item IEs"], written := .any, fact := "these PLMNs are available" }]

/-- An example of this element, with what the sender of the message knows. -/
def availablePlmnListIeExample : ElementSent "Available PLMN List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Available PLMN Item IEs" [[raw "PLMN Identity" [1, 1, 1]]]]
  facts := [
    { what := "these PLMNs are available", ie := ["Available PLMN Item IEs"] }]

/-! ## 9.3.1.68 Service Status -/

/-- The table of 9.3.1.68. -/
def serviceStatusIeTable : List Row := [
  must_ "Service State" (.words ["In-Service", "Out-Of-Service"]),
  may_ "Switching Off Ongoing" (.words ["True"])]

/-- The IEs of the messages that are this element. -/
def serviceStatusIePlaces : ElementPlaces := { ends := [["Service Status"]] }

/-- What the sender says by the element of 9.3.1.68. -/
def serviceStatusIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB-DU tells the service status of a cell" },
    { ie := ["Service State"], written := .any, fact := "this is the service state of the cell, as TS 38.401 defines it" },
    { ie := ["Switching Off Ongoing"], written := .any, fact := "the gNB-DU will delete the cell after some time, with a new gNB-DU Configuration Update" }]

/-- An example of this element, with what the sender of the message knows. -/
def serviceStatusIeExample : ElementSent "Service Status" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Service State" "In-Service", word "Switching Off Ongoing" "True"]
  facts := [
    { what := "the gNB-DU tells the service status of a cell" },
    { what := "this is the service state of the cell, as TS 38.401 defines it", ie := ["Service State"] },
    { what := "the gNB-DU will delete the cell after some time, with a new gNB-DU Configuration Update", ie := ["Switching Off Ongoing"] }]

/-! ## 9.3.1.76 Extended Available PLMN List -/

/-- The table of 9.3.1.76. The element is this row: the message writes it once, under its own name for it. -/
def extendedAvailablePlmnListIeTable : List Row := [
  .list "Extended Available PLMN Item IEs" .mandatory none "" none 1 6 [
    must_ "PLMN Identity" (.elsewhere "38.473 9.3.1.14")]]

/-- The IEs of the messages that are this element. -/
def extendedAvailablePlmnListIePlaces : ElementPlaces := { ends := [["Extended PLMN Identity List"], ["Extended Available PLMN List"]], shape := .listed "Extended Available PLMN Item IEs" }

/-- What the sender says by the element of 9.3.1.76. -/
def extendedAvailablePlmnListIeMeanings : List MessageMeaning := [
    { ie := ["Extended Available PLMN Item IEs"], written := .any, fact := "these PLMNs are available" }]

/-- An example of this element, with what the sender of the message knows. -/
def extendedAvailablePlmnListIeExample : ElementSent "Extended Available PLMN List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "Extended Available PLMN Item IEs" [[raw "PLMN Identity" [1, 1, 1]]]]
  facts := [
    { what := "these PLMNs are available", ie := ["Extended Available PLMN Item IEs"] }]

/-! ## 9.3.1.78 Cell Direction -/

/-- The table of 9.3.1.78. The element is this row: the message writes it once, under its own name for it. -/
def cellDirectionIeTable : List Row := [
  must_ "Cell Direction" (.words ["dl-only", "ul-only"])]

/-- The IEs of the messages that are this element. -/
def cellDirectionIePlaces : ElementPlaces := { ends := [["Cell Direction"]], shape := .single "Cell Direction" }

/-- What the sender says by the element of 9.3.1.78. -/
def cellDirectionIeMeanings : List MessageMeaning := [
    { ie := ["Cell Direction"], written := (.word "dl-only"), fact := "the cell is DL only" },
    { ie := ["Cell Direction"], written := (.word "ul-only"), fact := "the cell is UL only" },
    { ie := ["Cell Direction"], written := .nothing, fact := "the cell has both directions" }]

/-- An example of this element, with what the sender of the message knows. -/
def cellDirectionIeExample : ElementSent "Cell Direction" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Cell Direction" "dl-only"]
  facts := [
    { what := "the cell is DL only", ie := ["Cell Direction"] }]

/-! ## 9.3.1.87 Cell Type -/

/-- The table of 9.3.1.87. The element is this row: the message writes it once, under its own name for it. -/
def cellTypeIeTable : List Row := [
  must_ "Cell Size" (.words ["verysmall", "small", "medium", "large"])]

/-- The IEs of the messages that are this element. -/
def cellTypeIePlaces : ElementPlaces := { ends := [["Cell Type"]], shape := .single "Cell Size" }

/-- What the sender says by the element of 9.3.1.87. -/
def cellTypeIeMeanings : List MessageMeaning := [
    { ie := ["Cell Size"], written := .any, fact := "it tells how large the coverage area of the cell is" }]

/-- An example of this element, with what the sender of the message knows. -/
def cellTypeIeExample : ElementSent "Cell Type" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [word "Cell Size" "verysmall"]
  facts := [
    { what := "it tells how large the coverage area of the cell is", ie := ["Cell Size"] }]

/-! ## 9.3.1.89 Intended TDD DL-UL Configuration -/

/-- The table of 9.3.1.89. -/
def intendedTddDlUlConfigurationIeTable : List Row := [
  must_ "NR SCS" (.words ["scs15", "scs30", "scs60", "scs120", "scs 480", "scs960"]),
  must_ "NR Cyclic Prefix" (.words ["Normal", "Extended"]),
  must_ "NR DL-UL Transmission Periodicity" (.words ["ms0p5", "ms0p625", "ms1", "ms1p25", "ms2", "ms2p5", "ms3", "ms4", "ms5", "ms10", "ms20", "ms40", "ms60", "ms80", "ms100", "ms120", "ms140", "ms160"]),
  .list "Slot Configuration List" .mandatory none "Slot Configuration List Item" none 1 5120 [
    must_ "Slot Index" (.integer [(0, 5119)]),
    .choice "Symbol Allocation in Slot" .mandatory none [
      or_ "All DL" .parts,
      or_ "All UL" .parts,
      .group "Both DL and UL" .alternative none [
        must_ "Number of DL Symbols" (.integer [(0, 13)]),
        must_ "Number of UL Symbols" (.integer [(0, 13)]),
        may_ "Permutation" (.words ["DFU", "UFD"]) (some .ignore)]]]]

/-- The IEs of the messages that are this element. -/
def intendedTddDlUlConfigurationIePlaces : ElementPlaces := { ends := [["Intended TDD DL-UL Configuration"]] }

/-- What these IEs of 9.3.1.89 have in them. -/
def intendedTddDlUlConfigurationIeContents : List Content := [
    { ie := ["Slot Configuration List", "Both DL and UL", "Number of DL Symbols"], held := (.noneOf [.number 12, .number 13]), when := (.top (.is "NR Cyclic Prefix" ["Extended"])) },
    { ie := ["Slot Configuration List", "Both DL and UL", "Number of UL Symbols"], held := (.noneOf [.number 12, .number 13]), when := (.top (.is "NR Cyclic Prefix" ["Extended"])) }]

/-- What the sender says by the element of 9.3.1.89. -/
def intendedTddDlUlConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "the gNB that receives it needs to take it into account, when it operates its own cells, to mitigate cross-link interference, to coordinate the power for NR-DC, or both" },
    { ie := ["NR SCS"], written := (.word "scs15"), fact := "the subcarrier spacing of TS 38.104 is 15 kHz" },
    { ie := ["NR SCS"], written := (.word "scs30"), fact := "the subcarrier spacing of TS 38.104 is 30 kHz" },
    { ie := ["NR SCS"], written := (.word "scs60"), fact := "the subcarrier spacing of TS 38.104 is 60 kHz" },
    { ie := ["NR SCS"], written := (.word "scs120"), fact := "the subcarrier spacing of TS 38.104 is 120 kHz" },
    { ie := ["NR SCS"], written := (.word "scs 480"), fact := "the subcarrier spacing of TS 38.104 is 480 kHz" },
    { ie := ["NR SCS"], written := (.word "scs960"), fact := "the subcarrier spacing of TS 38.104 is 960 kHz" },
    { ie := ["NR Cyclic Prefix"], written := .any, fact := "it sets the number of symbols in a slot" },
    { ie := ["NR DL-UL Transmission Periodicity"], written := .any, fact := "the period is the number in it in ms, with p for the decimal point" },
    { ie := ["Slot Configuration List", "All DL"], written := .any, fact := "all the symbols of the slot are DL symbols" },
    { ie := ["Slot Configuration List", "All UL"], written := .any, fact := "all the symbols of the slot are UL symbols" },
    { ie := ["Slot Configuration List", "Both DL and UL", "Number of DL Symbols"], written := .any, fact := "the slot with this Slot Index has this many DL symbols in a row, in the place that the Permutation gives" },
    { ie := ["Slot Configuration List", "Both DL and UL", "Number of UL Symbols"], written := .any, fact := "the slot with this Slot Index has this many UL symbols in a row, in the place that the Permutation gives" },
    { ie := ["Slot Configuration List", "Both DL and UL", "Permutation"], written := .nothing, fact := "the permutation is DFU" }]

/-- An example of this element, with what the sender of the message knows. -/
def intendedTddDlUlConfigurationIeExample : ElementSent "Intended TDD DL-UL Configuration" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "NR SCS" "scs15", word "NR Cyclic Prefix" "Extended", word "NR DL-UL Transmission Periodicity" "ms0p5", list "Slot Configuration List" [[num "Slot Index" 1, group "Both DL and UL" [num "Number of DL Symbols" 1, num "Number of UL Symbols" 1]]]]
  criticality := [("Slot Configuration List > Both DL and UL > Permutation", .ignore)]
  facts := [
    { what := "the gNB that receives it needs to take it into account, when it operates its own cells, to mitigate cross-link interference, to coordinate the power for NR-DC, or both" },
    { what := "the subcarrier spacing of TS 38.104 is 15 kHz", ie := ["NR SCS"] },
    { what := "it sets the number of symbols in a slot", ie := ["NR Cyclic Prefix"] }]

/-! ## 9.3.1.137 NR Carrier List -/

/-- The table of 9.3.1.137. The element is this row: the message writes it once, under its own name for it. Where the table and the ASN.1 differ, 9.4 decides, as 9.1 says: see 38.473/30 in problems.json. -/
def nrCarrierListIeTable : List Row := [
  .list "NR Carrier Item" .mandatory none "" none 1 5 [
    must_ "NR SCS" (.words ["scs15", "scs30", "scs60", "scs120", "scs480", "scs960"]),
    must_ "Offset to Carrier" (.integer [(0, 2199)]),
    must_ "Carrier Bandwidth" (.integer [(0, 275)])]]

/-- The IEs of the messages that are this element. -/
def nrCarrierListIePlaces : ElementPlaces := { ends := [["Carrier List"], ["UL Carrier List"], ["DL Carrier List"]], shape := .listed "NR Carrier Item" }

/-- What the sender says by the element of 9.3.1.137. -/
def nrCarrierListIeMeanings : List MessageMeaning := [
    { ie := ["NR Carrier Item"], written := .any, fact := "these are the carriers of the NR cell for its subcarrier spacings, for TDD, DL, UL or SUL" },
    { ie := ["NR Carrier Item", "NR SCS"], written := .any, fact := "this is the subcarrier spacing of the carrier" },
    { ie := ["NR Carrier Item", "Offset to Carrier"], written := .any, fact := "it is the offset between Point A, the lowest subcarrier of common RB 0, and the lowest usable subcarrier of the carrier, in PRBs of its own subcarrier spacing" },
    { ie := ["NR Carrier Item", "Carrier Bandwidth"], written := .any, fact := "it is the width of the carrier, in PRBs of its own subcarrier spacing; for band n100 and certain GSCN values of TS 38.104, less than the greatest transmission bandwidth configuration is used" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrCarrierListIeExample : ElementSent "NR Carrier List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "NR Carrier Item" [[word "NR SCS" "scs15", num "Offset to Carrier" 1, num "Carrier Bandwidth" 1]]]
  facts := [
    { what := "these are the carriers of the NR cell for its subcarrier spacings, for TDD, DL, UL or SUL", ie := ["NR Carrier Item"] },
    { what := "this is the subcarrier spacing of the carrier", ie := ["NR Carrier Item", "NR SCS"], place := [1] },
    { what := "it is the offset between Point A, the lowest subcarrier of common RB 0, and the lowest usable subcarrier of the carrier, in PRBs of its own subcarrier spacing", ie := ["NR Carrier Item", "Offset to Carrier"], place := [1] }]

/-! ## 9.3.1.138 SSB Positions In Burst -/

/-- The table of 9.3.1.138. -/
def ssbPositionsInBurstIeTable : List Row := [
  .choice "ssb-PositionsInBurst" .mandatory none [
    or_ "ShortBitmap" (.bits 4 4),
    or_ "MediumBitmap" (.bits 8 8),
    or_ "LongBitmap" (.bits 64 64)]]

/-- The IEs of the messages that are this element. -/
def ssbPositionsInBurstIePlaces : ElementPlaces := { ends := [["SSB Positions In Burst"], ["SSB Positions in Burst"]] }

/-- What the sender says by the element of 9.3.1.138. -/
def ssbPositionsInBurstIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it tells when in a half frame the SS/PBCH blocks are sent, as TS 38.213 4.1 has it" },
    { ie := ["ShortBitmap"], written := .any, fact := "the first bit is for SS/PBCH block 0, the second for block 1, and so on; the block is sent if its bit is 1, and not sent if it is 0" },
    { ie := ["MediumBitmap"], written := .any, fact := "the first bit is for SS/PBCH block 0, the second for block 1, and so on; the block is sent if its bit is 1, and not sent if it is 0" },
    { ie := ["LongBitmap"], written := .any, fact := "the first bit is for SS/PBCH block 0, the second for block 1, and so on; the block is sent if its bit is 1, and not sent if it is 0" }]

/-- An example of this element, with what the sender of the message knows. -/
def ssbPositionsInBurstIeExample : ElementSent "SSB Positions In Burst" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [word "ShortBitmap" "0000"]
  facts := [
    { what := "it tells when in a half frame the SS/PBCH blocks are sent, as TS 38.213 4.1 has it" },
    { what := "the first bit is for SS/PBCH block 0, the second for block 1, and so on; the block is sent if its bit is 1, and not sent if it is 0", ie := ["ShortBitmap"] }]

/-! ## 9.3.1.139 NR PRACH Configuration -/

/-- The table of 9.3.1.139. -/
def nrPrachConfigurationIeTable : List Row := [
  may_ "UL PRACH Configuration" (.elsewhere "38.473 9.3.1.140"),
  may_ "SUL PRACH Configuration" (.elsewhere "38.473 9.3.1.140")]

/-- The IEs of the messages that are this element. -/
def nrPrachConfigurationIePlaces : ElementPlaces := { ends := [["NR PRACH Configuration"], ["NR Cell PRACH Configuration"]] }

/-- What the sender says by the element of 9.3.1.139. -/
def nrPrachConfigurationIeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "these are the PRACH resources of an NR cell" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrPrachConfigurationIeExample : ElementSent "NR PRACH Configuration" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "UL PRACH Configuration" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L839" [group "L839 Info" [num "Root Sequence Index" 1, word "Restricted Set Config" "unrestrictedSet"]], num "Zero Correlation Zone Config" 1]]]
  facts := [
    { what := "these are the PRACH resources of an NR cell" }]

/-! ## 9.3.1.140 NR PRACH Configuration List -/

/-- The table of 9.3.1.140. The element is this row: the message writes it once, under its own name for it. -/
def nrPrachConfigurationListIeTable : List Row := [
  .list "NR PRACH Configuration Item" .mandatory none "" none 0 16 [
    must_ "NR SCS" (.words ["scs15", "scs30", "scs60", "scs120", "scs 480", "scs960"]),
    must_ "PRACH Frequency Start from Carrier" (.integer [(0, 274)]),
    must_ "PRACH-FDM" (.words ["one", "two", "four", "eight"]),
    must_ "PRACH Configuration Index" (.integer [(0, 262)]),
    must_ "SSB per RACH Occasion" (.words ["oneEighth", "oneFourth", "oneHalf", "one", "two", "four", "eight", "sixteen"]),
    .choice "FreqDomainLength" .mandatory none [
      .group "L839" .alternative none [
        .group "L839 Info" .mandatory none [
          must_ "Root Sequence Index" (.integer [(0, 837)]),
          must_ "Restricted Set Config" (.words ["unrestrictedSet", "restrictedSetTypeA", "restrictedSetTypeB"])]],
      .group "L139" .alternative none [
        .group "L139 Info" .mandatory none [
          must_ "PRACH SCS" (.words ["scs15", "scs30", "scs60", "scs120", "scs480", "scs960"]),
          may_ "Root Sequence Index" (.integer [(0, 137)])]],
      .group "L571" .alternative (some .reject) [
        .group "L571 Info" .mandatory none [
          must_ "PRACH SCS for L571" (.words ["scs30", "scs120", "scs480"]),
          must_ "Root Sequence Index" (.integer [(0, 569)])]],
      .group "L1151" .alternative (some .reject) [
        .group "L1151 Info" .mandatory none [
          must_ "PRACH SCS for L1151" (.words ["scs15", "scs120"]),
          must_ "Root Sequence Index" (.integer [(0, 1149)])]]],
    must_ "Zero Correlation Zone Config" (.integer [(0, 15)]),
    may_ "SBFD Across Symbol Type" (.words ["true", "false"]) (some .reject)]]

/-- The IEs of the messages that are this element. -/
def nrPrachConfigurationListIePlaces : ElementPlaces := { ends := [["UL PRACH Configuration"], ["SUL PRACH Configuration"]], shape := .listed "NR PRACH Configuration Item" }

/-- IEs of 9.3.1.140 that are there when something is so; the clause says nothing of the other cases. -/
def nrPrachConfigurationListIeCalled : List PresenceCondition := [
    { ie := ["NR PRACH Configuration Item", "L139"], when := (.fact "the PRACH resources are reserved for BFR or for an SI request with MSG1") }]

/-- What the sender says by the element of 9.3.1.140. -/
def nrPrachConfigurationListIeMeanings : List MessageMeaning := [
    { ie := ["NR PRACH Configuration Item"], written := .any, fact := "these PRACH resources are used or reserved in the UL or the SUL carriers of the NR cell; without an item, all the NR PRACH configuration items of this UL or SUL are released" },
    { ie := ["NR PRACH Configuration Item", "NR SCS"], written := .any, fact := "this is the subcarrier spacing of the carrier that the item is about" },
    { ie := ["NR PRACH Configuration Item", "NR SCS"], written := (.word "scs15"), fact := "the subcarrier spacing of TS 38.104 is 15 kHz" },
    { ie := ["NR PRACH Configuration Item", "NR SCS"], written := (.word "scs30"), fact := "the subcarrier spacing of TS 38.104 is 30 kHz" },
    { ie := ["NR PRACH Configuration Item", "NR SCS"], written := (.word "scs60"), fact := "the subcarrier spacing of TS 38.104 is 60 kHz" },
    { ie := ["NR PRACH Configuration Item", "NR SCS"], written := (.word "scs120"), fact := "the subcarrier spacing of TS 38.104 is 120 kHz" },
    { ie := ["NR PRACH Configuration Item", "NR SCS"], written := (.word "scs 480"), fact := "the subcarrier spacing of TS 38.104 is 480 kHz" },
    { ie := ["NR PRACH Configuration Item", "NR SCS"], written := (.word "scs960"), fact := "the subcarrier spacing of TS 38.104 is 960 kHz" },
    { ie := ["NR PRACH Configuration Item", "PRACH Frequency Start from Carrier"], written := .any, fact := "it is the lowest resource block, counted from the start of the carrier, that can take MSG1 or the preamble of MSGA" },
    { ie := ["NR PRACH Configuration Item", "PRACH-FDM"], written := .any, fact := "it is the M of TS 38.211 6.3.3.2" },
    { ie := ["NR PRACH Configuration Item", "SSB per RACH Occasion"], written := (.word "oneEighth"), fact := "one SSB goes with 8 RACH occasions" },
    { ie := ["NR PRACH Configuration Item", "SSB per RACH Occasion"], written := (.word "oneFourth"), fact := "one SSB goes with 4 RACH occasions" },
    { ie := ["NR PRACH Configuration Item", "SSB per RACH Occasion"], written := (.word "oneHalf"), fact := "one SSB goes with 2 RACH occasions" },
    { ie := ["NR PRACH Configuration Item", "SSB per RACH Occasion"], written := (.word "one"), fact := "one SSB goes with one RACH occasion" },
    { ie := ["NR PRACH Configuration Item", "SSB per RACH Occasion"], written := (.word "two"), fact := "2 SSBs go with one RACH occasion" },
    { ie := ["NR PRACH Configuration Item", "SSB per RACH Occasion"], written := (.word "four"), fact := "4 SSBs go with one RACH occasion" },
    { ie := ["NR PRACH Configuration Item", "SSB per RACH Occasion"], written := (.word "eight"), fact := "8 SSBs go with one RACH occasion" },
    { ie := ["NR PRACH Configuration Item", "SSB per RACH Occasion"], written := (.word "sixteen"), fact := "16 SSBs go with one RACH occasion" },
    { ie := ["NR PRACH Configuration Item", "L139", "L139 Info", "PRACH SCS"], written := .any, fact := "this is the subcarrier spacing of the PRACH" },
    { ie := ["NR PRACH Configuration Item", "L571", "L571 Info", "PRACH SCS for L571"], written := .any, fact := "this is the subcarrier spacing of the PRACH" },
    { ie := ["NR PRACH Configuration Item", "L1151", "L1151 Info", "PRACH SCS for L1151"], written := .any, fact := "this is the subcarrier spacing of the PRACH" },
    { ie := ["NR PRACH Configuration Item", "SBFD Across Symbol Type"], written := .any, fact := "the RACH configuration is for SBFD dual configuration" },
    { ie := ["NR PRACH Configuration Item", "SBFD Across Symbol Type"], written := (.word "true"), fact := "SBFD across symbol types is enabled" },
    { ie := ["NR PRACH Configuration Item", "SBFD Across Symbol Type"], written := (.word "false"), fact := "SBFD across symbol types is enabled", so := false }]

/-- What may be so of these IEs of 9.3.1.140. -/
def nrPrachConfigurationListIeOptions : List MessageMeaning := [
    { ie := ["NR PRACH Configuration Item", "NR SCS"], written := .any, fact := "it is another subcarrier spacing than that of the PRACH" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrPrachConfigurationListIeExample : ElementSent "NR PRACH Configuration List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "NR PRACH Configuration Item" [[word "NR SCS" "scs15", num "PRACH Frequency Start from Carrier" 1, word "PRACH-FDM" "one", num "PRACH Configuration Index" 1, word "SSB per RACH Occasion" "oneEighth", group "L139" [group "L139 Info" [word "PRACH SCS" "scs15"]], num "Zero Correlation Zone Config" 1]]]
  criticality := [("NR PRACH Configuration Item > L571", .reject), ("NR PRACH Configuration Item > L1151", .reject)]
  facts := [
    { what := "the PRACH resources are reserved for BFR or for an SI request with MSG1" },
    { what := "these PRACH resources are used or reserved in the UL or the SUL carriers of the NR cell; without an item, all the NR PRACH configuration items of this UL or SUL are released", ie := ["NR PRACH Configuration Item"] },
    { what := "this is the subcarrier spacing of the carrier that the item is about", ie := ["NR PRACH Configuration Item", "NR SCS"], place := [1] },
    { what := "the subcarrier spacing of TS 38.104 is 15 kHz", ie := ["NR PRACH Configuration Item", "NR SCS"], place := [1] },
    { what := "it is another subcarrier spacing than that of the PRACH", ie := ["NR PRACH Configuration Item", "NR SCS"], place := [1] }]

/-! ## 9.3.1.165 Extended Slice Support List -/

/-- The table of 9.3.1.165. The element is this row: the message writes it once, under its own name for it. -/
def extendedSliceSupportListIeTable : List Row := [
  .list "Slice Support Item IEs" .mandatory none "" none 1 65535 [
    must_ "S-NSSAI" (.elsewhere "38.473 9.3.1.38")]]

/-- The IEs of the messages that are this element. -/
def extendedSliceSupportListIePlaces : ElementPlaces := { ends := [["Extended TAI Slice Support List"], ["NSAG Slice Support List"]], shape := .listed "Slice Support Item IEs" }

/-- What the sender says by the element of 9.3.1.165.
Differs: FiveG.F1ap.sliceSupportListIeMeanings, of other clauses: a clause has its own, so that a correction of one leaves the readings of the others -/
def extendedSliceSupportListIeMeanings : List MessageMeaning := [
    { ie := ["Slice Support Item IEs"], written := .any, fact := "these slices are supported" }]

/-- An example of this element, with what the sender of the message knows. -/
def extendedSliceSupportListIeExample : ElementSent "Extended Slice Support List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "Slice Support Item IEs" [[num "S-NSSAI" 7]]]
  facts := [
    { what := "these slices are supported", ie := ["Slice Support Item IEs"] }]

/-! ## 9.3.1.216 NR Mode Info Rel16 -/

/-- The table of 9.3.1.216. -/
def nrModeInfoRel16IeTable : List Row := [
  .choice "NR-Mode-Info-Rel16" .mandatory none [
    .group "FDD" .alternative none [
      .group "FDD Info Rel16" .mandatory none [
        may_ "UL Frequency Info" (.elsewhere "38.473 9.3.1.217"),
        may_ "SUL Frequency Info" (.elsewhere "38.473 9.3.1.217")]],
    .group "TDD" .alternative none [
      .group "TDD Info Rel16" .mandatory none [
        may_ "TDD Frequency Info" (.elsewhere "38.473 9.3.1.217"),
        may_ "SUL Frequency Info" (.elsewhere "38.473 9.3.1.217"),
        may_ "TDD DL-UL Configuration Common NR" (.octets none)]]]]

/-- The IEs of the messages that are this element. -/
def nrModeInfoRel16IePlaces : ElementPlaces := { ends := [["NR Mode Info Rel16"]] }

/-- What these IEs of 9.3.1.216 have in them. -/
def nrModeInfoRel16IeContents : List Content := [
    { ie := ["TDD", "TDD Info Rel16", "TDD DL-UL Configuration Common NR"], held := (.holds ["tdd-UL-DL-ConfigurationCommon"]) }]

/-- What the sender says by the element of 9.3.1.216. -/
def nrModeInfoRel16IeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is what is coded differently for FDD and for TDD about an NR cell" }]

/-- An example of this element, with what the sender of the message knows. -/
def nrModeInfoRel16IeExample : ElementSent "NR Mode Info Rel16" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [group "TDD" [group "TDD Info Rel16" [group "TDD DL-UL Configuration Common NR" [group "tdd-UL-DL-ConfigurationCommon" []]]]]
  facts := [
    { what := "it is what is coded differently for FDD and for TDD about an NR cell" }]

/-! ## 9.3.1.217 Frequency Info Rel16 -/

/-- The table of 9.3.1.217. -/
def frequencyInfoRel16IeTable : List Row := [
  may_ "NR ARFCN" (.integer [(0, 3279165)]),
  may_ "Frequency Shift 7p5khz" (.words ["false", "true"]),
  may_ "Carrier List" (.elsewhere "38.473 9.3.1.137")]

/-- The IEs of the messages that are this element. -/
def frequencyInfoRel16IePlaces : ElementPlaces := { ends := [["FDD Info Rel16", "UL Frequency Info"], ["SUL Frequency Info"], ["TDD Frequency Info"]] }

/-- What the sender says by the element of 9.3.1.217. -/
def frequencyInfoRel16IeMeanings : List MessageMeaning := [
    { ie := [], written := .whole, fact := "it is what is coded apart for FDD NDL, FDD NUL, TDD NDL and NUL together, and SUL about an NR cell" },
    { ie := ["NR ARFCN"], written := .any, fact := "it is the RF reference frequency of TS 38.104 5.4.2.1: the absolute frequency of common RB 0 of the carrier, whose lowest subcarrier is also called Point A" },
    { ie := ["Frequency Shift 7p5khz"], written := (.word "false"), fact := "the shift in the computation of the shifted reference frequency of TS 38.104 5.4.2.1 is 0 kHz" },
    { ie := ["Frequency Shift 7p5khz"], written := (.word "true"), fact := "the shift in the computation of the shifted reference frequency of TS 38.104 5.4.2.1 is 7.5 kHz" }]

/-- An example of this element, with what the sender of the message knows. -/
def frequencyInfoRel16IeExample : ElementSent "Frequency Info Rel16" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [num "NR ARFCN" 1, word "Frequency Shift 7p5khz" "false"]
  facts := [
    { what := "it is what is coded apart for FDD NDL, FDD NUL, TDD NDL and NUL together, and SUL about an NR cell" },
    { what := "it is the RF reference frequency of TS 38.104 5.4.2.1: the absolute frequency of common RB 0 of the carrier, whose lowest subcarrier is also called Point A", ie := ["NR ARFCN"] },
    { what := "the shift in the computation of the shifted reference frequency of TS 38.104 5.4.2.1 is 0 kHz", ie := ["Frequency Shift 7p5khz"] }]

/-! ## 9.3.1.273 TAI NSAG Support List -/

/-- The table of 9.3.1.273. The element is this row: the message writes it once, under its own name for it. -/
def taiNsagSupportListIeTable : List Row := [
  .list "NSAG Support Item" .mandatory none "" none 1 256 [
    must_ "NSAG ID" (.integer [(0, 255)]),
    must_ "NSAG Slice Support List" (.elsewhere "38.473 9.3.1.165")]]

/-- The IEs of the messages that are this element. -/
def taiNsagSupportListIePlaces : ElementPlaces := { ends := [["TAI NSAG Support List"]], shape := .listed "NSAG Support Item" }

/-- What the sender says by the element of 9.3.1.273. -/
def taiNsagSupportListIeMeanings : List MessageMeaning := [
    { ie := ["NSAG Support Item"], written := .any, fact := "these NSAGs are configured at the gNB-DU, each with the S-NSSAIs that go with it, as TS 23.501 has it" },
    { ie := ["NSAG Support Item", "NSAG Slice Support List"], written := .any, fact := "these slices are of the NSAG" }]

/-- An example of this element, with what the sender of the message knows. -/
def taiNsagSupportListIeExample : ElementSent "TAI NSAG Support List" where
  source := "gNB-DU"
  target := "gNB-CU"
  ies := [list "NSAG Support Item" [[num "NSAG ID" 1, list "NSAG Slice Support List" [[num "S-NSSAI" 7]]]]]
  facts := [
    { what := "these NSAGs are configured at the gNB-DU, each with the S-NSSAIs that go with it, as TS 23.501 has it", ie := ["NSAG Support Item"] },
    { what := "these slices are of the NSAG", ie := ["NSAG Support Item", "NSAG Slice Support List"], place := [1] }]

/-! ## 9.3.1.326 SSBs within the cell to be Activated List -/

/-- The table of 9.3.1.326. The element is this row: the message writes it once, under its own name for it. -/
def ssbsWithinTheCellToBeActivatedListIeTable : List Row := [
  .list "SSBs within the cell to be Activated List Item" .mandatory none "" none 1 64 [
    must_ "SSB Index" (.integer [(0, 63)])]]

/-- The IEs of the messages that are this element. -/
def ssbsWithinTheCellToBeActivatedListIePlaces : ElementPlaces := { ends := [["SSBs within the cell to be Activated List"]], shape := .listed "SSBs within the cell to be Activated List Item" }

/-- What the sender says by the element of 9.3.1.326. -/
def ssbsWithinTheCellToBeActivatedListIeMeanings : List MessageMeaning := [
    { ie := ["SSBs within the cell to be Activated List Item"], written := .any, fact := "these SSBs of the cell are asked to be activated" },
    { ie := ["SSBs within the cell to be Activated List Item", "SSB Index"], written := .any, fact := "this SSB beam is asked to be activated" }]

/-- An example of this element, with what the sender of the message knows. -/
def ssbsWithinTheCellToBeActivatedListIeExample : ElementSent "SSBs within the cell to be Activated List" where
  source := "gNB-CU"
  target := "gNB-DU"
  ies := [list "SSBs within the cell to be Activated List Item" [[num "SSB Index" 1]]]
  facts := [
    { what := "these SSBs of the cell are asked to be activated", ie := ["SSBs within the cell to be Activated List Item"] },
    { what := "this SSB beam is asked to be activated", ie := ["SSBs within the cell to be Activated List Item", "SSB Index"], place := [1] }]

end FiveG.F1ap
