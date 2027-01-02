import FiveG.F1ap.EutraTables
import FiveG.F1ap.LoadTables
import FiveG.F1ap.LtmTables
import FiveG.F1ap.NpnTables
import FiveG.F1ap.PlacesTables
import FiveG.F1ap.Procedures
import FiveG.F1ap.PrsTables
import FiveG.F1ap.QosTables
import FiveG.F1ap.RelayTables
import FiveG.F1ap.ResultsTables
import FiveG.F1ap.SidelinkTables
import FiveG.F1ap.SrsTables

/-! F1AP, elements of 38.473 clause 9.3 and of its ASN.1 in 9.4.5: what the first readings found missing beside the rules of each element. An IE that has a use in one case only does not come in another case, a list keeps the size that this version allows, and a field of the ASN.1 that is OPTIONAL with a condition is there when the condition holds.
Each rule has its own title for the element, so that it looks at the same places of the messages as the rules of the element without being one of them. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie num word raw group list)

/-! ## 9.3.1.53 Averaging Window: its default -/

/-- The descriptors that can have an Averaging Window, with what is around them. -/
def windowedDescriptorPlaces : ElementPlaces := { ends := [["Non Dynamic 5QI Descriptor"], ["Dynamic 5QI Descriptor"], ["Non Dynamic PQI Descriptor"], ["Dynamic PQI Descriptor"]], looksAround := true }
/-- The QoS flow is a GBR one and no window is given for it: the default is taken, unless the 5QI or the PQI has a value of its own. -/
def defaultWindowDuties : List ReceiverDuty := [
  { ie := ["Averaging Window"], deed := "takes 2000 ms as the averaging window, as no standardized or pre-configured value exists for the flow", when := .both (.not (.has "Averaging Window")) (.top (.inside "around it" (.either (.has "GBR QoS Flow Information") (.has "PC5 QoS Flow Bit Rates")))) }]

/-- Without an Averaging Window for a GBR QoS flow, the receiver takes the default, 2000 ms. -/
abbrev averagingWindowHasADefault : Rule (ElementHandled "QoS descriptor that can have an Averaging Window") where
  sources := [⟨"38.473", "9.3.1.53"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := x.due defaultWindowDuties ≠ []
  demands x := ∀ yes ∈ x.due defaultWindowDuties, x.deed.yes = yes
  respected := { receiver := "gNB-DU", ies := [num "QoS Priority Level" 1, word "the message" "UE CONTEXT SETUP REQUEST", group "around it" [group "GBR QoS Flow Information" []]], deed := { what := "takes 2000 ms as the averaging window, as no standardized or pre-configured value exists for the flow", ie := ["Averaging Window"] } }
  broken := { receiver := "gNB-DU", ies := [num "QoS Priority Level" 1, word "the message" "UE CONTEXT SETUP REQUEST", group "around it" [group "GBR QoS Flow Information" []]], deed := { what := "takes 2000 ms as the averaging window, as no standardized or pre-configured value exists for the flow", yes := false, ie := ["Averaging Window"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def averagingWindowHasADefault.watch : Watch averagingWindowHasADefault where read := elementsHandled "QoS descriptor that can have an Averaging Window" windowedDescriptorPlaces

/-! ## 9.3.1.96 IP-to-layer-2 traffic mapping Information List: the BAP Routing ID -/

/-- In a message about a UE, the BH Information has the BAP Routing ID. -/
def bapRoutingIdAdvised : List Inclusion := [
  { ie := ["IP-to-layer-2 mapping information Item", "BH Information", "BAP Routing ID"], when := .top (.inside "around it" (.has "gNB-CU UE F1AP ID")) }]

/-- Where the mapping comes with UE-associated signalling, the one IE that its BH Information should have is there. That the others should not be there is said by another rule. -/
abbrev ueMappingGivesTheBapRoutingId : Rule (ElementSent "IP-to-layer-2 mapping of a UE") where
  sources := [⟨"38.473", "9.3.1.96"⟩]
  strength := .should
  actors := ["gNB-CU"]
  applies x := x.includes bapRoutingIdAdvised ≠ []
  demands x := ∀ right ∈ x.includes bapRoutingIdAdvised, right = true
  respected := { source := "gNB-CU", target := "gNB-DU", ies := [list "IP-to-layer-2 mapping information Item" [[group "BH Information" [num "BAP Routing ID" 7]]], word "the message" "UE CONTEXT SETUP REQUEST", group "around it" [num "gNB-CU UE F1AP ID" 1]] }
  broken := { source := "gNB-CU", target := "gNB-DU", ies := [list "IP-to-layer-2 mapping information Item" [[group "BH Information" [list "Egress BH RLC CH List" [[num "Next-Hop BAP Address" 7]]]]], word "the message" "UE CONTEXT SETUP REQUEST", group "around it" [num "gNB-CU UE F1AP ID" 1]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMappingGivesTheBapRoutingId.watch : Watch ueMappingGivesTheBapRoutingId where read := elements "IP-to-layer-2 mapping of a UE" ipToLayer2TrafficMappingInformationListIePlaces

/-! ## 9.3.1.171 Time Stamp: the Symbol Index -/

/-- The Symbol Index comes only beside a result that is an UL RSCP. -/
def symbolIndexOccasions : List PresenceCondition := [
  { ie := ["Symbol Index"], when := .top (.inside "around it" (.has "UL RSCP")) }]

/-- The time stamp of another measurement than UL RSCP has no Symbol Index. -/
abbrev symbolIndexOnlyForRscp : Rule (ElementSent "Time Stamp of a measured result") where
  sources := [⟨"38.473", "9.3.1.171"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ symbolIndexOccasions, ∃ k ∈ c.cases x.toMessageSent, k.1 = false
  demands x := x.uncalled symbolIndexOccasions = []
  respected := { source := "gNB-DU", target := "gNB-CU", ies := [num "System Frame Number" 1, num "SCS-15" 1, word "the message" "POSITIONING MEASUREMENT RESPONSE", group "around it" [num "UL SRS-RSRP" 9]] }
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "System Frame Number" 1, num "SCS-15" 1, num "Symbol Index" 3, word "the message" "POSITIONING MEASUREMENT RESPONSE", group "around it" [num "UL SRS-RSRP" 9]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def symbolIndexOnlyForRscp.watch : Watch symbolIndexOnlyForRscp where read := elements "Time Stamp of a measured result" { timeStampIePlaces with looksAround := true }

/-! ## 9.3.1.194 Positioning SRS Resource: the parity of the hyper SFN -/

/-- The index comes only with a period of 20480 ms. The period is given in slots (9.3.1.342): so many ms are 20480 slots of 15 kHz, 40960 of 30 kHz or 81920 of 60 kHz, and no other number of slots of the list can last as long. Which spacing the slots have is beside the element. -/
def hyperSfnOccasions : List PresenceCondition := ["Periodic", "Semi-persistent"].map fun kind =>
  { ie := [kind, "SRS PosPeriodicConfigHyperSFN Index"], when := .both (.is "Periodicity" ["slot20480", "slot40960", "slot81920"]) (.fact "so many slots last 20480 ms with the subcarrier spacing of the SRS") }

/-- The index that tells even hyper SFNs from odd ones does not come with another period than 20480 ms. -/
abbrev hyperSfnOnlyForTheLongestPeriod : Rule (ElementSent "Positioning SRS Resource with its period") where
  sources := [⟨"38.473", "9.3.1.194"⟩]
  strength := .must
  actors := ["gNB-CU", "gNB-DU"]
  applies x := ∃ c ∈ hyperSfnOccasions, ∃ k ∈ c.cases x.toMessageSent, k.1 = false
  demands x := x.uncalled hyperSfnOccasions = []
  respected := { source := "gNB-DU", target := "gNB-CU", ies := [group "Periodic" [word "Periodicity" "slot10", num "Offset" 1]] }
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [group "Periodic" [word "Periodicity" "slot10", num "Offset" 1, word "SRS PosPeriodicConfigHyperSFN Index" "even0"]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hyperSfnOnlyForTheLongestPeriod.watch : Watch hyperSfnOnlyForTheLongestPeriod where read := elements "Positioning SRS Resource with its period" positioningSrsResourceIePlaces

/-! ## 9.3.1.198 and 9.3.1.232: lists that this version keeps to one item -/

/-- This version supports one translation from the local to the global coordinates, though the list has room for three. -/
abbrev oneTranslationInThisVersion : Rule (ElementSent "NR-PRS Beam Information with a translation") where
  sources := [⟨"38.473", "9.3.1.198"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := named "LCS to GCS Translation List" x.ies ≠ []
  demands x := ∀ l ∈ named "LCS to GCS Translation List" x.ies, l.parts.length ≤ 1
  respected := { source := "gNB-DU", target := "gNB-CU", ies := [list "LCS to GCS Translation List" [[num "Alpha" 1, num "Beta" 1, num "Gamma" 1]]] }
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [list "LCS to GCS Translation List" [[num "Alpha" 1, num "Beta" 1, num "Gamma" 1], [num "Alpha" 2, num "Beta" 1, num "Gamma" 1]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneTranslationInThisVersion.watch : Watch oneTranslationInThisVersion where read := elements "NR-PRS Beam Information with a translation" nrPrsBeamInformationIePlaces

/-- In this release a message reports one measured result for the propagation delay compensation, though the list has room for 16. -/
abbrev onePdcResultInThisRelease : Rule (ElementSent "PDC Measurement Result with its items") where
  sources := [⟨"38.473", "9.3.1.232"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := named "PDC Measured Results List" x.ies ≠ []
  demands x := ∀ l ∈ named "PDC Measured Results List" x.ies, l.parts.length ≤ 1
  respected := { source := "gNB-DU", target := "gNB-CU", ies := [list "PDC Measured Results List" [[num "NR PDC Timing Advance" 1]]] }
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [list "PDC Measured Results List" [[num "NR PDC Timing Advance" 1], [num "PDC gNB Rx-Tx Time Difference" 2]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onePdcResultInThisRelease.watch : Watch onePdcResultInThisRelease where read := elements "PDC Measurement Result with its items" pdcMeasurementResultIePlaces

/-! ## 9.3.1.199 E-CID Measurement Result: the place of the antenna -/

/-- The Geographical Coordinates do not come when each measured result is one per TRP: each of these has the place of its own TRP. -/
def antennaPlaceOccasions : List PresenceCondition := [
  { ie := ["Geographical Coordinates"], when := .not (.both (.inside "Measured Results List" (.has "Value Angle of Arrival NR per TRP")) (.not (.inside "Measured Results List" (.either (.has "Value Angle of Arrival NR") (.has "Value Timing Advance NR"))))) }]

/-- With measurements per TRP, the result has no Geographical Coordinates of the cell. -/
abbrev noAntennaPlaceForResultsPerTrp : Rule (ElementSent "E-CID Measurement Result per TRP") where
  sources := [⟨"38.473", "9.3.1.199"⟩]
  strength := .must
  actors := ["gNB-DU"]
  applies x := ∃ c ∈ antennaPlaceOccasions, ∃ k ∈ c.cases x.toMessageSent, k.1 = false
  demands x := x.uncalled antennaPlaceOccasions = []
  respected := { source := "gNB-DU", target := "gNB-CU", ies := [list "Measured Results List" [[num "Value Angle of Arrival NR per TRP" 7]]] }
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "Geographical Coordinates" 7, list "Measured Results List" [[num "Value Angle of Arrival NR per TRP" 7]]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAntennaPlaceForResultsPerTrp.watch : Watch noAntennaPlaceForResultsPerTrp where read := elements "E-CID Measurement Result per TRP" eCidMeasurementResultIePlaces

/-! ## 9.3.1.360 CSI-RS Resource Configuration: an IE without a use -/

/-- The list of the CSI-RS resources to release has no use in this version: it is not sent. -/
abbrev csiRsReleaseListIsNotSent : Rule (ElementSent "CSI-RS Resource Configuration as this version has it") where
  sources := [⟨"38.473", "9.3.1.360"⟩]
  strength := .must
  actors := ["gNB-CU", "gNB-DU"]
  applies _ := True
  demands x := named "CSI-RS Resource Configuration To Release List" x.ies = []
  respected := { source := "gNB-DU", target := "gNB-CU", ies := [num "Periodic CSI-RS Resource Configuration" 7] }
  broken := { source := "gNB-DU", target := "gNB-CU", ies := [num "Periodic CSI-RS Resource Configuration" 7, raw "CSI-RS Resource Configuration To Release List" [1]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def csiRsReleaseListIsNotSent.watch : Watch csiRsReleaseListIsNotSent where read := elements "CSI-RS Resource Configuration as this version has it" csiRsResourceConfigurationIePlaces

/-! ## 9.4.5: the OPTIONAL fields that are there under a condition -/

/-- An element, or a part of a message, with fields that the ASN.1 writes OPTIONAL and whose presence it ties to a condition in a comment.
From: 38.473 9.4.5 -/
structure ConditionalFields where
  element : String
  places : ElementPlaces
  fields : List PresenceCondition

/-- All of them, in the order of 9.4.5. For the window of a dynamic PQI, the condition is that of the table of 9.3.1.127, which counts for conditions (9.1): the comment of the ASN.1 names the bit rates of another element. -/
def conditionalFields : List ConditionalFields := [
  ⟨"Conditional Inter-DU Mobility Information", { ends := [["Conditional Inter-DU Mobility Information"]] },
    [{ ie := ["Target gNB-DU UE F1AP ID"], when := .is "CHO Trigger" ["CHO-replace"] }]⟩,
  ⟨"Conditional Intra-DU Mobility Information", { ends := [["Conditional Intra-DU Mobility Information"]] },
    [{ ie := ["Candidate Cells To Be Cancelled List"], when := .is "CHO Trigger" ["CHO-cancel"] }]⟩,
  ⟨"CPAC MCG Information", { ends := [["CPAC MCG Information"]] },
    [{ ie := ["Candidate PSCells To Be Cancelled List"], when := .is "CPAC Trigger" ["CPAC-cancel"] }]⟩,
  ⟨"Dynamic 5QI Descriptor", dynamic5qiDescriptorIePlaces, dynamic5qiDescriptorIeConditions⟩,
  ⟨"Dynamic PQI Descriptor", dynamicPqiDescriptorIePlaces, dynamicPqiDescriptorIeConditions⟩,
  ⟨"Early Sync Candidate Cell Information List", { ends := [["Early Sync Candidate Cell Information List"]], shape := .listed "Early Sync Candidate Cell Information List" },
    [{ ie := ["Early Sync Candidate Cell Information List", "SSB Positions In Burst"], when := .either (.has "Early UL Sync Configuration") (.has "Early UL Sync Configuration for SUL") }]⟩,
  ⟨"E-UTRA PRACH Configuration", eUtraPrachConfigurationIePlaces, eUtraPrachConfigurationIeConditions⟩,
  ⟨"Inter-SN LTM MCG Information", { ends := [["Inter-SN LTM MCG Information"]] },
    [{ ie := ["PSCell ID"], when := .is "Inter-SN LTM Trigger" ["LTM-preparation", "LTM-executed"] },
     { ie := ["Candidate PSCells To Be Cancelled List"], when := .is "Inter-SN LTM Trigger" ["LTM-cancel"] }]⟩,
  ⟨"Multicast F1-U Context To Be Setup List", { ends := [["Multicast F1-U Context To Be Setup List"]], shape := .listed "Multicast F1-U Context To Be Setup List", looksAround := true },
    [{ ie := ["Multicast F1-U Context To Be Setup List", "MRB Progress Information"], when := .top (.inside "around it" (.inside "MBS Multicast F1-U Context Descriptor" (.is "MC F1-U Context usage" ["ptp forwarding"]))) }]⟩,
  ⟨"MDT Configuration", mdtConfigurationIePlaces, mdtConfigurationIeConditions⟩,
  ⟨"GBR QoS Flow Information", gbrQosFlowInformationIePlaces, gbrQosFlowInformationIeConditions⟩,
  ⟨"Neighbour Future Coverage Modification Notification", neighbourFutureCoverageModificationNotificationIePlaces, neighbourFutureCoverageModificationNotificationIeConditions⟩,
  ⟨"Paging Cell List", { ends := [["Paging Cell List"]], shape := .listed "Paging Cell List" },
    [{ ie := ["Paging Cell List", "LP-WUS Supported Band Information"], when := .has "LP-WUS Subgrouping Support Indication" }]⟩,
  ⟨"PRS TRP List", { ends := [["PRS TRP List"]], shape := .listed "PRS TRP List", looksAround := true },
    [{ ie := ["PRS TRP List", "Requested DL PRS Transmission Characteristics"], when := .top (.inside "around it" (.is "PRS Configuration Request Type" ["configure"])) },
     { ie := ["PRS TRP List", "PRS Transmission Off Information"], when := .top (.inside "around it" (.is "PRS Configuration Request Type" ["off"])) }]⟩,
  ⟨"Requested SRS Transmission Characteristics", requestedSrsTransmissionCharacteristicsIePlaces, requestedSrsTransmissionCharacteristicsIeConditions⟩,
  ⟨"Reporting Request Type", reportingRequestTypeIePlaces, reportingRequestTypeIeConditions⟩,
  ⟨"Time Window Information Measurement List", timeWindowInformationMeasurementListIePlaces, timeWindowInformationMeasurementListIeConditions⟩,
  ⟨"Time Window Information SRS List", timeWindowInformationSrsListIePlaces, timeWindowInformationSrsListIeConditions⟩,
  ⟨"TRP Information", trpInformationIePlaces, trpInformationIeConditions⟩,
  ⟨"UE Multicast MRB Required to Be Modified List", { ends := [["UE Multicast MRB Required to Be Modified List"]], shape := .listed "UE Multicast MRB Required to Be Modified List" },
    [{ ie := ["UE Multicast MRB Required to Be Modified List", "MRB Reconfigured RLC mode"], when := .has "MRB type reconfiguration" }]⟩]

/-- One of these elements in a message, by its name in the list.
From: 38.473 9.4.5 -/
structure ConditionalElement where
  element : String
  sent : ElementSent "element with conditional fields"
deriving DecidableEq

/-- The elements of the list that a message has. -/
def conditionalElements (es : List Event) : List (Nat × ConditionalElement) := conditionalFields.flatMap fun r => (elements "element with conditional fields" r.places es).map fun (n, x) => (n, ⟨r.element, x⟩)
/-- What the list says of this element. -/
def ConditionalElement.conditions (x : ConditionalElement) : List PresenceCondition := (conditionalFields.filter (·.element == x.element)).flatMap (·.fields)

/-- Where the condition of an OPTIONAL field holds, the field is there. -/
abbrev conditionalFieldsAreThere : Rule ConditionalElement where
  sources := [⟨"38.473", "9.4.5"⟩]
  strength := .must
  actors := ["gNB-CU", "gNB-DU"]
  applies x := ∃ c ∈ x.conditions, ∃ k ∈ c.cases x.sent.toMessageSent, k.1 = true
  demands x := x.sent.withheld x.conditions = []
  respected := ⟨"Inter-SN LTM MCG Information", { source := "gNB-CU", target := "gNB-DU", ies := [word "Inter-SN LTM Trigger" "LTM-preparation", num "PSCell ID" 7] }⟩
  broken := ⟨"Inter-SN LTM MCG Information", { source := "gNB-CU", target := "gNB-DU", ies := [word "Inter-SN LTM Trigger" "LTM-cancel", num "PSCell ID" 7] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalFieldsAreThere.watch : Watch conditionalFieldsAreThere where read := conditionalElements

/-! ## Courses -/

/-- A gNB-CU sets up a UE with a GBR QoS flow without a window and with a traffic mapping, and asks another one for a mobility between secondary nodes. -/
def furtherElementsCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, list "DRB to Be Setup List" [[num "DRB ID" 1, group "DRB QoS" [group "Non-dynamic 5QI" [group "Non Dynamic 5QI Descriptor" [num "5QI" 128]], group "GBR QoS Flow Information" [num "Maximum Flow Bit Rate Downlink" 1]]]], group "Traffic Mapping Information" [group "IP to layer2 Traffic Mapping Info" [list "IP to layer2 Traffic Mapping Info To Add" [[num "Mapping Information Index" 7, group "BH Information" [num "BAP Routing ID" 7]]]]]] },
  does 2 2 "gNB-DU1" 1 "UE CONTEXT SETUP REQUEST" { what := "takes 2000 ms as the averaging window, as no standardized or pre-configured value exists for the flow", ie := ["DRB to Be Setup List", "DRB QoS", "Non-dynamic 5QI", "Non Dynamic 5QI Descriptor", "Averaging Window"], place := [1] },
  sends 3 3 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT MODIFICATION REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "Inter-SN LTM MCG Information" [word "Inter-SN LTM Trigger" "LTM-preparation", num "PSCell ID" 7]] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 1 { name := "UE CONTEXT MODIFICATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "LTM Configuration" [group "CSI-RS Resource Configuration for L1 measurement" [num "Periodic CSI-RS Resource Configuration" 7]]] }]
def furtherElementsSubject : Subject where
  title := "F1AP elements: default window, BAP Routing ID of a UE, unused CSI-RS release list, conditional fields of the ASN.1"
  members := [⟨averagingWindowHasADefault.watch⟩, ⟨ueMappingGivesTheBapRoutingId.watch⟩, ⟨csiRsReleaseListIsNotSent.watch⟩, ⟨conditionalFieldsAreThere.watch⟩]
  scenario := furtherElementsCourse
  together := Or.inr (by decide +kernel)

/-- A gNB-DU answers measurements of position: of the UE by E-CID, of its timing, of SRS, and of its own TRPs. -/
def furtherPositioningCourse : List Event := [
  sends 1 1 "gNB-DU1" "gNB-CU1" 1 { name := "E-CID MEASUREMENT REPORT", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "E-CID Measurement Result" [list "Measured Results List" [[num "Value Angle of Arrival NR per TRP" 7]]]] },
  sends 2 2 "gNB-DU1" "gNB-CU1" 1 { name := "PDC MEASUREMENT REPORT", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, list "PDC Measurement Result" [[num "NR PDC Timing Advance" 1]]] },
  sends 3 3 "gNB-DU1" "gNB-CU1" 2 { name := "POSITIONING MEASUREMENT RESPONSE", ies := [num "Transaction ID" 1, list "Positioning Measurement Result List" [[num "TRP ID" 1, list "Positioning Measurement Result" [[num "UL SRS-RSRP" 9, group "Time Stamp" [num "System Frame Number" 1, num "SCS-15" 1]], [num "UL RSCP" 9, group "Time Stamp" [num "System Frame Number" 1, num "SCS-15" 1, num "Symbol Index" 3]]]]]] },
  sends 4 4 "gNB-DU1" "gNB-CU1" 1 { name := "POSITIONING INFORMATION RESPONSE", ies := [num "gNB-CU UE F1AP ID" 1, num "gNB-DU UE F1AP ID" 1, group "SRS Configuration" [list "SRS Carrier List" [[list "Positioning SRS Resource List" [[group "Positioning SRS Resource" [num "Positioning SRS Resource ID" 1, group "Periodic" [word "Periodicity" "slot10", num "Offset" 1]]]]]]]] },
  sends 5 5 "gNB-DU1" "gNB-CU1" 3 { name := "TRP INFORMATION RESPONSE", ies := [num "Transaction ID" 2, list "TRP Information List" [[group "TRP Information" [num "TRP ID" 1, list "TRP Information Type Response List" [[group "Spatial Direction Information" [list "NR-PRS Beam Information List" [[num "PRS Resource Set ID" 1]], list "LCS to GCS Translation List" [[num "Alpha" 1, num "Beta" 1, num "Gamma" 1]]]]]]]]] }]
def furtherPositioningSubject : Subject where
  title := "F1AP elements: what comes only with some measurements, and lists of one item in this version"
  members := [⟨symbolIndexOnlyForRscp.watch⟩, ⟨hyperSfnOnlyForTheLongestPeriod.watch⟩, ⟨oneTranslationInThisVersion.watch⟩, ⟨onePdcResultInThisRelease.watch⟩, ⟨noAntennaPlaceForResultsPerTrp.watch⟩]
  scenario := furtherPositioningCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
