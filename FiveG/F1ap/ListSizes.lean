import FiveG.F1ap.Elements

/-! F1AP, 38.473 clause 9.4.7: the constants that bound the lists, over every list of every message. The rule of each element and of each message bounds its own lists already; this one takes the constants one by one, each with the lists that it bounds. -/
namespace FiveG.F1ap

open FiveG.Ngap (Ie Message num list)

/-- A constant of the ASN.1, its value, and the lists that have at most so many items, each by the end of the names that lead to it.
From: 38.473 9.4.7 -/
structure ListSize where
  constant : String
  most : Nat
  lists : List (List String)

/-- The constants that bound a list of 9.2 or 9.3. The name is that of the ASN.1, which the tables sometimes write in another way; where the two differ in the constant, the one of the ASN.1 is here. -/
def listSizes : List ListSize := [
  ⟨"maxAffectedCells", 32, [["Affected Cells and Beams"], ["Predicted Affected Cells and Beams"]]⟩,
  ⟨"maxCellineNB", 256, [["Protected E-UTRA Resources List"], ["E-UTRA Cells List"]]⟩,
  ⟨"maxCellingNBDU", 512, [["Cell To Report List"], ["Cell Measurement Result"], ["Aggressor Cell List"], ["Activated Cells Mapping List"], ["gNB-DU Served Cells List"], ["Cells to be Activated List"], ["NCGI to be Updated List"], ["Served Cells To Add List"], ["Served Cells To Modify List"], ["Served Cells To Delete List"], ["Cells Status List"], ["Cells to be Deactivated List"], ["Cells to be barred List"], ["Neighbour Cell Information List"], ["Cells Allowed to be Deactivated List"], ["Cells Failed to be Activated List"], ["Cells with SSBs Activated List"], ["Coverage Modification Notification"], ["Future Coverage Modification Notification"], ["MBS Multicast Cell List"], ["Multicast Common CU2DU Cell List"], ["MBS Broadcast Cell List"], ["Broadcast Cell List"], ["Recommended SSBs for Paging List"], ["Cell To Be Broadcast List"], ["Cell Broadcast Completed List"], ["Cell Broadcast To Be Cancelled List"], ["Cell Broadcast Cancelled List"], ["NR CGI List for Restart List"], ["PWS failed NR CGI List"], ["CLI Measurement Result List"]]⟩,
  ⟨"maxFreqLayers", 4, [["PRS Measurement Info List"]]⟩,
  ⟨"maxMBSSessionsinSessionInfoList", 1024, [["MTCH-NeighbourCell Session List"], ["ThresholdIndex Session List"]]⟩,
  ⟨"maxNeighbourCellforSON", 32, [["Neighbour NR Cells for SON List"]]⟩,
  ⟨"maxnoAggCombinations", 2, [["Aggregated PRS Resource Set List"], ["PRS Bandwidth Aggregation Request Information List"]]⟩,
  ⟨"maxnoAggregatedPosPRSResourceSets", 3, [["DL-PRS Resource Set List"], ["DL-PRS Bandwidth Aggregation Request Information List"]]⟩,
  ⟨"maxnoAggregatedPosSRSCombinations", 32, [["Aggregated Positioning SRS Resource Set List"]]⟩,
  ⟨"maxnoAggregatedPosSRSResourceSets", 3, [["Combined Positioning SRS Resource Set List"]]⟩,
  ⟨"maxnoAggregatedSRS-Resources", 3, [["Aggregated Positioning SRS Resource ID List"]]⟩,
  ⟨"maxnoARPs", 16, [["ARP Location Information"]]⟩,
  ⟨"maxnoAzimuthAngles", 3600, [["TRP Beam Antenna Angles"]]⟩,
  ⟨"maxnoBcastCell", 16384, [["Positioning Broadcast Cells"]]⟩,
  ⟨"maxnoElevationAngles", 1801, [["TRP Elevation Angle List"]]⟩,
  ⟨"maxnoHopsMinusOne", 5, [["Slot Offset for Remaining Hops List"]]⟩,
  ⟨"maxnoofAdditionalPDCPDuplicationTNL", 2, [["Additional PDCP Duplication TNL List"]]⟩,
  ⟨"maxnoofAdditionalSIBs", 63, [["Additional SIB Message List"]]⟩,
  ⟨"maxnoofBHRLCChannels", 65536, [["BH RLC Channel to be Setup List"], ["BH RLC Channel Setup List"], ["BH RLC Channel Failed to be Setup List"], ["BH RLC Channel to be Modified List"], ["BH RLC Channel to be Released List"], ["BH RLC Channel Modified List"], ["BH RLC Channel Failed to be Modified List"], ["BH RLC Channel Required to be Released List"], ["BH RLC CH List"]]⟩,
  ⟨"maxnoofBPLMNs", 6, [["PLMN Identity List"], ["Available PLMN List"], ["Served PLMNs"]]⟩,
  ⟨"maxnoofBPLMNsNR", 12, [["Broadcast PLMN Identity Info List"], ["Slice To Report List"], ["Slice Radio Resource List"], ["Slice Available Capacity"]]⟩,
  ⟨"maxnoofCAGsupported", 12, [["Broadcast CAG-Identifier List"], ["Broadcast PNI-NPN ID List"]]⟩,
  ⟨"maxnoofCandidateCells", 8, [["Candidate Cell with Beam Information List"], ["Candidate Cell Measurements List"]]⟩,
  ⟨"maxnoofCandidategNBDUs", 8, [["Early Sync Information Release"]]⟩,
  ⟨"maxnoofCandidateSpCells", 64, [["Candidate SpCell List"]]⟩,
  ⟨"maxnoofCellsforMBS", 512, [["MBS Service Area Cell List"]]⟩,
  ⟨"maxnoofCellsinNG-RANnode", 16384, [["Neighbour Future Coverage Modification Notification List"]]⟩,
  ⟨"maxnoofCellsinUEHistoryInfo", 16, [["Last Visited LTM Cell List"]]⟩,
  ⟨"maxnoofChannelRes", 24, [["UL SRS-TDCT"]]⟩,
  ⟨"maxnoofChildIABNodes", 1024, [["Child-Nodes List"], ["Child IAB-Nodes NA Resource List"], ["Child-Node Cells List"]]⟩,
  ⟨"maxnoofCHOcells", 8, [["Candidate Cells To Be Cancelled List"], ["Candidate PSCells To Be Cancelled List"]]⟩,
  ⟨"maxnoofCSI-RSs", 192, [["CSI-RS Measurements List"]]⟩,
  ⟨"maxnoofDLUPTNLInformation", 2, [["DL UP TNL Information to be setup List"]]⟩,
  ⟨"maxnoofDRBs", 64, [["DRB to Be Setup List"], ["DRB Setup List"], ["DRB Failed to Setup List"], ["DRB Activity List"], ["DRB Notify List"], ["DRB to Be Modified List"], ["DRB to Be Released List"], ["DRB Modified List"], ["DRB Failed to be Setup List"], ["DRB Failed to be Modified List"], ["DRB Required to Be Modified List"], ["DRB Required to be Released List"], ["DRB List"]]⟩,
  ⟨"maxnoofDSInfo", 64, [["DS Information List"]]⟩,
  ⟨"maxnoofDUFSlots", 320, [["DUF Slot Configuration List"]]⟩,
  ⟨"maxnoofEgressLinks", 2, [["Egress BH RLC CH List"]]⟩,
  ⟨"maxnoofErrors", 256, [["Information Element Criticality Diagnostics"]]⟩,
  ⟨"maxnoofExtendedBPLMNs", 6, [["Extended Served PLMNs List"], ["Extended PLMN Identity List"], ["Extended Available PLMN List"]]⟩,
  ⟨"maxnoofExtSliceItems", 65535, [["Extended TAI Slice Support List"], ["NSAG Slice Support List"]]⟩,
  ⟨"maxnoofGTPTLAs", 16, [["GTP Transport Layer Address To Add List"], ["GTP Transport Layer Address To Remove List"]]⟩,
  ⟨"maxnoofHSNASlots", 5120, [["HSNA Slot Configuration List"], ["Frequency-Domain HSNA Slot Configuration List"], ["NA Resource Configuration List"], ["Parent IAB Nodes NA Resource Configuration List"]]⟩,
  ⟨"maxnoofIABCongInd", 1024, [["IAB Congestion Indication"]]⟩,
  ⟨"maxnoofIABSTCInfo", 45, [["IAB STC Info"]]⟩,
  ⟨"maxnoofIndividualF1ConnectionsToReset", 65536, [["UE-associated logical F1-connection list"]]⟩,
  ⟨"maxnoofLBTFailureInformation", 64, [["DL LBT Failure Information List"]]⟩,
  ⟨"maxnooflcs-gcs-translation", 3, [["LCS to GCS Translation List"]]⟩,
  ⟨"maxnoofLTM-CSI-ResourcesPerSet", 512, [["TCI State Information List"]]⟩,
  ⟨"maxnoofLTMCells", 8, [["LTM Cells To Be Released List"], ["LTM Configuration ID Mapping List"], ["LTM L2 Reset Configuration List"], ["Security Change Candidate Cell Information List"], ["Request for L1 Execution Condition"], ["L1 Execution Condition List"], ["LTM CFRA Resource Config List"], ["Early Sync Candidate Cell Information List"], ["LTM TCI States Configurations List"], ["TA Remaining Information List"], ["LTM Configurations to Modify List"]]⟩,
  ⟨"maxnoofLTMCSI-RSResourceConfig", 112, [["CSI-RS Resource Coordination List"], ["CSI-RS Coordination Result List"], ["CSI-RS Coordination Request List"]]⟩,
  ⟨"maxnoofLTMgNB-DUs", 8, [["LTM gNB-DUs List"], ["LTM gNB-DUs ID List"]]⟩,
  ⟨"maxnoofMappingEntries", 67108864, [["IP to layer2 Traffic Mapping Info To Add"], ["BAP layer BH RLC channel Mapping Info To Add"], ["IP to layer2 Traffic Mapping Info To Remove"], ["BAP layer BH RLC channel Mapping Info To Remove"]]⟩,
  ⟨"maxnoofMBSAreaSessionIDs", 256, [["location dependent"]]⟩,
  ⟨"maxnoofMBSFSAs", 256, [["Supported MBS FSA ID List"]]⟩,
  ⟨"maxnoofMBSQoSFlows", 64, [["MBS QoS Flows Mapped to MRB Item"]]⟩,
  ⟨"maxnoofMBSServiceAreaInformation", 256, [["MBS Service Area Information Location Dependent List"]]⟩,
  ⟨"maxnoofMBSSessionsofUE", 256, [["Multicast MBS Session Setup List"], ["Multicast MBS Session Remove List"]]⟩,
  ⟨"maxnoofMDTPLMNs", 16, [["Management Based MDT PLMN List"], ["Management Based MDT PLMN Modification List"]]⟩,
  ⟨"maxnoofMeasE-CID", 64, [["E-CID Measurement Quantities"], ["Measured Results List"], ["Measured Results Associated Information List"]]⟩,
  ⟨"maxnoofMeasPDC", 16, [["PDC Measurement Result"]]⟩,
  ⟨"maxNoOfMeasTRPs", 64, [["TRP Measurement Request List"], ["Positioning Measurement Result List"], ["TRP Measurement Update List"], ["Value Angle of Arrival NR per TRP"]]⟩,
  ⟨"maxnoofMRBs", 32, [["Broadcast MRB To Be Setup List"], ["Broadcast MRB Setup List"], ["Broadcast MRB Failed To Be Setup List"], ["Broadcast MRB To Be Modified List"], ["Broadcast MRB To Be Released List"], ["Broadcast MRB Modified List"], ["Broadcast MRB Failed To Be Modified List"], ["Broadcast MRB Transport Request List"], ["Multicast F1-U Context To Be Setup List"], ["Multicast F1-U Context Setup List"], ["Multicast F1-U Context Failed To Be Setup List"], ["MBS Multicast MRB List"], ["MBS Broadcast MRB List"], ["Multicast MRBs To Be Setup List"], ["Multicast MRB Setup List"], ["Multicast MRB Failed To Be Setup List"], ["Multicast MRB To Be Setup List"], ["Multicast MRB To Be Modified List"], ["Multicast MRB To Be Released List"], ["Multicast MRB Modified List"], ["Multicast MRB Failed To Be Modified List"]]⟩,
  ⟨"maxnoofMRBsforUE", 64, [["UE Multicast MRB to Be Setup List"], ["UE Multicast MRB Setup List"], ["UE Multicast MRB to Be Setup at Modify List"], ["UE Multicast MRB to Be Released List"], ["UE Multicast MRB Required to Be Modified List"], ["UE Multicast MRB Required to Be Released List"], ["UE Multicast MRB Confirmed to Be Modified List"]]⟩,
  ⟨"maxnoofNeighbourNodeCellsIAB", 1024, [["Neighbour-Node Cells List"]]⟩,
  ⟨"maxnoofNIDsupported", 12, [["Broadcast SNPN ID List"], ["Available SNPN ID List"], ["Broadcast NID List"], ["Available NID List"]]⟩,
  ⟨"maxnoofNonUPTrafficMappings", 32, [["Uplink BH Non-UP Traffic Mapping"]]⟩,
  ⟨"maxnoofNR-UChannelIDs", 16, [["NR-U Channel Info List"], ["NR-U Channel List"]]⟩,
  ⟨"maxnoofNrCellBands", 32, [["Frequency Band List"], ["Supported SUL band List"]]⟩,
  ⟨"maxnoofNRSCSs", 5, [["Carrier List"], ["UL Carrier List"], ["DL Carrier List"]]⟩,
  ⟨"maxnoofNSAGs", 256, [["TAI NSAG Support List"]]⟩,
  ⟨"maxnoofNZP-CSI-RS-ResourcesPerSet", 64, [["NZP-CSI-RS-Resource List"]]⟩,
  ⟨"maxnoofPagingCells", 512, [["MC Paging Cell List"], ["Paging Cell List"]]⟩,
  ⟨"maxnoofPath", 2, [["Additional Path List"]]⟩,
  ⟨"maxnoofPC5QoSFlows", 2048, [["Flows Mapped to SL DRB Item"]]⟩,
  ⟨"maxnoofPC5RLCChannels", 512, [["PC5 RLC Channel to Be Setup List"], ["PC5 RLC Channel Setup List"], ["PC5 RLC Channel Failed to be Setup List"], ["PC5 RLC Channel to Be Modified List"], ["PC5 RLC Channel to Be Released List"], ["PC5 RLC Channel Modified List"], ["PC5 RLC Channel Failed to be Modified List"], ["PC5 RLC Channel Required to be Modified List"], ["PC5 RLC Channel Required to be Released List"]]⟩,
  ⟨"maxnoofPeriodicities", 8, [["Allowed Periodicity List"]]⟩,
  ⟨"maxnoofPosMeas", 16384, [["Positioning Measurement Quantities"], ["Positioning Measurement Result"]]⟩,
  ⟨"maxnoofPosSITypes", 32, [["PosSIType List"]]⟩,
  ⟨"maxnoofPotentialSpCells", 64, [["Potential SpCell List"]]⟩,
  ⟨"maxnoofPRACHconfigs", 16, [["UL PRACH Configuration"], ["SUL PRACH Configuration"]]⟩,
  ⟨"maxnoofPreambleIndex", 64, [["Preamble Index List"]]⟩,
  ⟨"maxnoofPRS-ResourceSets", 2, [["DL-PRS Resource Coordinates"], ["NR-PRS Beam Information List"]]⟩,
  ⟨"maxnoofPRS-ResourcesPerSet", 64, [["DL-PRS Resource ARP List"], ["PRS Angle List"], ["DL-PRS Resource ID List"]]⟩,
  ⟨"maxnoofPRSresources", 64, [["PRS Resource List"], ["Requested DL-PRS Resource List"]]⟩,
  ⟨"maxnoofPRSresourceSets", 8, [["PRS Resource Set List"], ["Requested DL-PRS Resource Set List"]]⟩,
  ⟨"maxnoofPRSTRPs", 256, [["TRP PRS Information List"]]⟩,
  ⟨"maxnoofQoEInformation", 16, [["QoE Information List"]]⟩,
  ⟨"maxnoofQoSFlows", 64, [["Flows Mapped to DRB Item"]]⟩,
  ⟨"maxnoofQoSParaSets", 8, [["Alternative QoS Parameters Set List"]]⟩,
  ⟨"maxnoofRAReports", 64, [["RA Report List"]]⟩,
  ⟨"maxnoofRBsetsPerCell", 8, [["Frequency-Domain HSNA Configuration List"]]⟩,
  ⟨"maxnoofRLCDuplicationState", 3, [["RLC Duplication State List"]]⟩,
  ⟨"maxnoofRLFReports", 64, [["RLF Report Information List"]]⟩,
  ⟨"maxnoofRoutingEntries", 1024, [["BH Routing Information Added List"], ["BH Routing Information Removed List"], ["BAP Header Rewriting Added List"], ["BAP Header Rewriting Removed List"]]⟩,
  ⟨"maxnoofRSPPQoSFlows", 2048, [["RSPP Transport QoS Flow List"]]⟩,
  ⟨"maxnoofSCells", 32, [["SCell To Be Setup List"], ["SCell Failed To Setup List"], ["SCell To Be Removed List"], ["Associated SCell List"]]⟩,
  ⟨"maxnoofSDTBearers", 72, [["SDT Bearer Configuration Info"]]⟩,
  ⟨"maxnoofServedCellsIAB", 512, [["Activated Cells to Be Updated List"]]⟩,
  ⟨"maxnoofServingCellMOs", 16, [["ServingCellMO List"]]⟩,
  ⟨"maxnoofServingCells", 32, [["Serving Cells List"], ["Multiplexing Info"]]⟩,
  ⟨"maxnoofSIBTypes", 32, [["SIB type to Be Updated List"]]⟩,
  ⟨"maxnoofSITypes", 32, [["SIType List"]]⟩,
  ⟨"maxnoofSLdestinations", 32, [["SL DRX Cycle List"]]⟩,
  ⟨"maxnoofSLDRBs", 512, [["SL DRB to Be Setup List"], ["SL DRB Setup List"], ["SL DRB Failed To Setup List"], ["SL DRB to Be Modified List"], ["SL DRB to Be Released List"], ["SL DRB Modified List"], ["SL DRB Failed To be Modified List"], ["SL DRB Required to Be Modified List"], ["SL DRB Required to be Released List"]]⟩,
  ⟨"maxnoofSliceItems", 1024, [["TAI Slice Support List"], ["S-NSSAI List"], ["S-NSSAI Radio Resource Status List"], ["S-NSSAI Available Capacity List"]]⟩,
  ⟨"maxnoofslots", 5120, [["Slot Configuration List"]]⟩,
  ⟨"maxnoofSMBRValues", 8, [["gNB-DU UE Slice Maximum Bit Rate List"]]⟩,
  ⟨"maxnoofSpatialRelations", 64, [["Spatial Relation Information"], ["SRS Spatial Relation"]]⟩,
  ⟨"maxnoofSRBs", 8, [["SRB to Be Setup List"], ["SRB Failed to Setup List"], ["SRB Setup List"], ["SRB To Be Released List"], ["SRB Failed to be Setup List"], ["SRB Modified List"], ["SRB Required to be Released List"]]⟩,
  ⟨"maxnoofSRS-Resources", 64, [["SRS Resource Configuration"]]⟩,
  ⟨"maxnoofSRSTriggerStates", 3, [["SRS Resource Trigger"]]⟩,
  ⟨"maxnoofSSBAreas", 64, [["SSBs within the cell to be Activated List"], ["SSB To Report List"], ["SSBs activated List"], ["SSB Area Radio Resource Status List"], ["SSB Area Capacity Value List"], ["Affected SSB List"], ["SSB Coverage Modification List"], ["Future SSB Modification Notification List"], ["Neighbour Future SSB Modification Notification List"], ["SSBs for Paging List"], ["Recommended SSBs List"]]⟩,
  ⟨"maxnoofSSBIndices", 64, [["SSB Index List"], ["SSB Index with Measurements List"]]⟩,
  ⟨"maxnoofSSBs", 255, [["SSB Information"]]⟩,
  ⟨"maxnoofSuccessfulHOReports", 64, [["Successful HO Report Information List"]]⟩,
  ⟨"maxnoofSuccessfulPSCellChangeReports", 64, [["Successful PSCell Change Report Information List"]]⟩,
  ⟨"maxnoofTAIforMBS", 512, [["MBS Service Area TAI List"]]⟩,
  ⟨"maxnoofTAList", 8, [["DU to CU TA Information List"], ["CU to DU TA Information List"], ["TA Information List"]]⟩,
  ⟨"maxnoofTAs", 2, [["LTM Residual TA Information List"]]⟩,
  ⟨"maxnoofThresholds", 8, [["DL Available Bitrate Report Thresholds"], ["UL Available Bitrate Report Thresholds"]]⟩,
  ⟨"maxnoofTimeWindowMea", 16, [["Time Window Information Measurement List"]]⟩,
  ⟨"maxnoofTimeWindowSRS", 16, [["Time Window Information SRS List"]]⟩,
  ⟨"maxnoofTLAs", 16, [["Transport UP Layer Address Info to Add List"], ["Transport UP Layer Address Info to Remove List"]]⟩,
  ⟨"maxnoofTLAsIAB", 1024, [["IAB TNL Addresses To Remove List"], ["IAB Allocated TNL Address List"], ["IAB TNL Address Exception"]]⟩,
  ⟨"maxnoofTNLAssociations", 32, [["gNB-DU TNL Association To Remove List"], ["gNB-CU TNL Association To Add List"], ["gNB-CU TNL Association To Remove List"], ["gNB-CU TNL Association To Update List"], ["gNB-CU TNL Association Setup List"], ["gNB-CU TNL Association Failed to Setup List"]]⟩,
  ⟨"maxnoofTRPInfoTypes", 64, [["TRP Information Type List"], ["TRP Information Type Response List"]]⟩,
  ⟨"maxnoofTRPs", 65535, [["PRS TRP List"], ["PRS Transmission TRP List"], ["TRP list"], ["TRP Information List"]]⟩,
  ⟨"maxnoofUACperPLMN", 64, [["UAC Type List"]]⟩,
  ⟨"maxnoofUACPLMNs", 12, [["UAC Assistance Information"]]⟩,
  ⟨"maxnoofUEIDforPaging", 4096, [["UE Identity List for Paging"]]⟩,
  ⟨"maxnoofUEIDs", 65536, [["Dedicated SI Delivery Needed UE List"]]⟩,
  ⟨"maxnoofUEsforRAReportIndications", 64, [["RA Report Indication List"]]⟩,
  ⟨"maxnoofUEsInQMCTransferControlMessage", 512, [["Deactivation Indication List"]]⟩,
  ⟨"maxnoofUETypes", 8, [["Supported UE Type List"]]⟩,
  ⟨"maxnoofULAoAs", 8, [["Multiple UL AoA"]]⟩,
  ⟨"maxnoofULUPTNLInformation", 2, [["UL UP TNL Information to be setup List"]]⟩,
  ⟨"maxnoofULUPTNLInformationforIAB", 32678, [["UL UP TNL Information to Update List"]]⟩,
  ⟨"maxnoofUPTNLAddresses", 8, [["UL UP TNL Address to Update List"], ["DL UP TNL Address to Update List"]]⟩,
  ⟨"maxnoofUuRLCChannels", 32, [["Uu RLC Channel to Be Setup List"], ["Uu RLC Channel Setup List"], ["Uu RLC Channel Failed to be Setup List"], ["Uu RLC Channel to Be Modified List"], ["Uu RLC Channel to Be Released List"], ["Uu RLC Channel Modified List"], ["Uu RLC Channel Failed to be Modified List"], ["Uu RLC Channel Required to be Modified List"], ["Uu RLC Channel Required to be Released List"]]⟩,
  ⟨"maxNoPathExtended", 8, [["Extended Additional Path List"]]⟩,
  ⟨"maxnoPreconfiguredSRS", 16, [["Requested SRS Preconfiguration Characteristics List"], ["Preconfigured SRS Information"], ["SRS Preconfiguration List"]]⟩,
  ⟨"maxnoSCSs", 5, [["Uplink Channel BW-PerSCS-List"]]⟩,
  ⟨"maxnoSRS-Carriers", 32, [["SRS Carrier List"]]⟩,
  ⟨"maxnoSRS-PosResourcePerSet", 16, [["Positioning SRS Resource ID List"]]⟩,
  ⟨"maxnoSRS-PosResources", 64, [["Positioning SRS Resource List"]]⟩,
  ⟨"maxnoSRS-PosResourceSets", 16, [["Positioning SRS Resource Set List"]]⟩,
  ⟨"maxnoSRS-ResourcePerSet", 16, [["Periodicity List"], ["SRS Resource ID List"], ["Spatial Relation Information per SRS Resource"]]⟩,
  ⟨"maxnoSRS-Resources", 64, [["SRS Resource List"]]⟩,
  ⟨"maxnoSRS-ResourceSets", 16, [["SRS Resource Set List"]]⟩,
  ⟨"maxnoTRPTEGs", 8, [["TRP Tx TEG Association"]]⟩,
  ⟨"maxnoVACell", 32, [["Positioning Validity Area Cell List"]]⟩,
  ⟨"maxNrofBWPs", 8, [["ServingCellMO-encoded-in-CGC List"], ["Configured BWP List"]]⟩,
  ⟨"maxNumResourcesPerAngle", 24, [["TRP Beam Power List"]]⟩,
  ⟨"maxServedCellforSON", 256, [["Cells for SON List"]]⟩]

/-- A list in a message: the names that lead to it, its own first, and how many items it has.
From: 38.473 9.4.7 -/
structure SizedList where
  names : List String
  items : Nat
deriving DecidableEq

mutual
/-- The lists in an IE, with itself. -/
def sizedIn (names : List String) : Ie → List SizedList
  | .mk n _ parts => if n == "Item" then sizedAmong names parts else (if parts.any (·.name == "Item") then [⟨n :: names, parts.length⟩] else []) ++ sizedAmong (n :: names) parts
def sizedAmong (names : List String) : List Ie → List SizedList
  | [] => []
  | i :: r => sizedIn names i ++ sizedAmong names r
end

/-- The values of the constants that bound this list. -/
def SizedList.bounds (x : SizedList) : List Nat := (listSizes.filter fun s => s.lists.any fun e => e.reverse.isPrefixOf x.names).map (·.most)

/-- The lists of each message that is sent. -/
def sizedLists (es : List Event) : List (Nat × SizedList) := es.flatMap fun
  | .packet p => if p.proto == "f1ap-ies" then
      match (headOf p.data).bind fun (_, n, l) => (Message.ofOctets l).map (n, ·) with
      | some (n, m) => (sizedAmong [n] m.ies).map (p.number, ·)
      | none => []
    else []
  | _ => []

/-- A list has no more items than the constant that bounds it. -/
abbrev listsWithinTheirConstants : Rule SizedList where
  sources := [⟨"38.473", "9.4.7"⟩]
  strength := .must
  actors := ["gNB-CU", "gNB-DU"]
  applies x := x.bounds ≠ []
  demands x := ∀ most ∈ x.bounds, x.items ≤ most
  respected := ⟨["SCell To Be Setup List", "UE CONTEXT SETUP REQUEST"], 32⟩
  broken := ⟨["SCell To Be Setup List", "UE CONTEXT SETUP REQUEST"], 33⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsWithinTheirConstants.watch : Watch listsWithinTheirConstants where read := sizedLists

/-- A UE context with two cells beside the SpCell. -/
def listSizesCourse : List Event := [
  sends 1 1 "gNB-CU1" "gNB-DU1" 1 { name := "UE CONTEXT SETUP REQUEST", ies := [num "gNB-CU UE F1AP ID" 1, list "SCell To Be Setup List" [[num "SCell ID" 7, num "SCellIndex" 1], [num "SCell ID" 8, num "SCellIndex" 2]]] }]
def listSizesSubject : Subject where
  title := "F1AP: the constants of the ASN.1 that bound lists"
  members := [⟨listsWithinTheirConstants.watch⟩]
  scenario := listSizesCourse
  together := Or.inr (by decide +kernel)

end FiveG.F1ap
