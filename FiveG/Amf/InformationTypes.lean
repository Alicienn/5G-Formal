import FiveG.Amf.Conditions

/-! The structured data types of the communication service of the AMF: the N2 information of each class (29.518 6.1.6.2).
The rows come from the tables of each clause: name, type, presence and cardinality. The circumstances are written with the words of `FiveG/Amf/Conditions.lean`; an attribute with a feature in the column on applicability has it among the circumstances that call for it. -/
namespace FiveG.Amf
open FiveG.CommonData
open FiveG.SmPolicy (has saysTrue gives lists feature notSo)

def informationTypes : List CommonType := [
  ⟨"N2InfoContainer", "6.1.6.2.15", [
    need "n2InformationClass" (one "N2InformationClass") "the class of the N2 information", cond "smInfo" (one "N2SmInformation") "the N2 information for session management" [[gives "SM" "n2InformationClass"]],
    cond "ranInfo" (one "N2RanInformation") "the N2 information about the RAN" [[gives "RAN" "n2InformationClass"]],
    cond "nrppaInfo" (one "NrppaInformation") "the N2 information with NRPPa" [[gives "NRPPa" "n2InformationClass"]],
    cond "pwsInfo" (one "PwsInformation") "the N2 information on public warnings" [[gives "PWS" "n2InformationClass"], [gives "PWS-BCAL" "n2InformationClass"], [gives "PWS-RF" "n2InformationClass"]],
    cond "v2xInfo" (one "V2xInformation") "the N2 information on V2X" [[gives "V2X" "n2InformationClass"]], cond "proseInfo" (one "ProSeInformation") "the N2 information on 5G ProSe" [[gives "PROSE" "n2InformationClass"]],
    cond "tssInfo" (one "TssInformation") "the N2 information on timing synchronisation" [[gives "TSS" "n2InformationClass"]],
    cond "rslpInfo" (one "RslpInformation") "the N2 information on ranging and sidelink positioning" [[gives "RANGING_SL" "n2InformationClass"]],
    cond "a2xInfo" (one "A2xInformation") "the N2 information on A2X" [[gives "A2X" "n2InformationClass"]]], []⟩,
  ⟨"N2SmInformation", "6.1.6.2.26", [
    need "pduSessionId" (one "PduSessionId") "the PDU session", cond "n2InfoContent" (one "N2InfoContent") "the N2 information of the SMF" [["N2 information of the SMF has to be transferred"]],
    cond "sNssai" (one "Snssai") "the slice of the PDU session" [["the slice has to be told for session management"]],
    cond "homePlmnSnssai" (one "Snssai") "the slice of the PDU session in the home network" [[feature "ENS", homeRouted, "a handover from EPS to 5GS is going on"], [feature "ENS", homeRouted, "a handover between visited networks is going on"]],
    cond "iwkSnssai" (one "Snssai") "the slice for interworking of the PDU session in the initial AMF" [[feature "ENS", homeRouted, epsHandoverNewAmf, iwkSliceUsed], [feature "ENS", epsHandoverNewAmf, "the handover uses N26 and inserts an I-SMF", iwkSliceUsed]],
    cond "subjectToHo" .flagValue "whether the PDU session is to be handed over to the target node" [["the content is a Handover Required Transfer"]]], []⟩,
  ⟨"N2InfoContent", "6.1.6.2.27", [
    cond "ngapMessageType" (one "Uinteger") "the NGAP procedure code of the message" [["it is N2 information on public warnings or timing synchronisation"], [plannedRemovalWithUdsf, "an N2 message of the RAN is transferred"]],
    cond "ngapIeType" (one "NgapIeType") "the kind of the NGAP information element" [["it is N2 information of the class SM, RAN, V2X, PROSE, RANGING_SL or NRPPa"]],
    need "ngapData" (one "RefToBinaryData") "the binary part with the N2 information"], []⟩,
  ⟨"NrppaInformation", "6.1.6.2.28", [
    need "nfId" (one "NfInstanceId") "the network function instance that sends or receives the NRPPa data", need "nrppaPdu" (one "N2InfoContent") "the NRPPa message",
    free "serviceInstanceId" words "the service instance that sends or receives the NRPPa data"], []⟩,
  ⟨"PwsInformation", "6.1.6.2.29", [
    need "messageIdentifier" (one "Uint16") "the identifier of the warning message", need "serialNumber" (one "Uint16") "the serial number of the warning message",
    need "pwsContainer" (one "N2InfoContent") "the N2 information on the warning message",
    cond "bcEmptyAreaList" (many "GlobalRanNodeId") "the RAN nodes that answered without a list of areas" [["the consumer asked for the answers of the RAN", "a RAN node answered a WRITE-REPLACE WARNING REQUEST without a list of completed areas"], ["the consumer asked for the answers of the RAN", "a RAN node answered a PWS CANCEL REQUEST without a list of cancelled areas"]],
    { name := "sendRanResponse", form := .flagValue, says := "whether the AMF sends the answers of the RAN to the consumer", optional := true, needed := [["the AMF is asked to send the answers of the RAN nodes to the consumer"]] },
    { name := "omcId", form := (one "OmcIdentifier"), says := "the operation and maintenance centre for the trace records", optional := true, needed := [["the AMF has to write the N2 information of the RAN nodes into trace records"]] },
    { name := "nfId", form := (one "NfInstanceId"), says := "the network function instance that asks for the warning", optional := true, wanted := [[saysTrue "sendRanResponse", severalBroadcastCentres]] }], []⟩,
  ⟨"N2RanInformation", "6.1.6.2.53", [
    need "n2InfoContent" (one "N2InfoContent") "the N2 information about the RAN"], []⟩,
  ⟨"V2xInformation", "6.1.6.2.59", [
    cond "n2Pc5Pol" (one "N2InfoContent") "the PC5 policy for V2X on N2" [["a PC5 policy has to be transferred on N2"]]], []⟩,
  ⟨"ProSeInformation", "6.1.6.2.76", [
    need "n2Pc5ProSePol" (one "N2InfoContent") "the PC5 policy for 5G ProSe on N2"], []⟩,
  ⟨"TssInformation", "6.1.6.2.79", [
    cond "nfId" (one "NfInstanceId") "the network function instance that asks for the timing synchronisation" [["it stands in a request to transfer N2 information"]],
    cond "tssContainer" (.listFrom 1 (some 10) (one "N2InfoContent")) "the messages on the timing synchronisation status" [["the N2 information has a request on the timing synchronisation status of the TSCTSF"], ["the N2 information has reports on the timing synchronisation status of NG-RAN nodes"]],
    offer "tssRspPerNgranList" (.listFrom 1 (some 10) (one "TssRspPerNgran")) "the answers of NG-RAN nodes on the timing synchronisation status" [["the N2 information goes from NG-RAN nodes to the TSCTSF"]]], []⟩,
  ⟨"RslpInformation", "6.1.6.2.81", [
    need "n2Pc5RslpPol" (one "N2InfoContent") "the PC5 policy for ranging and sidelink positioning on N2"], []⟩,
  ⟨"A2xInformation", "6.1.6.2.83", [
    cond "n2Pc5Pol" (one "N2InfoContent") "the PC5 policy for A2X on N2" [["a PC5 policy has to be transferred on N2"]]], []⟩]

end FiveG.Amf
