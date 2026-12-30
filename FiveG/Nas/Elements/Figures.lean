import FiveG.Nas.Elements.Reading

/-! The figures of the elements of 24.501 9.11.4 that have rules, as data, and the length of their value part. The rules that use them are in `Coding.lean`.
The figure of an element is named by its clause; the figures inside it by their own names. The packet filters of the QoS rules are read the same way inside a non-3GPP delay budget,
whose clause sends to them. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

def sf (name : String) (piece : SmPiece) (when : SmTest := .yes) : SmField := ⟨name, piece, when⟩
/-- One octet cut into parts. -/
def flagsOf (parts : List (String × Nat)) (when : SmTest := .yes) : SmField := ⟨"octet", .bits 1 parts, when⟩
/-- Spare bits of this width in an octet of a figure.
Differs: FiveG.Pfcp.sp, the spare bits of a PFCP figure, read by another reader -/
def spareOf (w : Nat) : String × Nat := ("spare", w)
/-- The high half of the octet of an element of type 1: its IEI, not in the value part. -/
def ieiHalf : String × Nat := ("IEI half", 4)
/-- The name of the type of a packet filter component. -/
def componentType : String := "Packet filter component type identifier"
def isComponent (v : Nat) : SmTest := .is componentType v
def amongComponents (vs : List Nat) : SmTest := .among componentType vs
/-- The packet filter component types that are IP packet filter components (24.501 9.11.4.13). -/
def ipComponents : List Nat := [0x10, 0x11, 0x21, 0x23, 0x30, 0x40, 0x41, 0x50, 0x51, 0x60, 0x70, 0x80]
/-- All the packet filter component types that 9.11.4.13 defines. -/
def definedComponents : List Nat := [0x01, 0x10, 0x11, 0x21, 0x23, 0x30, 0x40, 0x41, 0x50, 0x51, 0x60, 0x70, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x8a, 0x86, 0x8b, 0x87, 0x88, 0x89, 0x91]
/-- A bit rate parameter of a QoS flow description or of an N3QAI: its unit, then its value on two octets. -/
def rateFields (id : Nat) (name : String) (key : String) : List SmField :=
  [sf (name ++ " unit") (.octets 1) (.is key id), sf (name ++ " value") (.octets 2) (.is key id)]
/-- The parameters of 9.11.4.12 in a parameter whose identifier is the field `key`, from 1 to 6. -/
def flowParameterFields (key : String) : List SmField :=
  [sf "5QI" (.octets 1) (.is key 1)] ++ rateFields 2 "GFBR uplink" key ++ rateFields 3 "GFBR downlink" key ++ rateFields 4 "MFBR uplink" key ++ rateFields 5 "MFBR downlink" key
    ++ [sf "Averaging window" (.octets 2) (.is key 6)]
/-- A connection information of a non-3GPP device, for a PDU session type value. -/
def forSessionType (v : Nat) (t : SmTest) : SmTest := .and (.is "PDU session type value" v) t

def smFigures : List SmFigure := [
  ⟨"9.11.4.1", "9.11.4.1", [flagsOf [("TPMIC", 1), ("ATSSS-ST", 4), ("EPT-S1", 1), ("MH6-PDU", 1), ("RQoS", 1)],
    flagsOf [("MPQUIC-IP", 1), ("MPQUIC-UDP", 1), ("MPTCP", 1), ("ATSSS-LL", 2), ("RTPMMII", 1), ("SDNAEPC", 1), ("APMQF", 1)] .more,
    flagsOf [spareOf 6, ("E8PCPDEI", 1), ("MPQUIC-E", 1)] .more, sf "spare" .zeros .more]⟩,
  ⟨"9.11.4.2", "9.11.4.2", [sf "Cause value" (.octets 1)]⟩,
  ⟨"9.11.4.3", "9.11.4.3", [flagsOf [ieiHalf, spareOf 3, ("APSI", 1)]]⟩,
  ⟨"9.11.4.4", "9.11.4.4", [flagsOf [ieiHalf, spareOf 3, ("APSR", 1)]]⟩,
  ⟨"9.11.4.5", "9.11.4.5", [flagsOf [ieiHalf, spareOf 1, ("SSC3", 1), ("SSC2", 1), ("SSC1", 1)]]⟩,
  ⟨"9.11.4.6", "9.11.4.6", [sf "Contents coded elsewhere" .rest]⟩,
  ⟨"9.11.4.7", "9.11.4.7", [sf "Maximum data rate for uplink" (.octets 1), sf "Maximum data rate for downlink" (.octets 1)]⟩,
  ⟨"9.11.4.8", "9.11.4.8", [sf "Mapped EPS bearer context" (.entries none 1 2 "mapped EPS bearer context")]⟩,
  ⟨"9.11.4.8", "mapped EPS bearer context", [flagsOf [("EPS bearer identity", 4), spareOf 4], sf "Length of mapped EPS bearer context" (.octets 2),
    flagsOf [("Operation code", 2), spareOf 1, ("E bit", 1), ("Number of EPS parameters", 4)],
    sf "EPS parameter" (.group (some "Number of EPS parameters") "EPS parameter")]⟩,
  ⟨"9.11.4.8", "EPS parameter", [sf "EPS parameter identifier" (.octets 1), sf "EPS parameter contents" (.counted 1)]⟩,
  ⟨"9.11.4.9", "9.11.4.9", [⟨"octets", .bits 2 [("Maximum number of supported packet filters", 11), spareOf 5], .yes⟩]⟩,
  ⟨"9.11.4.10", "9.11.4.10", [flagsOf [spareOf 4, ("SI6LLA", 1), ("PDU session type value", 3)], sf "PDU address information" (.sizedBy "PDU session type value" [(1, 4), (2, 8), (3, 12)]),
    sf "SMF's IPv6 link local address" (.octets 16) (.set "SI6LLA")]⟩,
  ⟨"9.11.4.11", "9.11.4.11", [flagsOf [ieiHalf, spareOf 1, ("PDU session type value", 3)]]⟩,
  ⟨"9.11.4.12", "9.11.4.12", [sf "QoS flow description" (.group none "QoS flow description")]⟩,
  ⟨"9.11.4.12", "QoS flow description", [flagsOf [spareOf 2, ("QFI", 6)], flagsOf [("Operation code", 3), spareOf 5], flagsOf [spareOf 1, ("E bit", 1), ("Number of parameters", 6)],
    sf "Parameter" (.entries (some "Number of parameters") 1 1 "QoS flow parameter")]⟩,
  ⟨"9.11.4.12", "QoS flow parameter", [sf "Parameter identifier" (.octets 1), sf "Length of parameter contents" (.octets 1)] ++ flowParameterFields "Parameter identifier"
    ++ [flagsOf [("Parameter EPS bearer identity", 4), spareOf 4] (.is "Parameter identifier" 7),
      sf "Parameter contents" .rest (.not (.among "Parameter identifier" [1, 2, 3, 4, 5, 6, 7]))]⟩,
  ⟨"9.11.4.13", "9.11.4.13", [sf "QoS rule" (.entries none 1 2 "QoS rule")]⟩,
  ⟨"9.11.4.13", "QoS rule", [sf "QoS rule identifier" (.octets 1), sf "Length of QoS rule" (.octets 2), flagsOf [("Rule operation code", 3), ("DQR", 1), ("Number of packet filters", 4)],
    sf "Packet filter to delete" (.group (some "Number of packet filters") "packet filter identifier") (.is "Rule operation code" 5),
    sf "Packet filter" (.entries (some "Number of packet filters") 1 1 "packet filter") (.among "Rule operation code" [1, 3, 4]),
    sf "QoS rule precedence" (.octets 1) .more, flagsOf [spareOf 1, ("Segregation", 1), ("QFI", 6)] .more]⟩,
  ⟨"9.11.4.13", "packet filter identifier", [flagsOf [spareOf 4, ("Packet filter identifier", 4)]]⟩,
  ⟨"9.11.4.13", "packet filter", [flagsOf [spareOf 2, ("Packet filter direction", 2), ("Packet filter identifier", 4)], sf "Packet filter contents" (.within 1 "packet filter component")]⟩,
  ⟨"9.11.4.13", "packet filter component", [sf componentType (.octets 1),
    sf "IPv4 address" (.octets 4) (amongComponents [0x10, 0x11]), sf "IPv4 address mask" (.octets 4) (amongComponents [0x10, 0x11]),
    sf "IPv6 address" (.octets 16) (amongComponents [0x21, 0x23]), sf "IPv6 prefix length" (.octets 1) (amongComponents [0x21, 0x23]),
    sf "Protocol identifier or next header" (.octets 1) (isComponent 0x30),
    sf "Port number" (.octets 2) (amongComponents [0x40, 0x50]),
    sf "Port range low limit" (.octets 2) (amongComponents [0x41, 0x51]), sf "Port range high limit" (.octets 2) (amongComponents [0x41, 0x51]),
    sf "Security parameter index" (.octets 4) (isComponent 0x60),
    sf "Type of service or traffic class" (.octets 1) (isComponent 0x70), sf "Type of service or traffic class mask" (.octets 1) (isComponent 0x70),
    ⟨"octets", .bits 3 [spareOf 4, ("Flow label", 20)], isComponent 0x80⟩,
    sf "MAC address" (.octets 6) (amongComponents [0x81, 0x82]),
    ⟨"octets", .bits 2 [spareOf 4, ("VID", 12)], amongComponents [0x83, 0x84]⟩,
    flagsOf [spareOf 4, ("PCP", 3), ("DEI", 1)] (amongComponents [0x85, 0x86]),
    flagsOf [spareOf 2, ("PCP indicator", 1), ("DEI indicator", 1), ("PCP", 3), ("DEI", 1)] (amongComponents [0x8a, 0x8b]),
    sf "Ethertype" (.octets 2) (isComponent 0x87),
    sf "MAC address range low limit" (.octets 6) (amongComponents [0x88, 0x89]), sf "MAC address range high limit" (.octets 6) (amongComponents [0x88, 0x89]),
    sf "Number of media identification entries" (.octets 1) (isComponent 0x91),
    sf "Media identification entry" (.entries (some "Number of media identification entries") 0 1 "media identification entry") (isComponent 0x91),
    sf "Unknown component value" .rest (.not (amongComponents definedComponents))]⟩,
  ⟨"9.11.4.13", "media identification entry", [sf "Length of media identification entry" (.octets 1),
    flagsOf [spareOf 3, ("RPTPI", 1), ("RSHEMPI", 1), ("MITPI", 1), ("PTPI", 1), ("SSRCPI", 1)],
    sf "SSRC" (.octets 4) (.set "SSRCPI"), sf "Payload type" (.octets 1) (.set "PTPI"), sf "MID identification-tag" (.counted 1) (.set "MITPI"),
    sf "RTP SDES header extension id for MID" (.restBut 1) (.and (.set "RSHEMPI") (.set "RPTPI")), sf "RTP SDES header extension id for MID" .rest (.and (.set "RSHEMPI") (.not (.set "RPTPI"))),
    sf "RTCP packet type" (.octets 1) (.set "RPTPI")]⟩,
  ⟨"9.11.4.14", "9.11.4.14", [sf "Unit for Session-AMBR for downlink" (.octets 1), sf "Session-AMBR for downlink" (.octets 2), sf "Unit for Session-AMBR for uplink" (.octets 1),
    sf "Session-AMBR for uplink" (.octets 2)]⟩,
  ⟨"9.11.4.15", "9.11.4.15", [sf "DN-specific identity" .rest]⟩,
  ⟨"9.11.4.16", "9.11.4.16", [flagsOf [ieiHalf, spareOf 1, ("SSC mode value", 3)]]⟩,
  ⟨"9.11.4.17", "9.11.4.17", [flagsOf [spareOf 6, ("EPLMNC", 1), ("RATC", 1)]]⟩,
  ⟨"9.11.4.18", "9.11.4.18", [flagsOf [spareOf 6, ("NAPS", 1), ("EPT-S1", 1)], sf "spare" .zeros .more]⟩,
  ⟨"9.11.4.20", "9.11.4.20", [sf "Contents coded elsewhere" .rest]⟩,
  ⟨"9.11.4.21", "9.11.4.21", [flagsOf [spareOf 6, ("CATBO", 1), ("ABO", 1)]]⟩,
  ⟨"9.11.4.22", "9.11.4.22", [sf "ATSSS container contents" .rest]⟩,
  ⟨"9.11.4.23", "9.11.4.23", [flagsOf [ieiHalf, spareOf 3, ("CPOI", 1)]]⟩,
  ⟨"9.11.4.24", "9.11.4.24", [flagsOf [spareOf 1, ("P0x0104", 1), ("P0x0103", 1), ("P0x0102", 1), ("P0x0006", 1), ("P0x0004", 1), ("P0x0003", 1), ("P0x0002", 1)],
    sf "MAX_CID" (.octets 2), sf "Additional header compression context parameters type" (.octets 1) .more,
    sf "Additional header compression context parameters container" .rest .more]⟩,
  ⟨"9.11.4.25", "9.11.4.25", [sf "MAC address" (.octets 6)]⟩,
  ⟨"9.11.4.26", "9.11.4.26", [sf "UE-DS-TT residence time" (.octets 8)]⟩,
  ⟨"9.11.4.27", "9.11.4.27", [sf "Port management information container" .rest]⟩,
  ⟨"9.11.4.28", "9.11.4.28", [flagsOf [spareOf 6, ("CID Length", 2)]]⟩,
  ⟨"9.11.4.29", "9.11.4.29", [sf "Number of remote UE contexts" (.octets 1), sf "Remote UE context" (.entries (some "Number of remote UE contexts") 0 1 "remote UE context")]⟩,
  ⟨"9.11.4.29", "remote UE context", [sf "Length of remote UE context" (.octets 1), flagsOf [spareOf 4, ("Remote UE ID format", 1), ("Remote UE ID type", 3)],
    sf "Remote UE ID" (.counted 1), flagsOf [spareOf 3, ("UPRI4I", 1), ("TPRI4I", 1), ("Protocol used by remote UE", 3)] .more,
    sf "Remote UE IPv4 address" (.octets 4) (.is "Protocol used by remote UE" 1),
    sf "UDP port range" (.octets 4) (.and (.is "Protocol used by remote UE" 1) (.set "UPRI4I")),
    sf "TCP port range" (.octets 4) (.and (.is "Protocol used by remote UE" 1) (.set "TPRI4I")),
    sf "Remote UE IPv6 prefix" (.octets 8) (.is "Protocol used by remote UE" 2),
    sf "Remote UE MAC address" (.octets 6) (.is "Protocol used by remote UE" 5),
    sf "HPLMN ID" (.octets 3) (.and (.among "Remote UE ID type" [1, 2]) (.is "Remote UE ID format" 1))]⟩,
  ⟨"9.11.4.30", "9.11.4.30", [sf "Multicast MBS session information" (.group none "multicast MBS session information")]⟩,
  ⟨"9.11.4.30", "multicast MBS session information", [flagsOf [spareOf 4, ("MBS operation", 2), ("Type of multicast MBS session ID", 2)],
    sf "TMGI" (.counted 1) (.is "Type of multicast MBS session ID" 1),
    sf "Source IP address information" (.sizedBy "Type of multicast MBS session ID" [(2, 4), (3, 16)]) (.among "Type of multicast MBS session ID" [2, 3]),
    sf "Destination IP address information" (.sizedBy "Type of multicast MBS session ID" [(2, 4), (3, 16)]) (.among "Type of multicast MBS session ID" [2, 3])]⟩,
  ⟨"9.11.4.31", "9.11.4.31", [sf "Received MBS information" (.group none "received MBS information")]⟩,
  ⟨"9.11.4.31", "received MBS information", [flagsOf [("Rejection cause", 3), ("MSAI", 2), ("MD", 3)], flagsOf [spareOf 3, ("IPAT", 1), ("MSCI", 1), ("MTI", 2), ("IPAE", 1)],
    sf "TMGI" (.counted 1),
    sf "Source IP address information" (.sizedBy "IPAT" [(0, 4), (1, 16)]) (.set "IPAE"), sf "Destination IP address information" (.sizedBy "IPAT" [(0, 4), (1, 16)]) (.set "IPAE"),
    sf "MBS TAI list" (.counted 1) (.among "MSAI" [1, 3]), sf "NR CGI list" (.within 1 "NR CGI") (.among "MSAI" [2, 3]),
    sf "MBS start time" (.octets 6) (.is "MTI" 1), sf "MBS back-off timer" (.octets 1) (.is "MTI" 2),
    sf "Number of MBS security keys sets" (.octets 1) (.set "MSCI"), sf "MBS security keys set" (.group (some "Number of MBS security keys sets") "MBS security keys set") (.set "MSCI")]⟩,
  ⟨"9.11.4.31", "NR CGI", [⟨"octets", .bits 5 [("NR Cell ID", 36), spareOf 4], .yes⟩, flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)],
    flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)]]⟩,
  ⟨"9.11.4.31", "MBS security keys set", [flagsOf [spareOf 7, ("MTKI", 1)], sf "Key domain ID" (.octets 3), sf "MSK ID" (.octets 4), sf "MSK" (.octets 16),
    sf "MTK ID" (.octets 2) (.set "MTKI"), sf "Encrypted MTK" (.octets 16) (.set "MTKI")]⟩,
  ⟨"9.11.4.32", "9.11.4.32", [sf "PDU session pair ID" (.octets 1)]⟩,
  ⟨"9.11.4.33", "9.11.4.33", [sf "RSN" (.octets 1)]⟩,
  ⟨"9.11.4.34", "9.11.4.34", [flagsOf [("Type of spatial validity condition", 4), ("Type of ECS address", 4)],
    sf "ECS IPv4 address" (.octets 4) (.is "Type of ECS address" 0), sf "ECS IPv6 address" (.octets 16) (.is "Type of ECS address" 1),
    sf "ECS FQDN" (.counted 1) (.is "Type of ECS address" 2), sf "Remaining fields" .rest (.not (.among "Type of ECS address" [0, 1, 2])),
    sf "Spatial validity condition contents" (.within 2 "geographical service area") (.is "Type of spatial validity condition" 1),
    sf "Spatial validity condition contents" (.within 2 "tracking area") (.is "Type of spatial validity condition" 2),
    sf "Spatial validity condition contents" (.within 2 "country") (.is "Type of spatial validity condition" 3),
    sf "Spatial validity condition contents" (.counted 2) (.and .more (.not (.among "Type of spatial validity condition" [0, 1, 2, 3]))),
    flagsOf [spareOf 6, ("ESPILI", 1), ("EAMI", 1)] .more,
    flagsOf [spareOf 5, ("TLSGI", 1), ("TLSAI", 1), ("TLSCSCI", 1)] (.set "EAMI"),
    sf "ECS supported PLMNs information list" (.within 3 "supported PLMN information") (.set "ESPILI")]⟩,
  ⟨"9.11.4.34", "geographical service area", [sf "Geographical description" .rest]⟩,
  ⟨"9.11.4.34", "tracking area", [sf "TAI" (.octets 6)]⟩,
  ⟨"9.11.4.34", "country", [flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MCC filler", 4), ("MCC digit 3", 4)]]⟩,
  ⟨"9.11.4.34", "supported PLMN information", [sf "Supported PLMN information" (.within 3 "supported PLMN contents")]⟩,
  ⟨"9.11.4.34", "supported PLMN contents", [sf "PLMN identity" (.octets 3), sf "ECSP information" (.group none "ECSP information")]⟩,
  ⟨"9.11.4.34", "ECSP information", [sf "ECSP identifier" (.counted 2)]⟩,
  ⟨"9.11.4.36", "9.11.4.36", [sf "N3QAI" (.group none "N3QAI")]⟩,
  ⟨"9.11.4.36", "N3QAI", [sf "Number of QFIs" (.octets 1), sf "QFI" (.repeated "Number of QFIs" 1), sf "Number of N3QAI parameters" (.octets 1),
    sf "N3QAI parameter" (.entries (some "Number of N3QAI parameters") 1 1 "N3QAI parameter")]⟩,
  ⟨"9.11.4.36", "N3QAI parameter", [sf "N3QAI parameter identifier" (.octets 1), sf "Length of N3QAI parameter contents" (.octets 1)] ++ flowParameterFields "N3QAI parameter identifier"
    ++ [sf "ARP" (.octets 1) (.is "N3QAI parameter identifier" 14),
      sf "N3QAI parameter contents" .rest (.not (.among "N3QAI parameter identifier" [1, 2, 3, 4, 5, 6, 14]))]⟩,
  ⟨"9.11.4.37", "9.11.4.37", [sf "Non-3GPP delay budget" (.group none "non-3GPP delay budget")]⟩,
  ⟨"9.11.4.37", "non-3GPP delay budget", [sf "Non-3GPP delay budget value" (.octets 2), flagsOf [spareOf 6, ("QFIPI", 1), ("PFPI", 1)],
    sf "Number of QFIs" (.octets 1) (.set "QFIPI"), sf "QFI" (.repeated "Number of QFIs" 1) (.set "QFIPI"),
    sf "Packet filter" (.entries none 1 1 "packet filter") (.set "PFPI")]⟩,
  ⟨"9.11.4.38", "9.11.4.38", [sf "URSP rule enforcement report" (.group none "URSP rule enforcement report")]⟩,
  ⟨"9.11.4.38", "URSP rule enforcement report", [sf "Number of connection capability identifiers" (.octets 1),
    sf "Connection capability identifier" (.repeated "Number of connection capability identifiers" 1)]⟩,
  ⟨"9.11.4.39", "9.11.4.39", [sf "Protocol description" (.entries none 0 2 "protocol description")]⟩,
  ⟨"9.11.4.39", "protocol description", [sf "Length of protocol description" (.octets 2), sf "QRI" (.octets 1),
    flagsOf [spareOf 2, ("PILPI", 1), ("HEIPI", 1), ("Transport Protocol", 4)] .more,
    sf "RTP header extension type" (.octets 1) (.set "HEIPI"), sf "RTP header extension id" (.octets 1) (.set "HEIPI"),
    sf "RTP payload information list" (.within 2 "RTP payload information") (.set "PILPI")]⟩,
  ⟨"9.11.4.39", "RTP payload information", [sf "RTP payload format" (.octets 1), sf "Number of RTP payload type" (.octets 1),
    sf "RTP payload type" (.repeated "Number of RTP payload type" 1)]⟩,
  ⟨"9.11.4.40", "9.11.4.40", [sf "ECN marking for L4S indication entry" (.group none "ECN marking entry")]⟩,
  ⟨"9.11.4.40", "ECN marking entry", [sf "QRI" (.octets 1)]⟩,
  ⟨"9.11.4.41", "9.11.4.41", [flagsOf [spareOf 5, ("PDU session type value", 3)], sf "Non-3GPP device information" (.entries none 0 1 "non-3GPP device information")]⟩,
  ⟨"9.11.4.41", "non-3GPP device information", [sf "Length of non-3GPP device information" (.octets 1), flagsOf [spareOf 1, ("Length of non-3GPP device identifier", 7)],
    sf "Non-3GPP device identifier" (.takes "Length of non-3GPP device identifier"),
    flagsOf [spareOf 6, ("I4PRPI", 1), ("I4API", 1)] (forSessionType 1 .more),
    sf "IPv4 address" (.octets 4) (forSessionType 1 (.set "I4API")),
    sf "Number of port ranges for IPv4" (.octets 1) (forSessionType 1 (.set "I4PRPI")), sf "IPv4 port range" (.repeated "Number of port ranges for IPv4" 4) (forSessionType 1 (.set "I4PRPI")),
    flagsOf [spareOf 6, ("I6PRPI", 1), ("I6ATI", 1)] (forSessionType 2 .more),
    sf "IPv6 address" (.octets 16) (forSessionType 2 (.and (.present "I6ATI") (.is "I6ATI" 0))), sf "IPv6 prefix" (.octets 17) (forSessionType 2 (.is "I6ATI" 1)),
    sf "Number of port ranges for IPv6" (.octets 1) (forSessionType 2 (.set "I6PRPI")), sf "IPv6 port range" (.repeated "Number of port ranges for IPv6" 4) (forSessionType 2 (.set "I6PRPI")),
    flagsOf [spareOf 2, ("I6PRPI", 1), ("I6APPI", 2), ("I4PRPI", 1), ("I4API", 2)] (forSessionType 3 .more),
    sf "IPv4 address" (.octets 4) (forSessionType 3 (.is "I4API" 1)),
    sf "Number of port ranges for IPv4" (.octets 1) (forSessionType 3 (.set "I4PRPI")), sf "IPv4 port range" (.repeated "Number of port ranges for IPv4" 4) (forSessionType 3 (.set "I4PRPI")),
    sf "IPv6 address" (.octets 16) (forSessionType 3 (.is "I6APPI" 1)), sf "IPv6 prefix" (.octets 17) (forSessionType 3 (.is "I6APPI" 2)),
    sf "Number of port ranges for IPv6" (.octets 1) (forSessionType 3 (.set "I6PRPI")), sf "IPv6 port range" (.repeated "Number of port ranges for IPv6" 4) (forSessionType 3 (.set "I6PRPI")),
    flagsOf [spareOf 7, ("VTPI", 1)] (forSessionType 5 .more),
    sf "MAC address" (.octets 6) (forSessionType 5 (.present "VTPI")), sf "VLAN tag ID" (.octets 2) (forSessionType 5 (.set "VTPI"))]⟩]

/-- The least and the greatest number of octets of the value part of each element, from the length that its clause gives: for type 4 without the IEI and its length octet,
for type 6 without the IEI and its two length octets, for type 3 without the IEI. An element of type 1 has its one octet. -/
def smLengths : List (String × Nat × Nat) := [
  ("9.11.4.1", 1, 13), ("9.11.4.2", 1, 1), ("9.11.4.3", 1, 1), ("9.11.4.4", 1, 1), ("9.11.4.5", 1, 1), ("9.11.4.7", 2, 2), ("9.11.4.8", 4, 65535), ("9.11.4.9", 2, 2),
  ("9.11.4.10", 5, 29), ("9.11.4.11", 1, 1), ("9.11.4.12", 3, 65535), ("9.11.4.13", 4, 65535), ("9.11.4.14", 6, 6), ("9.11.4.15", 1, 253), ("9.11.4.16", 1, 1), ("9.11.4.17", 1, 1),
  ("9.11.4.18", 1, 13), ("9.11.4.21", 1, 1), ("9.11.4.22", 0, 65535), ("9.11.4.23", 1, 1), ("9.11.4.24", 3, 255), ("9.11.4.25", 6, 6), ("9.11.4.26", 8, 8), ("9.11.4.27", 1, 65535), ("9.11.4.28", 1, 1), ("9.11.4.29", 13, 65535),
  ("9.11.4.30", 5, 65535), ("9.11.4.31", 6, 65535), ("9.11.4.32", 1, 1), ("9.11.4.33", 1, 1), ("9.11.4.34", 5, 65535), ("9.11.4.36", 6, 65535), ("9.11.4.37", 5, 65535), ("9.11.4.38", 2, 255),
  ("9.11.4.39", 3, 65535), ("9.11.4.40", 0, 255), ("9.11.4.41", 4, 65535)]

/-- The figures read in an element, the element itself first; `none` when its value part does not follow them to its last octet. -/
def SmSeen.read (x : SmSeen) : Option (List SmInstance) :=
  if !(smFigures.any (·.name == x.clause)) then none else
    match smRun x smFigures (64 * (x.content.length + 4)) (.fields (smFieldsOf smFigures x.clause)) [] [] x.content with
    | some (got, insts, []) => some (⟨x.clause, got, []⟩ :: insts)
    | _ => none
def SmSeen.instances (x : SmSeen) : List SmInstance := x.read.getD []
/-- All the fields read in the element, those of the figures inside included. -/
def SmSeen.got (x : SmSeen) : List SmGot := ((x.instances.head?).map (·.got)).getD []
/-- The clauses that give no figure and no length of their own, only the clause of another specification: 9.11.4.6 (24.008 10.5.6.3A) and 9.11.4.20 (24.301 9.9.4.28).
The reader takes their value part as it is. -/
def smCodedElsewhere : List String := ["9.11.4.6", "9.11.4.20"]
/-- The clauses that give a figure, each once. -/
def smFigureClauses : List String := (smFigures.foldl (fun l x => if l.contains x.clause then l else l ++ [x.clause]) []).filter (!smCodedElsewhere.contains ·)

end FiveG.Nas
