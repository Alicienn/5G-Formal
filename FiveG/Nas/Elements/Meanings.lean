import FiveG.Nas.Elements.Coding

/-! What the values of the elements of 24.501 9.11.4 mean, in the words of this repository, and as which value a receiver takes a value that the text leaves unused. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-- What a figure of an element means when a test holds on it: `fact` is so, or with `so := false` is not.
From: 24.501 9.11.4
Differs: FiveG.Pfcp.IeMeaning, the meanings of PFCP elements, whose tests are not those of NAS figures -/
structure SmMeaning where
  clause : String
  figure : String
  when : SmTest
  fact : String
  so : Bool := true
deriving DecidableEq

/-- The fact holds whenever the figure is there. -/
def smWhole (c fig fact : String) : List SmMeaning := [⟨c, fig, .yes, fact, true⟩]
def smIf (c fig : String) (when : SmTest) (fact : String) : List SmMeaning := [⟨c, fig, when, fact, true⟩]
/-- The flag, where it is there, says the fact when it is 1 and the contrary when it is 0. -/
def smFlag (c fig flag fact : String) (cond : SmTest := .yes) : List SmMeaning :=
  [⟨c, fig, .and cond (.set flag), fact, true⟩, ⟨c, fig, .all [cond, .present flag, .not (.set flag)], fact, false⟩]
def smFlags (c fig : String) (l : List (String × String)) (cond : SmTest := .yes) : List SmMeaning := l.flatMap fun (f, fact) => smFlag c fig f fact cond
/-- Each value of the field, where it is there, says its fact; any other value says that this fact is not so. -/
def smValues (c fig field : String) (l : List (Nat × String)) (cond : SmTest := .yes) : List SmMeaning :=
  l.flatMap fun (v, fact) => [(⟨c, fig, .all [cond, .present field, .is field v], fact, true⟩ : SmMeaning), ⟨c, fig, .all [cond, .present field, .not (.is field v)], fact, false⟩]

/-- The units of bit rates of 9.11.4.12 and 9.11.4.14, from 1 to 25. -/
def rateUnits : List (Nat × String) := [(1, "1 Kbps"), (2, "4 Kbps"), (3, "16 Kbps"), (4, "64 Kbps"), (5, "256 Kbps"), (6, "1 Mbps"), (7, "4 Mbps"), (8, "16 Mbps"), (9, "64 Mbps"),
  (10, "256 Mbps"), (11, "1 Gbps"), (12, "4 Gbps"), (13, "16 Gbps"), (14, "64 Gbps"), (15, "256 Gbps"), (16, "1 Tbps"), (17, "4 Tbps"), (18, "16 Tbps"), (19, "64 Tbps"), (20, "256 Tbps"),
  (21, "1 Pbps"), (22, "4 Pbps"), (23, "16 Pbps"), (24, "64 Pbps"), (25, "256 Pbps")]
def unitMeanings (c fig field rate : String) : List SmMeaning := smValues c fig field (rateUnits.map fun (v, u) => (v, rate ++ " counts in multiples of " ++ u))
/-- The parameters of 9.11.4.12 that 9.11.4.36 takes again, in the figure `fig` with the identifier `key`. -/
def flowParameterMeanings (c fig key : String) : List SmMeaning :=
  unitMeanings c fig "GFBR uplink unit" "the GFBR for uplink" ++ unitMeanings c fig "GFBR downlink unit" "the GFBR for downlink" ++
  unitMeanings c fig "MFBR uplink unit" "the MFBR for uplink" ++ unitMeanings c fig "MFBR downlink unit" "the MFBR for downlink" ++
  smIf c fig (.present "Averaging window") "the averaging window holds milliseconds, for uplink and downlink" ++
  smIf c fig (.and (.present "5QI") (.atLeast "5QI" 128)) "the 5QI is operator-specific" ++
  smIf c fig (.present key) "the parameter identifier names what the contents hold"

def causeNames : List (Nat × String) := [(8, "operator determined barring"), (26, "insufficient resources"), (27, "missing or unknown DNN"), (28, "unknown PDU session type"),
  (29, "user authentication or authorization failed"), (31, "request rejected, unspecified"), (32, "service option not supported"), (33, "requested service option not subscribed"),
  (35, "PTI already in use"), (36, "regular deactivation"), (37, "5GS QoS not accepted"), (38, "network failure"), (39, "reactivation requested"), (41, "semantic error in the TFT operation"),
  (42, "syntactical error in the TFT operation"), (43, "invalid PDU session identity"), (44, "semantic errors in packet filters"), (45, "syntactical error in packet filters"),
  (46, "out of LADN service area"), (47, "PTI mismatch"), (50, "PDU session type IPv4 only allowed"), (51, "PDU session type IPv6 only allowed"), (54, "PDU session does not exist"),
  (57, "PDU session type IPv4v6 only allowed"), (58, "PDU session type Unstructured only allowed"), (59, "unsupported 5QI value"), (61, "PDU session type Ethernet only allowed"),
  (67, "insufficient resources for specific slice and DNN"), (68, "not supported SSC mode"), (69, "insufficient resources for specific slice"), (70, "missing or unknown DNN in a slice"),
  (81, "invalid PTI value"), (82, "maximum data rate per UE for user-plane integrity protection is too low"), (83, "semantic error in the QoS operation"),
  (84, "syntactical error in the QoS operation"), (85, "invalid mapped EPS bearer identity"), (86, "UAS services not allowed"),
  (87, "QoS differentiation for non-3GPP device identifiers not available"), (95, "semantically incorrect message"), (96, "invalid mandatory information"),
  (97, "message type non-existent or not implemented"), (98, "message type not compatible with the protocol state"), (99, "information element non-existent or not implemented"),
  (100, "conditional IE error"), (101, "message not compatible with the protocol state"), (111, "protocol error, unspecified")]

def smMeaningsA : List SmMeaning :=
  smFlags "9.11.4.1" "9.11.4.1" [("RQoS", "the UE supports reflective QoS"), ("MH6-PDU", "the UE supports multi-homed IPv6 PDU sessions"),
    ("EPT-S1", "the UE supports the Ethernet PDN type in S1 mode"), ("TPMIC", "the UE supports the transfer of port management information containers"),
    ("APMQF", "the UE supports access performance measurements per QoS flow"), ("SDNAEPC", "the UE supports secondary DN authentication and authorization over EPC"),
    ("RTPMMII", "the UE supports (S)RTP multiplexed media identification information"), ("MPTCP", "the UE supports MPTCP with any steering mode"),
    ("MPQUIC-UDP", "the UE supports MPQUIC-UDP with any steering mode"), ("MPQUIC-IP", "the UE supports MPQUIC-IP with any steering mode"),
    ("MPQUIC-E", "the UE supports MPQUIC-E with any steering mode"), ("E8PCPDEI", "the UE supports the extended C-TAG and S-TAG PCP/DEI component types")] ++
  smValues "9.11.4.1" "9.11.4.1" "ATSSS-ST" [(0, "the steering support given is none"), (1, "the steering support given is ATSSS-LL with any steering mode allowed for it"),
    (2, "the steering support given is MPTCP with any steering mode and ATSSS-LL in active-standby only"),
    (3, "the steering support given is MPTCP with any steering mode and ATSSS-LL with any steering mode allowed for it")] ++
  smValues "9.11.4.1" "9.11.4.1" "ATSSS-LL" [(0, "the ATSSS-LL support given is none"), (1, "the ATSSS-LL support given is active-standby steering only"),
    (2, "the ATSSS-LL support given is any steering mode allowed for ATSSS-LL")] ++
  smValues "9.11.4.2" "9.11.4.2" "Cause value" (causeNames.map fun (v, n) => (v, "the cause is " ++ n)) ++
  smValues "9.11.4.3" "9.11.4.3" "APSI" [(0, "an always-on PDU session is not allowed"), (1, "an always-on PDU session is required")] ++
  smFlag "9.11.4.4" "9.11.4.4" "APSR" "an always-on PDU session is requested" ++
  smFlags "9.11.4.5" "9.11.4.5" [("SSC1", "SSC mode 1 is allowed"), ("SSC2", "SSC mode 2 is allowed"), ("SSC3", "SSC mode 3 is allowed")] ++
  smValues "9.11.4.7" "9.11.4.7" "Maximum data rate for uplink" [(0, "the uplink integrity protection rate given is 64 kbps"), (1, "the uplink integrity protection rate given is NULL"),
    (255, "the uplink integrity protection rate given is the full data rate")] ++
  smValues "9.11.4.7" "9.11.4.7" "Maximum data rate for downlink" [(0, "the downlink integrity protection rate given is 64 kbps"), (1, "the downlink integrity protection rate given is NULL"),
    (255, "the downlink integrity protection rate given is the full data rate")] ++
  smWhole "9.11.4.8" "mapped EPS bearer context" "its EPS bearer identity is coded as in 24.301 9.3.2" ++
  smValues "9.11.4.8" "mapped EPS bearer context" "Operation code" [(1, "a new EPS bearer is created"), (2, "an existing EPS bearer is deleted"), (3, "an existing EPS bearer is modified")] ++
  smFlag "9.11.4.8" "mapped EPS bearer context" "E bit" "the parameters list is included" (.is "Operation code" 1) ++
  smValues "9.11.4.8" "mapped EPS bearer context" "E bit" [(0, "the parameters extend those given before"), (1, "the parameters replace all those given before")] (.is "Operation code" 3) ++
  smValues "9.11.4.8" "EPS parameter" "EPS parameter identifier" [(1, "the parameter is mapped EPS QoS parameters, its length and contents coded as in 24.301 9.9.4.3"),
    (2, "the parameter is mapped extended EPS QoS parameters, its length and contents coded as in 24.301 9.9.4.30"),
    (3, "the parameter is a traffic flow template, its length and contents coded from octet 2 as in 24.008 figure 10.5.144"),
    (4, "the parameter is an APN-AMBR, its length and contents coded as in 24.301 9.9.4.2"),
    (5, "the parameter is an extended APN-AMBR, its length and contents coded as in 24.301 9.9.4.29")] ++
  smWhole "9.11.4.9" "9.11.4.9" "the UE supports at most this number of packet filters of signalled QoS rules for the session" ++
  smValues "9.11.4.10" "9.11.4.10" "PDU session type value" [(1, "the address information is an IPv4 address"),
    (2, "the address information is an interface identifier for the IPv6 link local address"),
    (3, "the address information is an interface identifier for the IPv6 link local address, then an IPv4 address")] ++
  smFlag "9.11.4.10" "9.11.4.10" "SI6LLA" "the SMF's IPv6 link local address follows" ++
  smValues "9.11.4.11" "9.11.4.11" "PDU session type value" [(1, "the PDU session type is IPv4"), (2, "the PDU session type is IPv6"), (3, "the PDU session type is IPv4v6"),
    (4, "the PDU session type is Unstructured"), (5, "the PDU session type is Ethernet")] ++
  smIf "9.11.4.12" "QoS flow description" (.is "QFI" 0) "no QoS flow identifier is assigned" ++
  smValues "9.11.4.12" "QoS flow description" "Operation code" [(1, "a new QoS flow description is created"), (2, "an existing QoS flow description is deleted"),
    (3, "an existing QoS flow description is modified")] ++
  smIf "9.11.4.12" "QoS flow description" (.and (.is "Operation code" 1) (.is "E bit" 1)) "the parameters list is included" ++
  [⟨"9.11.4.12", "QoS flow description", .and (.is "Operation code" 2) (.is "E bit" 0), "the parameters list is included", false⟩] ++
  smValues "9.11.4.12" "QoS flow description" "E bit" [(0, "the parameters extend those given before"), (1, "the parameters replace all those given before")] (.is "Operation code" 3) ++
  smValues "9.11.4.12" "QoS flow parameter" "Parameter identifier" [(1, "the parameter is a 5QI"), (2, "the parameter is the GFBR for uplink"), (3, "the parameter is the GFBR for downlink"),
    (4, "the parameter is the MFBR for uplink"), (5, "the parameter is the MFBR for downlink"), (6, "the parameter is the averaging window"),
    (7, "the parameter is an EPS bearer identity, coded in its high half as in 24.301 9.3.2")] ++
  flowParameterMeanings "9.11.4.12" "QoS flow parameter" "Parameter identifier" ++
  smIf "9.11.4.13" "QoS rule" (.is "QoS rule identifier" 0) "no QoS rule identifier is assigned" ++
  smIf "9.11.4.13" "QoS rule" (.present "QoS rule precedence") "a higher precedence value gives the rule a lower precedence among all rules of the session" ++
  smFlag "9.11.4.13" "QoS rule" "Segregation" "the UE asks the network to bind the flows of the rule to a dedicated QoS flow" fromUe ++
  smIf "9.11.4.13" "QoS rule" (.and (.present "QFI") (.is "QFI" 0)) "no QoS flow identifier is assigned" ++
  smFlag "9.11.4.13" "QoS rule" "DQR" "the QoS rule is the default QoS rule" ++
  smValues "9.11.4.13" "QoS rule" "Rule operation code" [(1, "a new QoS rule is created"), (2, "an existing QoS rule is deleted"), (3, "packet filters are added to an existing QoS rule"),
    (4, "all packet filters of an existing QoS rule are replaced"), (5, "packet filters of an existing QoS rule are deleted"),
    (6, "an existing QoS rule is modified without its packet filters")]

/-- The meanings of a packet filter of 9.11.4.13, for the element of the clause `c`. -/
def filterMeanings (c : String) : List SmMeaning :=
  smValues c "packet filter" "Packet filter direction" [(1, "the filter applies downlink only"), (2, "the filter applies uplink only"), (3, "the filter applies in both directions")] ++
  smWhole c "packet filter" "local names the UE and remote an external network entity, and the valid combinations of component types are those of 23.501" ++
  smIf c "packet filter" (.and (.is "Packet filter direction" 3) (.has componentType 0x81)) "the destination MAC address is the remote one" ++
  smIf c "packet filter" (.and (.is "Packet filter direction" 3) (.has componentType 0x82)) "the source MAC address is the local one" ++
  smIf c "packet filter" (.and (.is "Packet filter direction" 3) (.has componentType 0x88)) "the destination MAC address range is the remote one" ++
  smIf c "packet filter" (.and (.is "Packet filter direction" 3) (.has componentType 0x89)) "the source MAC address range is the local one" ++
  smFlags c "packet filter component" [("PCP indicator", "a PCP is given"), ("DEI indicator", "a DEI is given")] ++
  smFlags c "media identification entry" [("SSRCPI", "an SSRC is included"), ("PTPI", "a payload type is included"), ("MITPI", "a MID identification-tag is included"),
    ("RSHEMPI", "an RTP SDES header extension id for MID is included"), ("RPTPI", "an RTCP packet type is included")]

def smMeaningsB : List SmMeaning :=
  filterMeanings "9.11.4.13" ++ filterMeanings "9.11.4.37" ++
  unitMeanings "9.11.4.14" "9.11.4.14" "Unit for Session-AMBR for downlink" "the session AMBR for downlink" ++
  unitMeanings "9.11.4.14" "9.11.4.14" "Unit for Session-AMBR for uplink" "the session AMBR for uplink" ++
  smValues "9.11.4.16" "9.11.4.16" "SSC mode value" [(1, "the SSC mode is SSC mode 1"), (2, "the SSC mode is SSC mode 2"), (3, "the SSC mode is SSC mode 3")] ++
  smFlags "9.11.4.17" "9.11.4.17" [("RATC", "the UE may not re-attempt the procedure in S1 mode"), ("EPLMNC", "the UE may not re-attempt the procedure in an equivalent PLMN or SNPN")] ++
  smFlags "9.11.4.18" "9.11.4.18" [("EPT-S1", "the network supports the Ethernet PDN type in S1 mode"), ("NAPS", "the network supports non-3GPP access path switching")] ++
  smFlags "9.11.4.21" "9.11.4.21" [("ABO", "the back-off timer applies in all PLMNs or all equivalent SNPNs, not only the registered one"),
    ("CATBO", "the back-off timer applies in the current access type only, not in both")] ++
  smIf "9.11.4.23" "9.11.4.23" (.is "CPOI" 1) "the session can be used for control plane CIoT 5GS optimization only" ++
  smFlags "9.11.4.24" "9.11.4.24" [("P0x0002", "ROHC profile 0x0002 is supported"), ("P0x0003", "ROHC profile 0x0003 is supported"), ("P0x0004", "ROHC profile 0x0004 is supported"),
    ("P0x0006", "ROHC profile 0x0006 is supported"), ("P0x0102", "ROHC profile 0x0102 is supported"), ("P0x0103", "ROHC profile 0x0103 is supported"),
    ("P0x0104", "ROHC profile 0x0104 is supported")] ++
  smIf "9.11.4.24" "9.11.4.24" (.setCount ["P0x0002", "P0x0003", "P0x0004", "P0x0006", "P0x0102", "P0x0103", "P0x0104"] 0 0) "only the No Compression profile is supported" ++
  smWhole "9.11.4.24" "9.11.4.24" "MAX_CID is the one of 36.323" ++
  smValues "9.11.4.24" "9.11.4.24" "Additional header compression context parameters type" [(0, "the container is for profile 0x0000"), (1, "the container is for profile 0x0002"),
    (2, "the container is for profile 0x0003"), (3, "the container is for profile 0x0004"), (4, "the container is for profile 0x0006"), (5, "the container is for profile 0x0102"),
    (6, "the container is for profile 0x0103"), (7, "the container is for profile 0x0104"), (8, "the container is for another profile")] ++
  smWhole "9.11.4.26" "9.11.4.26" "the residence time is coded as the correctionField of IEEE 1588-2019, lowest bit first" ++
  smValues "9.11.4.28" "9.11.4.28" "CID Length" [(0, "Ethernet header compression is not used"), (1, "the CID field has 7 bits"), (2, "the CID field has 15 bits")] ++
  smValues "9.11.4.29" "remote UE context" "Remote UE ID type" [(1, "the remote UE identity is a UP-PRUK ID"), (2, "the remote UE identity is a CP-PRUK ID"),
    (3, "the remote UE identity is an IMEI"), (4, "the remote UE identity is an IMEISV")] ++
  smValues "9.11.4.29" "remote UE context" "Remote UE ID format" [(0, "the remote UE identity is a NAI"), (1, "the remote UE identity is a 64-bit string")] ++
  smIf "9.11.4.29" "remote UE context" (.and (.among "Remote UE ID type" [1, 2]) (.is "Remote UE ID format" 0)) "the identity is the PRUK ID in the NAI format of 23.003, as UTF-8" ++
  smIf "9.11.4.29" "remote UE context" (.and (.is "Remote UE ID type" 1) (.is "Remote UE ID format" 1)) "the identity is the UP-PRUK ID as a binary 64-bit string" ++
  smIf "9.11.4.29" "remote UE context" (.among "Remote UE ID type" [3, 4]) "the identity is coded as a 5GS mobile identity from its fourth octet" ++
  smValues "9.11.4.29" "remote UE context" "Protocol used by remote UE" [(0, "the remote UE uses no IP"), (1, "the remote UE uses IPv4"), (2, "the remote UE uses IPv6"),
    (4, "the remote UE uses Unstructured"), (5, "the remote UE uses Ethernet")] ++
  smFlags "9.11.4.29" "remote UE context" [("TPRI4I", "a TCP port range for IPv4 follows"), ("UPRI4I", "a UDP port range for IPv4 follows")] ++
  smIf "9.11.4.29" "remote UE context" (.present "HPLMN ID") "the HPLMN ID is coded as the value part of the PLMN ID of 24.554 11.3.33 from its second octet" ++
  smValues "9.11.4.30" "multicast MBS session information" "Type of multicast MBS session ID" [(1, "the session is named by a TMGI"),
    (2, "the session is named by a source specific IPv4 multicast address"), (3, "the session is named by a source specific IPv6 multicast address")] ++
  smValues "9.11.4.30" "multicast MBS session information" "MBS operation" [(1, "the UE asks to join the session"), (2, "the UE asks to leave the session")] ++
  smIf "9.11.4.30" "multicast MBS session information" (.present "TMGI") "the TMGI is coded as in 24.008 10.5.6.13 from its octet 2" ++
  smValues "9.11.4.31" "received MBS information" "MD" [(1, "the decision is an MBS service area update"), (2, "the decision is that the join is accepted"),
    (3, "the decision is that the join is rejected"), (4, "the decision is that the UE is removed from the session"), (5, "the decision is an MBS security information update")] ++
  smValues "9.11.4.31" "received MBS information" "MSAI" [(0, "no MBS service area is given"), (1, "the MBS service area is given as an MBS TAI list"),
    (2, "the MBS service area is given as an NR CGI list"), (3, "the MBS service area is given as an MBS TAI list and an NR CGI list")] ++
  smValues "9.11.4.31" "received MBS information" "Rejection cause" [(0, "the reason given is no additional information"), (1, "the reason given is insufficient resources"),
    (2, "the reason given is that the user may not use the MBS service"), (3, "the reason given is that the session has not started or will not start soon"),
    (4, "the reason given is that the user is outside the local MBS service area"), (5, "the reason given is that no session context is found"),
    (6, "the reason given is that the session is released")] (.among "MD" [3, 4]) ++
  smFlags "9.11.4.31" "received MBS information" [("IPAE", "source and destination IP addresses are included"), ("MSCI", "an MBS security container is included")] ++
  smValues "9.11.4.31" "received MBS information" "MTI" [(0, "no MBS timer is included"), (1, "an MBS start time is included"), (2, "an MBS back-off timer is included")] ++
  smValues "9.11.4.31" "received MBS information" "IPAT" [(0, "the addresses are IPv4"), (1, "the addresses are IPv6")] (.set "IPAE") ++
  smWhole "9.11.4.31" "received MBS information" "the TMGI is coded as in 24.008 10.5.6.13 from its octet 2" ++
  smIf "9.11.4.31" "received MBS information" (.present "MBS TAI list") "the MBS TAI list is coded as a 5GS tracking area identity list from its octet 2" ++
  smIf "9.11.4.31" "received MBS information" (.present "MBS start time") "the MBS start time is coded as octets 2 to 7 of 24.008 10.5.3.9" ++
  smIf "9.11.4.31" "received MBS information" (.present "MBS back-off timer") "the MBS back-off timer is coded as octet 3 of 24.008 10.5.7.4a" ++
  smWhole "9.11.4.31" "NR CGI" "the NR Cell ID is that of 38.413 9.3.1.7, the MCC is coded as in E.212 annex A and the MNC in BCD" ++
  smFlag "9.11.4.31" "MBS security keys set" "MTKI" "an MTK ID and an encrypted MTK are included" ++
  smWhole "9.11.4.31" "MBS security keys set" "the key domain ID, MSK ID, MSK, MTK ID and encrypted MTK are those of 33.246" ++
  smValues "9.11.4.33" "9.11.4.33" "RSN" [(0, "the RSN is v1"), (1, "the RSN is v2")]

def smMeaningsC : List SmMeaning :=
  smValues "9.11.4.34" "9.11.4.34" "Type of ECS address" [(0, "the ECS address is an IPv4 address"), (1, "the ECS address is an IPv6 address coded as in RFC 4291"),
    (2, "the ECS address is an FQDN coded as in 23.003 19.4.2, after its length"), (15, "the type of the ECS address is unspecified")] ++
  smValues "9.11.4.34" "9.11.4.34" "Type of spatial validity condition" [(0, "there is no spatial validity condition"), (1, "the spatial validity condition is a geographical service area"),
    (2, "the spatial validity condition is a tracking area"), (3, "the spatial validity condition is country-wide")] ++
  smFlags "9.11.4.34" "9.11.4.34" [("EAMI", "ECS authentication methods follow"), ("ESPILI", "an ECS supported PLMNs information list follows"),
    ("TLSCSCI", "TLS with client and server certificates is supported"), ("TLSAI", "TLS with AKMA is supported"), ("TLSGI", "TLS with GBA is supported")] ++
  smWhole "9.11.4.34" "geographical service area" "the area is given by geographical descriptions of 23.032" ++
  smWhole "9.11.4.34" "tracking area" "the TAI is coded as in 9.11.3.8 from its octet 2" ++
  smWhole "9.11.4.34" "country" "the MCC is that of E.212 annex A, first digit in the low half" ++
  smWhole "9.11.4.34" "supported PLMN contents" "the PLMN identity is coded as octets 3 to 5 of figure 9.11.3.85.1, for which the ECS can give EDN configuration information" ++
  smWhole "9.11.4.34" "ECSP information" "the ECSP identifier is a UTF-8 string" ++
  smWhole "9.11.4.36" "N3QAI" "the parameters apply to the QoS flows of its list" ++
  smValues "9.11.4.36" "N3QAI parameter" "N3QAI parameter identifier" [(1, "the parameter is a 5QI"), (2, "the parameter is the GFBR for uplink"), (3, "the parameter is the GFBR for downlink"),
    (4, "the parameter is the MFBR for uplink"), (5, "the parameter is the MFBR for downlink"), (6, "the parameter is the averaging window"),
    (7, "the parameter is the resource type, coded as in 24.502 table 9.3.1.1-2"), (8, "the parameter is the priority level, coded as in 24.502 table 9.3.1.1-2"),
    (9, "the parameter is the packet delay budget, coded as in 24.502 table 9.3.1.1-2"), (10, "the parameter is the packet error rate, coded as in 24.502 table 9.3.1.1-2"),
    (11, "the parameter is the maximum data burst volume, coded as in 24.502 table 9.3.1.1-2"),
    (12, "the parameter is the maximum packet loss rate for downlink, coded as in 24.502 table 9.3.1.1-2"),
    (13, "the parameter is the maximum packet loss rate for uplink, coded as in 24.502 table 9.3.1.1-2"), (14, "the parameter is the ARP, priority level 1 the highest"),
    (15, "the parameter is the periodicity, in microseconds")] ++
  flowParameterMeanings "9.11.4.36" "N3QAI parameter" "N3QAI parameter identifier" ++
  smWhole "9.11.4.37" "non-3GPP delay budget" "the delay budget counts in units of 0.5 ms" ++
  smFlags "9.11.4.37" "non-3GPP delay budget" [("QFIPI", "QoS flow identifiers follow"), ("PFPI", "a packet filter list follows")] ++
  smWhole "9.11.4.38" "URSP rule enforcement report" "the identifiers are the connection capabilities of one URSP rule, coded as in 24.526 table 5.2.1" ++
  smWhole "9.11.4.39" "protocol description" "the entry belongs to the QoS rule of its QRI" ++
  smValues "9.11.4.39" "protocol description" "Transport Protocol" [(1, "the media flow uses RTP"), (2, "the media flow uses SRTP")] ++
  smFlags "9.11.4.39" "protocol description" [("HEIPI", "an RTP header extension type and id follow"), ("PILPI", "an RTP payload information list follows")] ++
  smIf "9.11.4.39" "protocol description" (.is "RTP header extension type" 1) "the header extension is the one for PDU Set Marking of 26.522" ++
  smValues "9.11.4.39" "RTP payload information" "RTP payload format" [(1, "the payload format is the one for H.264/AVC of 26.522"), (2, "the payload format is the one for H.265/HEVC of 26.522")] ++
  smValues "9.11.4.41" "9.11.4.41" "PDU session type value" [(1, "the connection information is for IPv4"), (2, "the connection information is for IPv6"),
    (3, "the connection information is for IPv4v6"), (5, "the connection information is for Ethernet")] ++
  smWhole "9.11.4.41" "non-3GPP device information" "the device identifier is structured as 23.003 says" ++
  smFlag "9.11.4.41" "non-3GPP device information" "I4API" "an IPv4 address is included" (.is "PDU session type value" 1) ++
  smIf "9.11.4.41" "non-3GPP device information" (.not (.any [.present "I4API", .present "I6ATI", .present "VTPI"])) "the UE asks to suspend QoS differentiation for the device" ++
  smValues "9.11.4.41" "non-3GPP device information" "I4API" [(0, "the IPv4 address of the PDU session applies")] (.is "PDU session type value" 1) ++
  smValues "9.11.4.41" "non-3GPP device information" "I4API" [(0, "no IPv4 address applies"), (1, "an applicable IPv4 address is included"),
    (2, "the IPv4 address of the PDU session applies")] (.is "PDU session type value" 3) ++
  smValues "9.11.4.41" "non-3GPP device information" "I6ATI" [(0, "an IPv6 address is included"), (1, "an IPv6 prefix is included")] ++
  smValues "9.11.4.41" "non-3GPP device information" "I6APPI" [(0, "no IPv6 address or prefix is included"), (1, "an IPv6 address is included"), (2, "an IPv6 prefix is included")] ++
  smFlags "9.11.4.41" "non-3GPP device information" [("I4PRPI", "IPv4 port ranges are included"), ("I6PRPI", "IPv6 port ranges are included"), ("VTPI", "a VLAN tag ID is included")]

/-- The elements that carry something defined elsewhere, or a plain identity. -/
def smMeaningsD : List SmMeaning :=
  smWhole "9.11.4.6" "9.11.4.6" "the extended protocol configuration options are coded as in 24.008 10.5.6.3A" ++
  smWhole "9.11.4.15" "9.11.4.15" "the DN-specific identity of the UE is a NAI of RFC 7542, as a UTF-8 string" ++
  smWhole "9.11.4.20" "9.11.4.20" "the serving PLMN rate control is coded as in 24.301 9.9.4.28" ++
  smWhole "9.11.4.22" "9.11.4.22" "the contents of the ATSSS container are those of 24.193" ++
  smWhole "9.11.4.25" "9.11.4.25" "the address is the MAC address of the DS-TT Ethernet port of the session, the lowest bit of its first octet in bit 1 of the first octet" ++
  smWhole "9.11.4.27" "9.11.4.27" "the container is a port management service message of 24.539 clause 8" ++
  smValues "9.11.4.32" "9.11.4.32" "PDU session pair ID" ((List.range 7).map fun v => (v, "the PDU session pair ID is " ++ toString v)) ++
  smWhole "9.11.4.40" "ECN marking entry" "the entry is the QRI, as in 9.11.4.13, of a QoS rule for which the 5G-RG is to perform ECN marking for L4S"

def smMeanings : List SmMeaning := smMeaningsA ++ smMeaningsB ++ smMeaningsC ++ smMeaningsD

/-- A node says, of the elements of a clause in what it wrote last, whether a fact was so; a meaning of the table is about this fact and holds on a figure read in such an element.
From: 24.501 9.11.4 -/
structure SmMeant where
  meaning : SmMeaning
  said : Bool
deriving DecidableEq

def smMeantBy (es : List Event) : List (Nat × SmMeant) := (smEvents es).flatMap fun (n, e) => match e with
  | .meant last c f b => (last.filter (·.clause == c)).flatMap fun x => x.instances.flatMap fun i =>
      (smMeanings.filter fun m => m.clause == c && m.figure == i.figure && m.fact == f && m.when.holds x (i.got ++ i.inherited) false).map fun m => (n, ⟨m, b⟩)
  | _ => []

/-- What the values of an element of 9.11.4 stand for is so when a node writes it: a flag says what it names, a value what its table gives it, a cause the reason it names, a unit what a
rate counts in, an identifier what a parameter holds and where its coding is given, and a field coded by another specification is coded as that one says. A value that says the contrary
makes the fact not so. -/
abbrev smElementsMeanWhatTheTextSays : Rule SmMeant where
  sources := smDefiningClauses
  strength := .must
  actors := ["UE", "network"]
  applies x := x.meaning ∈ smMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"9.11.4.1", "9.11.4.1", .and .yes (.set "RQoS"), "the UE supports reflective QoS", true⟩, true⟩
  broken := ⟨⟨"9.11.4.1", "9.11.4.1", .and .yes (.set "RQoS"), "the UE supports reflective QoS", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smElementsMeanWhatTheTextSays.watch : Watch smElementsMeanWhatTheTextSays where read := smMeantBy

/-! ## Values the text leaves unused -/

/-- A value of a field that the text leaves unused, and the value as which a receiver takes it. `byUe`: only a UE receiver (`some true`), only the network (`some false`), or any.
From: 24.501 9.11.4.2, 24.501 9.11.4.7, 24.501 9.11.4.11, 24.501 9.11.4.12, 24.501 9.11.4.14, 24.501 9.11.4.16, 24.501 9.11.4.28, 24.501 9.11.4.31, 24.501 9.11.4.36
Differs: FiveG.Pfcp.LaterValue, the values that PFCP keeps for later, without the side of the receiver -/
structure SmUnusedValue where
  clause : String
  field : String
  written : List Nat
  taken : Nat
  byUe : Option Bool := none
deriving DecidableEq

def otherCauses : List Nat := (List.range 256).filter fun v => !(causeNames.map (·.1)).contains v
def unitRows (c : String) (fields : List String) : List SmUnusedValue :=
  fields.flatMap fun f => [⟨c, f, [0], 1, none⟩, ⟨c, f, (List.range 230).map (· + 26), 25, none⟩]
def flowUnits : List String := ["GFBR uplink unit", "GFBR downlink unit", "MFBR uplink unit", "MFBR downlink unit"]

def smUnusedValues : List SmUnusedValue := [
  ⟨"9.11.4.2", "Cause value", otherCauses, 31, some true⟩, ⟨"9.11.4.2", "Cause value", otherCauses, 111, some false⟩,
  ⟨"9.11.4.7", "Maximum data rate for uplink", (List.range 254).map (· + 2), 0, none⟩, ⟨"9.11.4.7", "Maximum data rate for downlink", (List.range 254).map (· + 2), 0, none⟩,
  ⟨"9.11.4.11", "PDU session type value", [0, 6], 3, none⟩,
  ⟨"9.11.4.16", "SSC mode value", [4], 1, some false⟩, ⟨"9.11.4.16", "SSC mode value", [5], 2, some false⟩, ⟨"9.11.4.16", "SSC mode value", [6], 3, some false⟩,
  ⟨"9.11.4.28", "CID Length", [3], 1, none⟩,
  ⟨"9.11.4.31", "MD", [6, 7], 0, none⟩, ⟨"9.11.4.31", "Rejection cause", [7], 0, none⟩, ⟨"9.11.4.31", "MTI", [3], 0, none⟩] ++
  unitRows "9.11.4.12" flowUnits ++ unitRows "9.11.4.36" flowUnits ++ unitRows "9.11.4.14" ["Unit for Session-AMBR for downlink", "Unit for Session-AMBR for uplink"]

/-- A node took a value of a field of an element that it received as another one.
From: 24.501 9.11.4 -/
structure SmTaken where
  byUe : Bool
  clause : String
  field : String
  written : Nat
  taken : Nat
deriving DecidableEq

def SmTaken.unused (x : SmTaken) : Option SmUnusedValue :=
  smUnusedValues.find? fun u => u.clause == x.clause && u.field == x.field && u.written.contains x.written && (u.byUe.map (· == x.byUe)).getD true
def smTakenBy (es : List Event) : List (Nat × SmTaken) := (smEvents es).filterMap fun (n, e) => match e with
  | .took u c f w t => some (n, ⟨u, c, f, w, t⟩)
  | _ => none

/-- A receiver takes a value that the text leaves unused as the text says: a UE an unknown 5GSM cause as request rejected, unspecified, and the network as protocol error, unspecified;
an unknown maximum data rate for integrity protection as 64 kbps; a PDU session type 0 or 6 as IPv4v6; the network an SSC mode 4, 5 or 6 as SSC mode 1, 2 or 3; a CID length 3 as 7 bits;
an unused MBS decision, rejection cause or MBS timer indication as 0; a bit rate unit 0 as 1 Kbps and a unit above 25 as 256 Pbps, in QoS flow descriptions, N3QAI and session AMBR. -/
abbrev smUnusedValuesAreTakenAsTold : Rule SmTaken where
  sources := [⟨"24.501", "9.11.4.2"⟩, ⟨"24.501", "9.11.4.7"⟩, ⟨"24.501", "9.11.4.11"⟩, ⟨"24.501", "9.11.4.12"⟩, ⟨"24.501", "9.11.4.14"⟩, ⟨"24.501", "9.11.4.16"⟩, ⟨"24.501", "9.11.4.28"⟩, ⟨"24.501", "9.11.4.31"⟩, ⟨"24.501", "9.11.4.36"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.unused.isSome = true
  demands x := x.unused.map (·.taken) = some x.taken
  respected := ⟨false, "9.11.4.16", "SSC mode value", 5, 2⟩
  broken := ⟨false, "9.11.4.16", "SSC mode value", 5, 5⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smUnusedValuesAreTakenAsTold.watch : Watch smUnusedValuesAreTakenAsTold where read := smTakenBy

end FiveG.Nas
