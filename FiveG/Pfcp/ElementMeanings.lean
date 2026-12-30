import FiveG.Pfcp.ElementCoding

/-! What the values of the information elements of 29.244 8.2.1 to 8.2.75 mean, in the words of this repository, and how a receiver takes the values that this release keeps for later. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- What an element means when a test holds on it: `fact` is so, or with `so := false` is not.
From: 29.244 8.2.1 -/
structure IeMeaning where
  clause : String
  type : Nat
  figure : String := ""
  when : IeTest
  fact : String
  so : Bool := true
deriving DecidableEq

def mWhole (clause : String) (type : Nat) (fact : String) : List IeMeaning := [⟨clause, type, "", .yes, fact, true⟩]
/-- The flag says the fact when it is 1, the contrary when it is 0. -/
def mFlag (clause : String) (type : Nat) (flag fact : String) (figure : String := "") : List IeMeaning := [⟨clause, type, figure, .set flag, fact, true⟩, ⟨clause, type, figure, .not (.set flag), fact, false⟩]
def mFlags (clause : String) (type : Nat) (l : List (String × String)) (figure : String := "") : List IeMeaning := l.flatMap fun (f, fact) => mFlag clause type f fact figure
/-- Each value of the field says its fact, and that the facts of the other values are not so. -/
def mValues (clause : String) (type : Nat) (field : String) (l : List (Nat × String)) : List IeMeaning :=
  l.flatMap fun (v, fact) => (⟨clause, type, "", .is field v, fact, true⟩ : IeMeaning) :: (l.filter (·.1 != v)).map fun (w, _) => ⟨clause, type, "", .is field w, fact, false⟩
def mIf (clause : String) (type : Nat) (when : IeTest) (fact : String) : List IeMeaning := [⟨clause, type, "", when, fact, true⟩]
def ntpTime (clause : String) (type : Nat) : List IeMeaning := mWhole clause type "it is a UTC time, in seconds, as the first four octets of an NTP timestamp"
def timerUnits (clause : String) (type : Nat) : List IeMeaning :=
  mValues clause type "Timer unit" [(0, "the timer counts steps of 2 seconds"), (1, "the timer counts steps of 1 minute"), (2, "the timer counts steps of 10 minutes"), (3, "the timer counts steps of 1 hour"),
    (4, "the timer counts steps of 10 hours"), (7, "the timer is infinite")] ++ mIf clause type (.and (.is "Timer unit" 0) (.is "Timer value" 0)) "the timer is stopped"
def rateUnits (field : String) : List IeMeaning :=
  mValues "8.2.63" 94 field [(0, "the rate is per minute"), (1, "the rate is per 6 minutes"), (2, "the rate is per hour"), (3, "the rate is per day"), (4, "the rate is per week")] |>.map fun m => { m with fact := field ++ ": " ++ m.fact }
/-- Features, by octet (from 1 for octet 5), bit and name. -/
def upFeatureNames : List (Nat × Nat × String) := [(1, 1, "BUCP"), (1, 2, "DDND"), (1, 3, "DLBD"), (1, 4, "TRST"), (1, 5, "FTUP"), (1, 6, "PFDM"), (1, 7, "HEEU"), (1, 8, "TREU"),
  (2, 1, "EMPU"), (2, 2, "PDIU"), (2, 3, "UDBC"), (2, 4, "QUOAC"), (2, 5, "TRACE"), (2, 6, "FRRT"), (2, 7, "PFDE"), (2, 8, "EPFAR"), (3, 1, "DPDRA"), (3, 2, "ADPDP"), (3, 3, "UEIP"), (3, 4, "SSET"),
  (3, 5, "MNOP"), (3, 6, "MTE"), (3, 7, "BUNDL"), (3, 8, "GCOM"), (4, 1, "MPAS"), (4, 2, "RTTL"), (4, 3, "VTIME"), (4, 4, "NORP"), (4, 5, "IPTV"), (4, 6, "IP6PL"), (4, 7, "TSN"), (4, 8, "MPTCP"),
  (5, 1, "ATSSS-LL"), (5, 2, "QFQM"), (5, 3, "GPQM"), (5, 4, "MT-EDT"), (5, 5, "CIOT"), (5, 6, "ETHAR"), (5, 7, "DDDS"), (5, 8, "RDS"), (6, 1, "RTTWP"), (6, 2, "QUASF"), (6, 3, "NSPOC"), (6, 4, "L2TP"),
  (6, 5, "UPBER"), (6, 6, "RESPS"), (6, 7, "IPREP"), (6, 8, "DNSTS"), (7, 1, "DRQOS"), (7, 2, "MBSN4"), (7, 3, "PSUPRM"), (7, 4, "EPPPI"), (7, 5, "RATP"), (7, 6, "UPIDP"), (7, 7, "AFSFC"),
  (7, 8, "MPQUIC-UDP"), (8, 1, "REDSM"), (8, 2, "DBDM"), (8, 3, "TSCTS"), (8, 4, "DRTSC"), (8, 5, "N6JEDB"), (8, 6, "QMCON"), (8, 7, "DETNET"), (8, 8, "EML4S"), (9, 1, "PDUSM"), (9, 2, "CN-TL"),
  (9, 3, "QMDRM"), (9, 4, "EDBNC"), (9, 5, "MT-SDT"), (9, 6, "UPSBIES"), (9, 7, "UMN6IP"), (9, 8, "UN6TU"), (10, 1, "MBSCH"), (10, 2, "UN6DM"), (10, 3, "NATPUB"), (10, 4, "USHPH"), (10, 5, "MPQUIC-IP"),
  (10, 6, "MPQUIC-E"), (10, 7, "DYNTR"), (10, 8, "MUXMF"), (11, 1, "CONUDP"), (11, 2, "MOQ"), (11, 3, "ULM"), (11, 4, "PSITLM"), (11, 5, "UDPOPT"), (11, 6, "QMABR"), (11, 7, "PAPFD")]
def cpFeatureNames : List (Nat × Nat × String) := [(1, 1, "LOAD"), (1, 2, "OVRL"), (1, 3, "EPFAR"), (1, 4, "SSET"), (1, 5, "BUNDL"), (1, 6, "MPAS"), (1, 7, "ARDR"), (1, 8, "UIAUR"),
  (2, 1, "PSUCC"), (2, 2, "RPGUR"), (2, 3, "PAPFD")]
/-- Each bit of a bitmask of features: the function supports the feature that Table 8.2.25-1 or 8.2.58-1 describes under this name. -/
def mFeatures (clause : String) (type : Nat) (who : String) (l : List (Nat × Nat × String)) : List IeMeaning :=
  l.flatMap fun (o, b, n) => [⟨clause, type, "", .bit "Supported-Features" o b, who ++ " supports " ++ n, true⟩, ⟨clause, type, "", .not (.bit "Supported-Features" o b), who ++ " supports " ++ n, false⟩]
/-- The bit 8 of octet 5 of a rule ID. -/
def mPredefined (clause : String) (type : Nat) (field : String) : List IeMeaning :=
  [⟨clause, type, "", .bit field 1 8, "the rule is predefined in the UP function", true⟩, ⟨clause, type, "", .not (.bit field 1 8), "the rule is predefined in the UP function", false⟩]
def accepted : String := "the request is accepted"

def ieMeanings : List IeMeaning :=
  -- 8.2.1
  mIf "8.2.1" 19 (.and (.atLeast "Cause value" 1) (.atMost "Cause value" 63)) accepted ++ [⟨"8.2.1", 19, "", .atLeast "Cause value" 64, accepted, false⟩] ++
  mValues "8.2.1" 19 "Cause value" [(1, "the request is accepted with success"), (2, "the UP function has more usage reports to send"), (3, "the request is accepted in part"),
    (64, "the request is rejected for no specific reason"), (65, "the session that the F-SEID names is unknown"), (66, "a mandatory element is missing"), (67, "a conditional element is missing"),
    (68, "an element has a wrong length"), (69, "a mandatory element is wrong"), (70, "no forwarding policy with this identifier is configured"), (71, "the way of allocating the F-TEID clashes with the one in use"),
    (72, "there is no PFCP association with the sender"), (73, "a rule could not be stored and applied"), (74, "the node is congested"), (75, "resources are missing for now"),
    (76, "a feature or service asked for is not supported"), (77, "the system has failed"), (78, "the request is to go to another SMF"), (79, "all the UE addresses to allocate are taken"),
    (80, "a predefined rule is unknown"), (81, "an Application ID is unknown"), (82, "an L2TP tunnel could not be set up"), (83, "an L2TP session could not be set up"),
    (84, "the L2TP tunnel is released"), (85, "the L2TP session is released"), (86, "a resource given to restore a session cannot be used"), (87, "the authentication of the L2TP tunnel failed"),
    (88, "the authentication of the L2TP session failed"), (89, "the LNS cannot be reached"), (90, "a PFD Contents has a syntax error"), (91, "a PFD Contents has a semantic error"),
    (92, "the Application ID whose PFDs are to be removed is unknown")] ++
  -- 8.2.2, 8.2.24
  mValues "8.2.2" 20 "Interface value" [(0, "packets come in from the Access side"), (1, "packets come in from the Core side"), (2, "packets come in from the SGi-LAN or N6-LAN"),
    (3, "packets come in from the CP function"), (4, "packets come in from inside the 5G VN")] ++
  mValues "8.2.24" 42 "Interface value" [(0, "packets go out to the Access side"), (1, "packets go out to the Core side"), (2, "packets go out to the SGi-LAN or N6-LAN"),
    (3, "packets go out to the CP function"), (4, "packets go out to an LI function"), (5, "packets go out inside the 5G VN")] ++
  -- 8.2.3
  mFlags "8.2.3" 21 [("V4", "the F-TEID has or asks for an IPv4 address"), ("V6", "the F-TEID has or asks for an IPv6 address"), ("CH", "the UP function is to allocate the F-TEID"),
    ("CHID", "PDRs with the same CHOOSE ID get the same F-TEID")] ++
  mWhole "8.2.4" 22 "it identifies a network instance of the UP function" ++
  -- 8.2.5
  mFlags "8.2.5" 23 [("FD", "the filter has a flow description"), ("TTC", "the filter has a ToS or Traffic Class"), ("SPI", "the filter has an IPsec security parameter index"),
    ("FL", "the filter has an IPv6 flow label"), ("BID", "the filter is bidirectional"), ("SMMII", "the filter identifies multiplexed media")] ++
  mFlags "8.2.5" 23 [("SSRCPI", "the instance matches on the SSRC"), ("PTPI", "the instance matches on the payload type"), ("MIDPI", "the instance matches on a media identification tag"),
    ("RHIDMPI", "the instance gives the ID of the header extension for MID"), ("RPTPI", "the instance matches on the RTCP packet type")] "8.2.5-2" ++
  mWhole "8.2.6" 24 "it refers to an application detection filter of the UP function" ++
  mValues "8.2.7" 25 "UL Gate" [(0, "uplink traffic may be forwarded"), (1, "uplink traffic is to be discarded")] ++
  mValues "8.2.7" 25 "DL Gate" [(0, "downlink traffic may be forwarded"), (1, "downlink traffic is to be discarded")] ++
  mWhole "8.2.8" 26 "the maximum bit rates are in kilobits per second" ++ mWhole "8.2.9" 27 "the guaranteed bit rates are in kilobits per second" ++
  mWhole "8.2.10" 28 "it correlates QERs of different sessions, and is not a rule ID" ++
  mWhole "8.2.11" 29 "a lower value puts the PDR first when packets are matched" ++
  mWhole "8.2.12" 30 "the first octet is the DSCP to mark the transport level with" ++
  mFlags "8.2.13" 31 [("TOVOL", "a threshold of total volume is given"), ("ULVOL", "a threshold of uplink volume is given"), ("DLVOL", "a threshold of downlink volume is given")] ++
  mWhole "8.2.13" 31 "the volumes are counted in octets" ++
  mWhole "8.2.14" 32 "the threshold is a duration in seconds" ++
  mWhole "8.2.15" 33 "it is when the thresholds are to be applied again" ++ ntpTime "8.2.15" 33 ++
  mFlags "8.2.16" 34 [("TOVOL", "a subsequent threshold of total volume is given"), ("ULVOL", "a subsequent threshold of uplink volume is given"), ("DLVOL", "a subsequent threshold of downlink volume is given")] ++
  mWhole "8.2.17" 35 "the subsequent threshold is a duration in seconds" ++
  mWhole "8.2.18" 36 "the inactivity time is in seconds" ++
  mFlags "8.2.19" 37 [("PERIO", "a periodic report is asked for"), ("VOLTH", "a report is asked for at a volume threshold"), ("TIMTH", "a report is asked for at a time threshold"),
    ("QUHTI", "a report is asked for after the Quota Holding Time without packets"), ("START", "a report is asked for when traffic starts"), ("STOPT", "a report is asked for when traffic stops"),
    ("DROTH", "a report is asked for at a threshold of dropped downlink traffic"), ("LIUSA", "a report is asked for when a linked URR reports"), ("VOLQU", "a report is asked for when the volume quota is used up"),
    ("TIMQU", "a report is asked for when the time quota is used up"), ("ENVCL", "a report is asked for when an envelope closes"), ("MACAR", "the MAC addresses used by the UE uplink are to be reported"),
    ("EVETH", "a report is asked for at an event threshold"), ("EVEQU", "a report is asked for when the event quota is reached"), ("IPMJL", "a report is asked for when the UE joins or leaves a multicast tree"),
    ("QUVTI", "a report is due when the quota validity timer expires"), ("REEMR", "the reception of the End Marker is to be reported"),
    ("UPINT", "a report is asked for after the User Plane Inactivity Timer without packets")] ++
  mValues "8.2.20" 38 "Redirect Address Type" [(0, "the redirect address is an IPv4 address"), (1, "the redirect address is an IPv6 address"), (2, "the redirect address is a URL"),
    (3, "the redirect address is a SIP URI"), (4, "the redirect addresses are an IPv4 and an IPv6 address"), (5, "only the port is redirected"), (6, "an IPv4 address and a port are given"),
    (7, "an IPv6 address and a port are given"), (8, "an IPv4 and an IPv6 address and a port are given")] ++
  mFlags "8.2.21" 39 [("DLDR", "it is a downlink data report"), ("USAR", "it is a usage report"), ("ERIR", "it is an error indication report"), ("UPIR", "it is a user plane inactivity report"),
    ("TMIR", "it is a TSC management information report"), ("SESR", "it is a session report"), ("UISR", "the UP function asks for something about the session, as the PFCPSRReq-Flags say")] ++
  mWhole "8.2.22" 40 "it is the type of the element that caused the rejection" ++
  mWhole "8.2.23" 41 "it refers to a forwarding policy configured in the UP function" ++
  mFeatures "8.2.25" 43 "the UP function" upFeatureNames ++
  mFlags "8.2.26" 44 [("DROP", "the packets are to be dropped"), ("FORW", "the packets are to be forwarded"), ("BUFF", "the packets are to be buffered"),
    ("NOCP", "the CP function is to be told of the first buffered downlink packet"), ("DUPL", "the packets are to be duplicated"), ("IPMA", "requests to join a multicast group are to be accepted"),
    ("IPMD", "requests to join a multicast group are to be denied"), ("DFRT", "the packets are to be duplicated for redundant transmission"),
    ("EDRT", "duplicates from redundant transmission are to be eliminated"), ("BDPN", "the CP function is to be told of the first buffered downlink packet, for delivery status"),
    ("DDPN", "the CP function is to be told of the first discarded downlink packet, for delivery status"), ("FSSM", "MBS data are to go to a low layer SSM address by multicast"),
    ("MBSU", "MBS data are to be replicated to several GTP-U peers by unicast")] ++
  mFlags "8.2.27" 45 [("PPI", "a paging policy indication is given"), ("QFII", "a QFI is given"), ("DLPSI", "the size of the downlink data packets is given")] ++
  mWhole "8.2.28" 46 "the delay counts steps of 50 milliseconds" ++ mIf "8.2.28" 46 (.is "Delay Value" 0) "a delay set before is cleared" ++
  timerUnits "8.2.29" 47 ++ mWhole "8.2.29" 47 "it is how long downlink packets are to be buffered" ++
  mWhole "8.2.30" 48 "it is the largest number of downlink packets suggested for buffering" ++
  mFlags "8.2.31" 49 [("DROBU", "the buffered packets are to be dropped first"), ("SNDEM", "End Marker packets are to be sent to the old F-TEID"), ("QAURR", "all URRs are to be reported at once"),
    ("SUMPC", "measurement is to stop for the URRs with ASPOC"), ("RUMUC", "measurement is to resume for the URRs with ASPOC"),
    ("DETEID", "all downlink N3mb and N19mb F-TEIDs of the MBS session are to be deleted"), ("HRSBOM", "the PDU session works in HR-SBO mode")] ++
  mFlags "8.2.32" 50 [("DROBU", "the buffered packets are to be dropped first")] ++
  mWhole "8.2.33" 52 "it is a sequence number" ++ mWhole "8.2.34" 53 "it is a percentage" ++
  timerUnits "8.2.35" 55 ++
  mWhole "8.2.36" 56 "it identifies a PDR" ++
  mFlags "8.2.37" 57 [("V4", "the F-SEID has an IPv4 address"), ("V6", "the F-SEID has an IPv6 address")] ++
  mValues "8.2.38" 60 "Node ID Type" [(0, "the node is identified by an IPv4 address"), (1, "the node is identified by an IPv6 address"), (2, "the node is identified by an FQDN")] ++
  mFlags "8.2.39" 61 [("FD", "the PFD has a flow description"), ("URL", "the PFD has a URL"), ("DN", "the PFD has a domain name"), ("CP", "the PFD has a custom content"),
    ("DNP", "the PFD has a domain name protocol"), ("AFD", "the PFD has more flow descriptions"), ("AURL", "the PFD has more URLs"), ("ADNP", "the PFD has more domain names with protocols")] ++
  mFlags "8.2.40" 62 [("DURAT", "the duration is to be measured"), ("VOLUM", "the volume is to be measured"), ("EVENT", "the events are to be measured")] ++
  mFlags "8.2.41" 63 [("PERIO", "the report is periodic"), ("VOLTH", "a volume threshold was reached"), ("TIMTH", "a time threshold was reached"), ("QUHTI", "no packet came during the Quota Holding Time"),
    ("START", "traffic started"), ("STOPT", "traffic stopped"), ("DROTH", "a threshold of dropped downlink traffic was reached"), ("IMMER", "the CP function asked for the report"),
    ("VOLQU", "the volume quota is used up"), ("TIMQU", "the time quota is used up"), ("LIUSA", "a linked URR reported"), ("TERMR", "the session ended, or the URR was removed or left without PDR"),
    ("MONIT", "the Monitoring Time was reached"), ("ENVCL", "an envelope closed"), ("MACAR", "it reports MAC addresses used by the UE uplink"), ("EVETH", "an event threshold was reached"),
    ("EVEQU", "the event quota is used up"), ("TEBUR", "the UP function ended the session"), ("IPMJL", "the UE joined or left a multicast tree"), ("QUVTI", "the quota validity timer expired"),
    ("EMRRE", "the End Marker came from the old I-UPF"), ("UPINT", "no packet came during the User Plane Inactivity Timer")] ++
  mWhole "8.2.42" 64 "the period is in seconds" ++
  mValues "8.2.43" 65 "FQ-CSID Node-ID Type" [(0, "the node address is a global IPv4 address"), (1, "the node address is a global IPv6 address"), (2, "the node address is a number made of the MCC, the MNC and an ID")] ++
  mValues "8.2.43" 65 "Node Type" [(0, "the CSIDs are of an MME"), (1, "the CSIDs are of an SGW-C"), (2, "the CSIDs are of a PGW-C or SMF"), (3, "the CSIDs are of an ePDG"), (4, "the CSIDs are of a TWAN"),
    (5, "the CSIDs are of a PGW-U, SGW-U or UPF")] ++
  mFlags "8.2.44" 66 [("TOVOL", "the total volume is given"), ("ULVOL", "the uplink volume is given"), ("DLVOL", "the downlink volume is given"), ("TONOP", "the total number of packets is given"),
    ("ULNOP", "the uplink number of packets is given"), ("DLNOP", "the downlink number of packets is given")] ++
  mWhole "8.2.45" 67 "the duration is in seconds" ++ ntpTime "8.2.46" 69 ++ ntpTime "8.2.47" 70 ++ mWhole "8.2.48" 71 "the quota holding time is in seconds" ++
  mFlags "8.2.49" 72 [("DLPA", "a threshold of downlink packets is given"), ("DLBY", "a threshold of downlink octets is given")] ++
  mFlags "8.2.50" 73 [("TOVOL", "a quota of total volume is given"), ("ULVOL", "a quota of uplink volume is given"), ("DLVOL", "a quota of downlink volume is given")] ++
  mWhole "8.2.51" 74 "the time quota is in seconds" ++ ntpTime "8.2.52" 75 ++ ntpTime "8.2.53" 76 ++
  mPredefined "8.2.54" 81 "URR ID value" ++ mWhole "8.2.55" 82 "it is the URR ID of a linked URR" ++
  mFlags "8.2.56" 84 [("5/1", "a GTP-U/UDP/IPv4 header is to be created"), ("5/2", "a GTP-U/UDP/IPv6 header is to be created"), ("5/3", "a UDP/IPv4 header is to be created"),
    ("5/4", "a UDP/IPv6 header is to be created"), ("5/5", "an IPv4 header is to be created"), ("5/6", "an IPv6 header is to be created"), ("5/7", "a C-TAG is to be set"), ("5/8", "an S-TAG is to be set"),
    ("6/1", "the packet came over N19"), ("6/2", "the packet came over N6"), ("6/3", "a GTP-U header with the C-TEID to the low layer SSM is to be created")] ++
  mWhole "8.2.57" 88 "it identifies a BAR" ++
  mFeatures "8.2.58" 89 "the CP function" cpFeatureNames ++
  mFlags "8.2.59" 90 [("BEF", "the usage is before a monitoring time"), ("AFT", "the usage is after a monitoring time"), ("UAE", "the usage is after QoS enforcement"), ("UBE", "the usage is before QoS enforcement")] ++
  mWhole "8.2.60" 91 "it refers to an application instance whose traffic started or stopped" ++
  mValues "8.2.61" 92 "Flow Direction" [(0, "the direction is not said"), (1, "the flow goes to the UE"), (2, "the flow comes from the UE"), (3, "the flow goes both ways")] ++
  mFlags "8.2.62" 93 [("V4", "an IPv4 address is given"), ("V6", "an IPv6 address is given"), ("IPv6D", "prefix delegation bits are given"), ("CHV4", "the UP function is to allocate an IPv4 address"),
    ("CHV6", "the UP function is to allocate an IPv6 address"), ("IP6PL", "an IPv6 prefix length is given")] ++
  [⟨"8.2.62", 93, "", .and (.inside [2]) (.set "S/D"), "it is a destination address", true⟩, ⟨"8.2.62", 93, "", .and (.inside [2]) (.not (.set "S/D")), "it is a destination address", false⟩,
   ⟨"8.2.62", 93, "", .and (.set "IPv6D") (.is "IPv6 Prefix Delegation Bits" 0), "the UP function chooses the delegation bits by its configuration", true⟩,
   ⟨"8.2.62", 93, "", .and (.set "IP6PL") (.is "IPv6 Prefix Length" 0), "the UP function chooses the prefix length by its configuration", true⟩,
   ⟨"8.2.62", 93, "", .and (.set "IP6PL") (.is "IPv6 Prefix Length" 128), "it is a single /128 address", true⟩] ++
  mFlags "8.2.63" 94 [("ULPR", "an uplink packet rate is given"), ("DLPR", "a downlink packet rate is given"), ("APRC", "an additional packet rate is given")] ++
  rateUnits "Uplink Time Unit" ++ rateUnits "Downlink Time Unit" ++ rateUnits "Additional Uplink Time Unit" ++ rateUnits "Additional Downlink Time Unit" ++
  mValues "8.2.64" 95 "Outer Header Removal Description" [(0, "a GTP-U/UDP/IPv4 header is to be removed"), (1, "a GTP-U/UDP/IPv6 header is to be removed"), (2, "a UDP/IPv4 header is to be removed"),
    (3, "a UDP/IPv6 header is to be removed"), (4, "an IPv4 header is to be removed"), (5, "an IPv6 header is to be removed"), (6, "a GTP-U/UDP/IP header of either version is to be removed"),
    (7, "the outer VLAN tag is to be removed"), (8, "both VLAN tags are to be removed")] ++
  mFlags "8.2.64" 95 [("PDU Session Container", "the PDU Session Container is to be deleted")] ++
  ntpTime "8.2.65" 96 ++ mWhole "8.2.65" 96 "it is when the PFCP entity started" ++
  mFlags "8.2.66" 97 [("TTC", "a ToS or Traffic Class is given"), ("SCI", "a Service Class Indicator is given")] ++
  mValues "8.2.67" 98 "Header Type" [(0, "the header to add is an HTTP header")] ++
  mFlags "8.2.68" 100 [("MBQE", "usage is to be measured before QoS enforcement"), ("INAM", "the measurement is paused"), ("RADI", "reports of application start or stop carry only the Application ID"),
    ("ISTM", "time metering starts at once"), ("MNOP", "packets are to be counted too"), ("SSPOC", "a Start Pause of Charging is to be sent upstream at the dropped traffic threshold"),
    ("ASPOC", "the URR stops measuring on a Start Pause of Charging from downstream"), ("CIAM", "the UP function is to act on INAM")] ++
  mFlags "8.2.69" 101 [("UPFR", "it reports a user plane path failure"), ("UPRR", "it reports a user plane path recovery"), ("CKDR", "it reports a clock drift"), ("GPQR", "it reports the QoS of a GTP-U path"),
    ("PURR", "it reports a restart of a peer GTP-U entity"), ("VSR", "it is a vendor-specific report"), ("N6DR", "it reports N6 delay measurements")] ++
  mFlags "8.2.70" 103 [("V4", "the peer has an IPv4 address"), ("V6", "the peer has an IPv6 address"), ("DI", "a destination interface is given"), ("NI", "a network instance is given"),
    ("RTS", "the recovery timestamp of the peer is given")] ++
  mWhole "8.2.71" 104 "it orders the usage reports of a URR" ++
  mWhole "8.2.72" 106 "it names predefined rules to activate" ++ mWhole "8.2.73" 107 "it names predefined rules to deactivate" ++
  mPredefined "8.2.74" 108 "FAR ID value" ++ mPredefined "8.2.75" 109 "QER ID value"

/-- A node says, of an element of its last message, whether a fact was so; a meaning of the table is about this fact and holds on the element.
From: 29.244 8.2.1 -/
structure IeMeant where
  meaning : IeMeaning
  said : Bool
deriving DecidableEq

def meantBy (s : PfcpStep) : List IeMeant := match s.happens with
  | .acts n (.meant t f b) => (elementsLastSentBy s n).flatMap fun x =>
    if x.type != t || x.read.isNone then [] else (ieMeanings.filter fun m => m.type == t && m.figure == x.figure && m.fact == f && m.when.holds x x.got false).map (⟨·, b⟩)
  | _ => []

/-- What the values of an element stand for is so when the element is sent: a cause says whether and why a request is accepted or rejected, an interface says where packets come from or go,
a flag says what it names, a value what its table gives it, a unit what it counts, and a feature bit that the function supports the feature of this name. A value that says the contrary makes the fact not so. -/
abbrev elementsMeanWhatTheTextSays : Rule IeMeant where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.2"⟩, ⟨"29.244", "8.2.24"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.4"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.6"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.8"⟩, ⟨"29.244", "8.2.9"⟩, ⟨"29.244", "8.2.10"⟩, ⟨"29.244", "8.2.11"⟩, ⟨"29.244", "8.2.12"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.14"⟩, ⟨"29.244", "8.2.15"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.17"⟩, ⟨"29.244", "8.2.18"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.22"⟩, ⟨"29.244", "8.2.23"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.27"⟩, ⟨"29.244", "8.2.28"⟩, ⟨"29.244", "8.2.29"⟩, ⟨"29.244", "8.2.30"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.32"⟩, ⟨"29.244", "8.2.33"⟩, ⟨"29.244", "8.2.34"⟩, ⟨"29.244", "8.2.35"⟩, ⟨"29.244", "8.2.36"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.42"⟩, ⟨"29.244", "8.2.43"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.45"⟩, ⟨"29.244", "8.2.46"⟩, ⟨"29.244", "8.2.47"⟩, ⟨"29.244", "8.2.48"⟩, ⟨"29.244", "8.2.49"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.51"⟩, ⟨"29.244", "8.2.52"⟩, ⟨"29.244", "8.2.53"⟩, ⟨"29.244", "8.2.54"⟩, ⟨"29.244", "8.2.55"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.57"⟩, ⟨"29.244", "8.2.58"⟩, ⟨"29.244", "8.2.59"⟩, ⟨"29.244", "8.2.60"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.64"⟩, ⟨"29.244", "8.2.65"⟩, ⟨"29.244", "8.2.66"⟩, ⟨"29.244", "8.2.67"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.70"⟩, ⟨"29.244", "8.2.71"⟩, ⟨"29.244", "8.2.72"⟩, ⟨"29.244", "8.2.73"⟩, ⟨"29.244", "8.2.74"⟩, ⟨"29.244", "8.2.75"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.meaning ∈ ieMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"8.2.7", 25, "", .is "UL Gate" 0, "uplink traffic may be forwarded", true⟩, true⟩
  broken := ⟨⟨"8.2.7", 25, "", .is "UL Gate" 0, "uplink traffic may be forwarded", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsMeanWhatTheTextSays.watch : Watch elementsMeanWhatTheTextSays where read := observe meantBy

/-! ## Values kept for later -/

/-- A value that this release keeps for later, and the value as which a receiver takes it. `written`: the values of the field concerned.
From: 29.244 8.2.1, 29.244 8.2.7, 29.244 8.2.29, 29.244 8.2.34, 29.244 8.2.35, 29.244 8.2.61, 29.244 8.2.63 -/
structure LaterValue where
  clause : String
  type : Nat
  field : String
  written : List Nat
  taken : Nat
deriving DecidableEq

def laterValues : List LaterValue := [
  ⟨"8.2.1", 19, "Cause value", (List.range 60).map (· + 4), 1⟩,
  ⟨"8.2.1", 19, "Cause value", (List.range 163).map (· + 93), 64⟩,
  ⟨"8.2.7", 25, "UL Gate", [2, 3], 1⟩, ⟨"8.2.7", 25, "DL Gate", [2, 3], 1⟩,
  ⟨"8.2.29", 47, "Timer unit", [5, 6], 1⟩, ⟨"8.2.35", 55, "Timer unit", [5, 6], 1⟩,
  ⟨"8.2.34", 53, "Metric", (List.range 155).map (· + 101), 0⟩,
  ⟨"8.2.61", 92, "Flow Direction", [4, 5, 6, 7], 0⟩,
  ⟨"8.2.63", 94, "Uplink Time Unit", [5, 6, 7], 0⟩, ⟨"8.2.63", 94, "Downlink Time Unit", [5, 6, 7], 0⟩,
  ⟨"8.2.63", 94, "Additional Uplink Time Unit", [5, 6, 7], 0⟩, ⟨"8.2.63", 94, "Additional Downlink Time Unit", [5, 6, 7], 0⟩]

/-- A node took a value of a field of an element that it received as another one.
From: 29.244 8.2.1 -/
structure ValueTaken where
  type : Nat
  field : String
  written : Nat
  taken : Nat
deriving DecidableEq
def valuesTaken (s : PfcpStep) : List ValueTaken := match s.happens with
  | .acts _ (.takesValue t f w v) => [⟨t, f, w, v⟩]
  | _ => []
def ValueTaken.later (x : ValueTaken) : Option LaterValue := laterValues.find? fun l => l.type == x.type && l.field == x.field && l.written.contains x.written

/-- A receiver takes a value that is kept for later as the text says: an unknown acceptance cause, from 4 to 63, as 1, and an unknown rejection cause, from 93, as 64; a gate at 2 or 3 as closed;
a timer unit 5 or 6 as minutes; a metric over 100 as 0; a flow direction from 4 as unspecified; a time unit of a packet rate from 5 as minutes. -/
abbrev laterValuesAreTakenAsTheTextSays : Rule ValueTaken where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.29"⟩, ⟨"29.244", "8.2.35"⟩, ⟨"29.244", "8.2.34"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.63"⟩]
  strength := .must
  actors := ["receiver"]
  applies x := x.later.isSome = true
  demands x := x.later.map (·.taken) = some x.taken
  respected := ⟨25, "UL Gate", 3, 1⟩
  broken := ⟨25, "UL Gate", 3, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterValuesAreTakenAsTheTextSays.watch : Watch laterValuesAreTakenAsTheTextSays where read := observe valuesTaken

end FiveG.Pfcp
