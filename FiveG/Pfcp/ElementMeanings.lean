import FiveG.Pfcp.ElementCoding

/-! What the values of the information elements of 29.244 8.2.1 to 8.2.282 mean, in the words of this repository, and how a receiver takes the values that this release keeps for later. -/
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

/-! ### 8.2.76 to 8.2.282 -/

def secondsField (clause : String) (type : Nat) (what : String) : List IeMeaning := mWhole clause type (what ++ " is in seconds")
def msField (clause : String) (type : Nat) (what : String) : List IeMeaning := mWhole clause type (what ++ " is in milliseconds")
def addressFlags (clause : String) (type : Nat) (who : String) : List IeMeaning :=
  mFlags clause type [("V4", who ++ " has an IPv4 address"), ("V6", who ++ " has an IPv6 address")]
def ruleTypes : List (Nat × String) := [(0, "the failed rule is a PDR"), (1, "the failed rule is a FAR"), (2, "the failed rule is a QER"), (3, "the failed rule is a URR"),
  (4, "the failed rule is a BAR"), (5, "the failed rule is a MAR"), (6, "the failed rule is an SRR")]
def psiNames : List (String × String) := (List.range 16).map fun k => ("PSI" ++ toString k, "the PDU Set importance " ++ toString k ++ " is given")
def measurementTypes : List (Nat × String) := [(1, "average downlink delay from PSA UPF to UE per QoS flow"), (2, "average uplink delay from UE to PSA UPF per QoS flow, without D1"),
  (3, "average uplink delay from UE to PSA UPF per QoS flow, with D1"), (4, "average uplink delay from NG-RAN to PSA UPF per QoS flow"),
  (5, "average downlink delay from PSA UPF to NG-RAN per QoS flow"), (6, "average round trip delay between PSA UPF and NG-RAN"),
  (7, "average round trip delay between PSA UPF and NG-RAN per S-NSSAI"), (8, "average round trip delay between PSA UPF and NG-RAN per QFI"),
  (9, "average round trip delay between PSA UPF and NG-RAN per S-NSSAI and QFI")]

def ieMeaningsNext : List IeMeaning :=
  mFlags "8.2.76" 110 [("AOCI", "the overload information is tied to the Node ID of the UP function")] ++
  mFlags "8.2.77" 111 [("SARR", "the UP function asks for the release of the association"), ("URSS", "the UP function has sent every usage report that is not zero for the sessions concerned")] ++
  timerUnits "8.2.78" 112 ++ mWhole "8.2.78" 112 "it is how long a graceful release may last" ++
  mValues "8.2.79" 113 "PDN Type" [(1, "the connection is IPv4"), (2, "the connection is IPv6"), (3, "the connection is IPv4v6"), (4, "the connection is non-IP"), (5, "the connection is Ethernet")] ++
  mValues "8.2.80" 114 "Rule ID Type" ruleTypes ++
  mValues "8.2.81" 115 "BTIT" [(0, "the base time interval is a CTP"), (1, "the base time interval is a DTP")] ++
  secondsField "8.2.83" 117 "the inactivity timer" ++ mIf "8.2.83" 117 (.is "User Plane Inactivity Timer" 0) "inactivity detection and reporting are stopped" ++
  mWhole "8.2.84" 119 "it gives the service units that the traffic of an aggregated URR takes from the credit pool" ++
  mWhole "8.2.85" 120 "it is the URR ID of an aggregated URR" ++
  mFlags "8.2.86" 121 [("TOVOL", "a subsequent quota of total volume is given"), ("ULVOL", "a subsequent quota of uplink volume is given"), ("DLVOL", "a subsequent quota of downlink volume is given")] ++
  mWhole "8.2.86" 121 "the volumes are counted in octets" ++
  secondsField "8.2.87" 122 "the subsequent time quota" ++
  mFlags "8.2.88" 123 [("RQI", "reflective QoS is active for the uplink")] ++
  mWhole "8.2.89" 124 "it identifies a QoS flow" ++
  mWhole "8.2.90" 125 "it refers to a query of URRs" ++
  mFlags "8.2.91" 126 [("AURI", "more usage reports follow, in a number not given")] ++
  mIf "8.2.91" 126 (.not (.set "AURI")) "the number gives all the usage reports still to come in Session Report Requests" ++
  mWhole "8.2.92" 131 "it identifies a traffic endpoint" ++
  mFlags "8.2.93" 133 [("SOUR", "a source MAC address is given"), ("DEST", "a destination MAC address is given"), ("USOU", "the source addresses are the bounds of a range"),
    ("UDES", "the destination addresses are the bounds of a range")] ++
  mFlags "8.2.94" 134 [("PCP", "the PCP value is to be used"), ("DEI", "the DEI flag is to be used"), ("VID", "the VID value is to be used")] ++
  mFlags "8.2.95" 135 [("PCP", "the PCP value is to be used"), ("DEI", "the DEI flag is to be used"), ("VID", "the VID value is to be used")] ++
  mWhole "8.2.96" 136 "it is an Ethertype of IEEE 802.3" ++
  mFlags "8.2.97" 137 [("ARP", "the UPF answers ARP from its cache"), ("INS", "the UPF answers IPv6 neighbour solicitations from its cache")] ++
  mWhole "8.2.98" 138 "it identifies an Ethernet filter" ++
  mFlags "8.2.99" 139 [("BIDE", "the Ethernet filter is bidirectional")] ++
  mWhole "8.2.100" 140 "it is how many uplink and downlink packets the UP function is advised to buffer" ++
  mFlags "8.2.101" 141 [("IMSIF", "an IMSI is given"), ("IMEIF", "an IMEI is given"), ("MSISDNF", "an MSISDN is given"), ("NAIF", "an NAI is given"), ("SUPIF", "a SUPI is given"),
    ("GPSIF", "a GPSI is given"), ("PEIF", "a PEI is given")] ++
  mFlags "8.2.102" 142 [("ETHI", "it concerns all the downlink traffic of the Ethernet PDU session")] ++
  mWhole "8.2.103" 144 "the MAC addresses were detected" ++ mWhole "8.2.104" 145 "the MAC addresses were removed" ++
  secondsField "8.2.105" 146 "the Ethernet inactivity timer" ++
  mWhole "8.2.106" 150 "it is an event quota for after the monitoring time" ++ mWhole "8.2.107" 151 "it is a number of events after which to report" ++
  mWhole "8.2.108" 152 "it gives the trace reference and the parameters of the trace" ++
  mWhole "8.2.109" 153 "it describes a framed route" ++ mWhole "8.2.110" 154 "it describes the routing of a framed route" ++ mWhole "8.2.111" 155 "it describes a framed IPv6 route" ++
  mWhole "8.2.112" 148 "it is an event quota" ++ mWhole "8.2.113" 149 "it is a number of events after which to report" ++
  ntpTime "8.2.114" 156 ++
  msField "8.2.115" 157 "the averaging window" ++
  mWhole "8.2.116" 158 "it is a paging policy indicator" ++
  mWhole "8.2.117" 159 "it is a full APN or DNN, with network and operator identifiers" ++
  mValues "8.2.118" 160 "Interface Type value" [(0, "the interface is S1-U"), (1, "the interface is S5/S8-U"), (2, "the interface is S4-U"), (3, "the interface is S11-U"), (4, "the interface is S12"),
    (5, "the interface is Gn/Gp-U"), (6, "the interface is S2a-U"), (7, "the interface is S2b-U"), (8, "the interface is an eNodeB GTP-U interface for DL forwarding"),
    (9, "the interface is an eNodeB GTP-U interface for UL forwarding"), (10, "the interface is an SGW/UPF GTP-U interface for DL forwarding"), (11, "the interface is N3 3GPP access"),
    (12, "the interface is N3 trusted non-3GPP access"), (13, "the interface is N3 untrusted non-3GPP access"), (14, "the interface is N3 for forwarding"), (15, "the interface is N9, or N9 out of roaming"),
    (16, "the interface is SGi"), (17, "the interface is N6"), (18, "the interface is N19"), (19, "the interface is S8-U"), (20, "the interface is Gp-U"), (21, "the interface is N9 for roaming"),
    (22, "the interface is Iu-U"), (23, "the interface is N9 for forwarding"), (24, "the interface is Sxa-U"), (25, "the interface is Sxb-U"), (26, "the interface is Sxc-U"), (27, "the interface is N4-U"),
    (28, "the interface is an SGW/UPF GTP-U interface for UL forwarding"), (29, "the interface is N6mb/Nmb9"), (30, "the interface is N3mb"), (31, "the interface is N19mb")] ++
  mFlags "8.2.119" 161 [("PSDBU", "the UP function has reported all its usage and deletes the session itself"), ("PPPCP", "uplink packets wait to go to the new SMF over a new N4-u tunnel")] ++
  mFlags "8.2.120" 162 [("PARPS", "the association is to be released, after the reports of usage that is not zero")] ++
  ntpTime "8.2.121" 163 ++ mWhole "8.2.121" 163 "it is when the PDR becomes active" ++ ntpTime "8.2.122" 164 ++ mWhole "8.2.122" 164 "it is when the PDR becomes inactive" ++
  mWhole "8.2.123" 170 "it identifies a multi-access rule" ++
  mValues "8.2.124" 171 "Steering Functionality Value" [(0, "the steering is ATSSS-LL"), (1, "the steering is MPTCP"), (2, "the steering is MPQUIC-UDP"), (3, "the steering is MPQUIC-IP"), (4, "the steering is MPQUIC-E")] ++
  mValues "8.2.125" 172 "Steering Mode Value" [(0, "the mode is active-standby"), (1, "the mode is smallest delay"), (2, "the mode is load balancing"), (3, "the mode is priority based"), (4, "the mode is redundant")] ++
  mWhole "8.2.126" 173 "it is the percentage of traffic over one access" ++
  mValues "8.2.127" 174 "Priority Value" [(0, "the access is active"), (1, "the access is standby"), (2, "no access is standby"), (3, "the access has a high priority"), (4, "the access has a low priority"),
    (5, "the access is primary"), (6, "the access is secondary")] ++
  mWhole "8.2.128" 177 "it names a pool of UE IP addresses" ++
  addressFlags "8.2.129" 178 "the alternative SMF" ++ mFlags "8.2.129" 178 [("PPE", "the UPF is to prefer this address when it reselects a PFCP entity")] ++
  mFlags "8.2.130" 179 [("PRIUEAI", "packets that come from the PDU session of the UE are not to be copied nor processed"), ("PRIN19I", "packets that come from N19 are not to be copied nor processed"),
    ("PRIN6I", "packets that come from N6 are not to be copied nor processed"), ("DCARONI", "detection is to go on in the PDRs of other sessions")] ++
  mWhole "8.2.131" 180 "it names an SMF set" ++
  secondsField "8.2.132" 181 "the quota validity time" ++
  mWhole "8.2.133" 182 "it is a number of reports" ++
  mFlags "8.2.134" 184 [("PSREI", "an association already existed with this Node ID and its sessions are kept"), ("UUPSI", "the UPF is configured for IPUPS")] ++
  addressFlags "8.2.135" 185 "the CP PFCP entity" ++
  mFlags "8.2.136" 186 [("RESTI", "the session restores an existing one"), ("SUMPC", "measurement is to stop for the URRs with ASPOC"), ("HRSBOM", "the PDU session works in HR-SBO mode"),
    ("EPRI", "the session is left out of the restoration after an SMF failure")] ++
  mFlags "8.2.137" 191 [("V4", "an IPv4 multicast address is given"), ("V6", "an IPv6 multicast address is given"), ("R", "a range of multicast addresses is given"), ("A", "any multicast address is meant")] ++
  mFlags "8.2.138" 192 [("V4", "an IPv4 source address is given"), ("V6", "an IPv6 source address is given"), ("MPL", "a mask or prefix length is given")] ++
  mFlags "8.2.139" 193 [("UL", "a number of uplink packets still allowed is given"), ("DL", "a number of downlink packets still allowed is given"), ("APR", "the additional numbers of packets are given")] ++
  mIf "8.2.139" 193 (.or (.set "UL") (.set "DL")) "the numbers hold until the validity time, an NTP time with a fraction" ++
  mFlags "8.2.140" 194 [("BII", "bridge information is asked for"), ("RII", "router information is asked for")] ++
  mWhole "8.2.141" 196 "it is a port number" ++ mWhole "8.2.142" 197 "it is a port number of the NW-TT" ++
  mFlags "8.2.143" 198 [("BID", "a user plane node ID is given")] ++ mIf "8.2.143" 198 (.set "BID") "with IEEE TSN, the value is a bridge ID" ++
  mWhole "8.2.144" 202 "it holds a port management message of 24.539" ++
  mFlags "8.2.145" 204 [("RRTO", "a report is asked for when the time offset passes its threshold"), ("RRCR", "a report is asked for when the cumulative rate ratio passes its threshold")] ++
  mWhole "8.2.146" 206 "it is the number of an external time domain" ++
  mWhole "8.2.147" 207 "the time offset threshold is in nanoseconds, signed" ++ mWhole "8.2.148" 208 "it is a cumulative rate ratio threshold, scaled by 2 to the 41" ++
  mWhole "8.2.149" 209 "the offset between the 5GS clock and the external clock is in nanoseconds, signed" ++
  mWhole "8.2.150" 210 "it is the ratio of the 5GS clock frequency to the external one, scaled by 2 to the 41" ++
  mWhole "8.2.151" 215 "it identifies a session reporting rule" ++
  mFlags "8.2.152" 217 [("RRCA", "a report is asked for when an access becomes available or not")] ++
  mValues "8.2.153" 219 "Access Type" [(0, "the access is 3GPP"), (1, "the access is non-3GPP")] ++
  mValues "8.2.153" 219 "Availability Status" [(0, "the access became unavailable"), (1, "the access became available")] ++
  mFlags "8.2.154" 222 [("TCI", "the MPTCP steering is a transport converter")] ++
  mFlags "8.2.155" 223 [("LLI", "ATSSS-LL steering is needed")] ++
  mFlags "8.2.156" 224 [("PMFI", "the PMF is needed"), ("DRTTI", "PMF RTT measurements are not allowed"), ("PQPM", "access performance is measured per QoS flow")] ++
  mWhole "8.2.157" 228 "the address and port are those of the MPTCP proxy in the UPF" ++
  mFlags "8.2.158" 229 [("V4", "an IPv4 address for 3GPP access is given"), ("V6", "an IPv6 address for 3GPP access is given"), ("NV4", "an IPv4 address for non-3GPP access is given"),
    ("NV6", "an IPv6 address for non-3GPP access is given")] ++
  mFlags "8.2.159" 230 [("V4", "the PMF has an IPv4 address, with its ports"), ("V6", "the PMF has an IPv6 address, with its ports"), ("MAC", "the PMF has MAC addresses")] ++
  mFlags "8.2.160" 231 [("LLI", "resources for ATSSS-LL steering are allocated")] ++
  mWhole "8.2.161" 232 "it identifies a data network access" ++
  msField "8.2.162" 234 "the average delay on the GTP-U path" ++ msField "8.2.163" 235 "the minimum delay on the GTP-U path" ++ msField "8.2.164" 236 "the maximum delay on the GTP-U path" ++
  mFlags "8.2.165" 237 [("PER", "the QoS report is periodic"), ("THR", "the QoS report comes from a threshold passed"), ("IRE", "the CP function asked for the QoS report at once")] ++
  mFlags "8.2.166" 241 [("N9", "the GTP-U path is on N9"), ("N3", "the GTP-U path is on N3")] ++
  mFlags "8.2.167" 243 [("DLPD", "the downlink delay to the UE is to be measured"), ("ULPD", "the uplink delay from the UE is to be measured"), ("RPPD", "the round trip delay with the UE is to be measured"),
    ("GTPUPM", "the delays are measured by GTP-U path monitoring rather than by RAN and UPF time stamps"), ("DLCI", "downlink congestion of the QoS flow is to be monitored"),
    ("ULCI", "uplink congestion of the QoS flow is to be monitored"), ("DLDR", "the downlink data rate is to be monitored"), ("ULDR", "the uplink data rate is to be monitored"),
    ("DLAB", "the downlink available bit rate is to be monitored"), ("ULAB", "the uplink available bit rate is to be monitored")] ++
  mFlags "8.2.168" 244 [("EVETT", "QoS monitoring reports when a threshold is passed"), ("PERIO", "QoS monitoring reports periodically")] ++
  mFlags "8.2.169" 245 [("DL", "a downlink delay threshold is given"), ("UL", "an uplink delay threshold is given"), ("RP", "a round trip delay threshold is given")] ++
  msField "8.2.169" 245 "each delay threshold" ++
  secondsField "8.2.170" 246 "the least wait between two reports" ++
  mFlags "8.2.171" 248 [("DLPD", "a downlink delay is given"), ("ULPD", "an uplink delay is given"), ("RPPD", "a round trip delay is given"), ("PLMF", "no time stamp came during the measurement period"),
    ("DLCI", "downlink congestion is given"), ("ULCI", "uplink congestion is given"), ("DLDR", "an average downlink rate is given"), ("ULDR", "an average uplink rate is given")] ++
  mWhole "8.2.171" 248 "delays are in milliseconds, congestion in hundredths of a percent, rates in kilobits per second" ++
  mFlags "8.2.172" 249 [("RDSI", "the UP function is to report the sum of the sizes of downlink packets")] ++
  mWhole "8.2.173" 250 "it is the sum of the sizes of downlink packets in octets that triggers a report" ++
  mFlags "8.2.174" 251 [("RCSR", "the rate control status is to be reported when the session is released")] ++
  mWhole "8.2.175" 253 "it is the NF Instance ID of a UPF" ++
  mWhole "8.2.176" 257 "it is the S-NSSAI of the PDU session" ++
  mFlags "8.2.177" 258 [("V4", "the IP version IPv4 is meant"), ("V6", "the IP version IPv6 is meant")] ++
  mFlags "8.2.178" 259 [("UUPSI", "the UPF is configured for IPUPS")] ++
  mFlags "8.2.179" 260 [("DROP", "the first downlink packet was discarded"), ("BUFF", "the first downlink packet was buffered")] ++
  mFlags "8.2.180" 262 [("RDS", "the reliable data service is asked for, or applied")] ++
  mFlags "8.2.181" 265 [("MTAI", "MPTCP applies to the traffic of the PDR"), ("MQAI", "MPQUIC applies to the traffic of the PDR")] ++
  mWhole "8.2.182" 266 "it holds a user plane node management message of 24.539" ++
  mFlags "8.2.183" 268 [("IPv4", "a number of UE IPv4 addresses is given"), ("IPv6", "a number of UE IPv6 addresses is given")] ++
  secondsField "8.2.184" 269 "the validity timer" ++
  mWhole "8.2.185" 274 "it gives the type and the value of the element that caused the failure" ++
  mValues "8.2.186" 275 "RAT Type" [(1, "the RAT is UTRAN"), (2, "the RAT is GERAN"), (3, "the RAT is WLAN"), (4, "the RAT is GAN"), (5, "the RAT is HSPA Evolution"), (6, "the RAT is WB-E-UTRAN"),
    (7, "the RAT is virtual"), (8, "the RAT is NB-IoT"), (9, "the RAT is LTE-M"), (10, "the RAT is NR"), (11, "the RAT is WB-E-UTRAN over LEO"), (12, "the RAT is WB-E-UTRAN over MEO"),
    (13, "the RAT is WB-E-UTRAN over GEO"), (14, "the RAT is WB-E-UTRAN over another satellite"), (15, "the RAT is NB-IoT over LEO"), (16, "the RAT is NB-IoT over MEO"), (17, "the RAT is NB-IoT over GEO"),
    (18, "the RAT is NB-IoT over another satellite"), (19, "the RAT is LTE-M over LEO"), (20, "the RAT is LTE-M over MEO"), (21, "the RAT is LTE-M over GEO"), (22, "the RAT is LTE-M over another satellite"),
    (23, "the RAT is NR over LEO"), (24, "the RAT is NR over MEO"), (25, "the RAT is NR over GEO"), (26, "the RAT is NR over another satellite"), (27, "the RAT is NR RedCap"), (28, "the RAT is NR eRedCap")] ++
  mFlags "8.2.187" 278 [("PAN", "a proxy authentication name is given"), ("PAC", "a proxy authentication challenge is given"), ("PAR", "a proxy authentication response is given"),
    ("PAI", "a proxy authentication ID is given")] ++
  [⟨"8.2.188", 280, "", .size 4 4, "the LNS address is IPv4", true⟩, ⟨"8.2.188", 280, "", .size 16 16, "the LNS address is IPv6", true⟩] ++
  mWhole "8.2.189" 281 "a lower value is a more preferred tunnel" ++
  mWhole "8.2.190" 282 "it is a calling number" ++ mWhole "8.2.191" 283 "it is a called number" ++
  mFlags "8.2.192" 284 [("REUIA", "the UP function is to ask the LNS for the UE IP address"), ("REDSA", "the UP function is to ask the LNS for a DNS server address"),
    ("RENSA", "the UP function is to ask the LNS for an NBNS server address")] ++
  mWhole "8.2.193" 285 "it is the IPv4 address of a DNS server" ++ mWhole "8.2.194" 286 "it is the IPv4 address of an NBNS server" ++
  mWhole "8.2.195" 287 "it is the link MTU that the UE gave in its protocol configuration options" ++
  mFlags "8.2.196" 288 [("RTT", "an RTT threshold in milliseconds is given"), ("PLR", "a packet loss rate threshold in percent is given")] ++
  mFlags "8.2.197" 289 [("ALBI", "autonomous load balancing is allowed"), ("UEAI", "UE assistance is allowed")] ++
  mWhole "8.2.198" 291 "it identifies a group, uniquely" ++
  addressFlags "8.2.199" 292 "the CP function" ++
  mFlags "8.2.200" 293 [("DIPV4", "a destination IPv4 address to set is given"), ("DIPV6", "a destination IPv6 address to set is given"), ("DPN", "a destination port to set is given"),
    ("SIPV4", "a source IPv4 address to set is given"), ("SIPV6", "a source IPv6 address to set is given"), ("SPN", "a source port to set is given"),
    ("UMN6RS", "the V-UPF puts the mapped N6 address in place of the private source address")] ++
  mWhole "8.2.201" 294 "it is a pattern of domain names in JSON" ++
  mWhole "8.2.202" 296 "it is where the UPF sends event notifications" ++ mWhole "8.2.203" 297 "it is the correlation ID of the event notifications" ++
  mFlags "8.2.204" 298 [("DUPL", "event notifications are also reported over N4")] ++
  mWhole "8.2.205" 299 "it names predefined rules that are active" ++
  mFlags "8.2.206" 305 [("TMGI", "a TMGI is given"), ("SSMI", "a source specific multicast address is given"), ("NIDI", "a NID is given")] ++
  mWhole "8.2.207" 306 "it is the low layer SSM and the C-TEID that the MB-UPF allocated" ++
  mFlags "8.2.208" 307 [("PLLSSM", "the MB-UPF is to allocate a low layer SSM and a C-TEID"), ("JMBSSM", "the MB-UPF is to join the multicast tree of the SSM of the MBS session"),
    ("MBS RESTI", "the session restores one of an MBS session")] ++
  mFlags "8.2.209" 308 [("V4", "the tunnel is or is to be over IPv4"), ("V6", "the tunnel is or is to be over IPv6"), ("CH", "the UP function is to choose the port and the address")] ++
  mWhole "8.2.210" 309 "it identifies MBS unicast parameters" ++
  mFlags "8.2.211" 312 [("NN19DT", "the UPF allocated a new N19mb downlink tunnel"), ("JMTI", "the UPF joined the multicast tree of the MB-UPF"),
    ("N19DTR", "the UPF removes the N19mb downlink tunnel, its last session gone")] ++
  mWhole "8.2.212" 313 "it is the tunnel password in clear" ++
  mWhole "8.2.213" 314 "with the MBS session ID it names the area part of the content" ++
  mWhole "8.2.214" 317 "the DSCP values map to the PPI" ++
  mFlags "8.2.215" 318 [("PURU", "Session Report Requests wait for their response")] ++
  mFlags "8.2.216" 319 [("IQFISN", "the MB-UPF inserts the MBS QFI sequence number"), ("EDBMI", "the UPF marks the end of each data burst"), ("EML4S", "the UPF does ECN marking for L4S"),
    ("PDUSM", "the UPF does PDU Set marking"), ("DBSMI", "the UPF inserts the size of each data burst"), ("TNBMI", "the UPF inserts the time to the next burst")] ++
  mWhole "8.2.217" 320 "the bits are report types of the enterprise or body named" ++
  mFlags "8.2.218" 321 [("CTDI", "the time domain configured in the NW-TT is used")] ++
  mWhole "8.2.219" 322 "it is metadata for a service function chain" ++
  mFlags "8.2.219" 325 [("DL", "a downlink N6 jitter threshold in milliseconds is given")] ++
  msField "8.2.219" 326 "the downlink periodicity" ++
  mFlags "8.2.219" 327 [("DL", "a downlink periodicity and a range of downlink jitter, in milliseconds, are given")] ++
  mFlags "8.2.223" 328 [("ULPMI", "the UPF is to measure and report the uplink periodicity"), ("DLPMI", "the UPF is to measure the downlink periodicity"), ("N6JMI", "the UPF is to measure N6 jitter")] ++
  msField "8.2.223" 329 "the uplink periodicity" ++
  mFlags "8.2.225" 330 [("CUDP", "the MPQUIC proxy is connect-udp"), ("CIP", "the MPQUIC proxy is connect-ip"), ("CETH", "the MPQUIC proxy is connect-ethernet")] ++
  mWhole "8.2.226" 332 "the address and port are those of the MPQUIC proxy in the UPF" ++
  mValues "8.2.227" 333 "Transport Mode Value" [(0, "datagram mode 1 is used"), (1, "datagram mode 2 is used"), (2, "stream mode is used")] ++
  mValues "8.2.229" 335 "Reporting Urgency value" [(0, "the report may wait"), (1, "the report may not wait")] ++
  mIf "8.2.229" 335 (.is "Reporting Urgency value" 0) "the time info is the latest delay to report, in seconds" ++
  mWhole "8.2.230" 336 "it holds a Get or Set message of 29.585" ++
  mFlags "8.2.231" 337 [("DQFI", "QoS monitoring is for the flow of the default QoS rule")] ++
  mWhole "8.2.232" 338 "it is the HPLMN S-NSSAI of the PDU session" ++
  mValues "8.2.233" 339 "Media Transport Protocol" [(0, "the transport protocol is not said"), (1, "the media go over RTP"), (2, "the media go over SRTP"), (3, "the media go over MOQT")] ++
  mValues "8.2.234" 342 "RTP Header Extension Type" [(1, "the extension is for PDU Set marking"), (2, "the extension is for changing traffic characteristics"), (3, "the extension is for expedited transfer")] ++
  mWhole "8.2.235" 343 "it is the ID of the RTP header extension" ++ mWhole "8.2.236" 344 "it is an RTP payload type" ++
  mValues "8.2.237" 345 "Payload Format" [(1, "the payload is H.264"), (2, "the payload is H.265")] ++
  mFlags "8.2.238" 346 [("EDBN", "the UP function notifies the first buffered downlink packet of each QoS flow of the FAR during the buffering")] ++
  mFlags "8.2.239" 347 [("RDSI", "the UP function is to report the sum of the sizes of downlink packets per QoS flow")] ++
  mFlags "8.2.240" 348 [("DLCI", "a downlink congestion threshold is given"), ("ULCI", "an uplink congestion threshold is given"), ("DLDR", "a downlink rate threshold is given"),
    ("ULDR", "an uplink rate threshold is given")] ++
  mFlags "8.2.241" 349 [("FI", "the format field is meaningful"), ("PSSAI", "the PSSA field is meaningful"), ("NPDSI", "the NPDS field is meaningful")] ++
  [⟨"8.2.241", 349, "", .and (.set "FI") (.is "Format" 1), "the extension has the short format", true⟩, ⟨"8.2.241", 349, "", .and (.set "FI") (.is "Format" 2), "the extension has the long format", true⟩,
   ⟨"8.2.241", 349, "", .set "PSSA", "every RTP packet carries the PDU Set size", true⟩, ⟨"8.2.241", 349, "", .and (.set "PSSAI") (.not (.set "PSSA")), "every RTP packet carries the PDU Set size", false⟩,
   ⟨"8.2.241", 349, "", .set "NPDS", "every RTP packet carries the number of PDUs of the set", true⟩, ⟨"8.2.241", 349, "", .and (.set "NPDSI") (.not (.set "NPDS")), "every RTP packet carries the number of PDUs of the set", false⟩] ++
  mFlags "8.2.242" 350 [("CHV4", "the UP function is to allocate the mapped IPv4 address"), ("V4", "a mapped IPv4 address is given")] ++
  mFlags "8.2.243" 351 [("SIPV4", "a source IPv4 address is given"), ("SIPV6", "a source IPv6 address is given"), ("SPO", "a source port is given"), ("DIPV4", "a destination IPv4 address is given"),
    ("DIPV6", "a destination IPv6 address is given"), ("DPO", "a destination port is given")] ++
  mWhole "8.2.244" 352 "it is a URI" ++
  mValues "8.2.245" 353 "Job Type" [(1, "the job is UE level measurements only"), (2, "the job is trace and UE level measurements")] ++
  (measurementTypes.map fun (v, f) => (⟨"8.2.245", 353, "", .has "Measurement Type value" v, "it asks for the " ++ f, true⟩ : IeMeaning)) ++
  secondsField "8.2.245" 353 "the time period" ++
  mFlags "8.2.246" 354 [("TWAMP", "TWAMP is meant"), ("OWAMP", "OWAMP is meant"), ("STAMP", "STAMP is meant"), ("OTHER", "another protocol without a bit of its own is meant")] ++
  mFlags "8.2.247" 357 [("MIND", "a minimum delay is given"), ("MAXD", "a maximum delay is given")] ++ msField "8.2.247" 357 "each delay" ++
  addressFlags "8.2.248" 358 "the measurement endpoint" ++
  mWhole "8.2.249" 359 "it lists capabilities that the operator configured in the UPF" ++
  mFlags "8.2.250" 360 [("IPBD", "the UPF detects packets with L3 and L4 filters"), ("MACD", "the UPF detects packets with Ethernet filters"), ("DPID", "the UPF inspects beyond L3 and L4")] ++
  mWhole "8.2.251" 364 "it refers to a configuration of the UPF" ++ mWhole "8.2.252" 365 "it gives dynamic information to detect headers" ++
  mWhole "8.2.253" 366 "it identifies a reporting endpoint" ++ mWhole "8.2.254" 367 "it refers to header handling control configured in the UPF" ++
  mValues "8.2.255" 368 "Action value" [(0, "the header field is to be detected"), (1, "the header field is to be removed"), (2, "information in the header field is to be replaced"), (3, "a header field is to be added")] ++
  mWhole "8.2.256" 369 "it refers to a configuration that identifies or builds a header field" ++ mWhole "8.2.257" 370 "it is a value of a header field" ++
  mValues "8.2.258" 371 "Condition value" [(0, "the action applies at every match"), (1, "the action applies at the first match only")] ++
  mWhole "8.2.259" 372 "it identifies header handling control information" ++ mWhole "8.2.260" 373 "it identifies a header handling control rule" ++
  mFlags "8.2.261" 374 [("V4", "an IPv4 address of the AS proxy is given"), ("V6", "an IPv6 address of the AS proxy is given"), ("PN", "a destination port is given")] ++
  mValues "8.2.261" 374 "Signaling method" [(0, "the signalling method is not said"), (1, "the signalling method is Connect-UDP")] ++
  mFlags "8.2.262" 375 [("PER", "reporting is periodic"), ("EVT", "reporting is on events"), ("IRE", "a report is due at once")] ++
  mValues "8.2.263" 376 "Failure cause" [(0, "the failure has no listed cause"), (1, "the connection to the endpoint could not be set up"), (2, "the connection to the endpoint was lost"),
    (3, "authentication with the endpoint failed")] ++
  mWhole "8.2.264" 377 "it identifies N6 delay measurement control information" ++ mWhole "8.2.265" 379 "it is the port of the measurement endpoint" ++
  mFlags "8.2.266" 380 [("OTRI", "only the first action per flow with the same header information is reported")] ++
  mFlags "8.2.267" 382 [("MPSNR", "the session moves because the SMF does not answer"), ("MPSSF", "the session moves because the SMF failed"), ("MPSAI", "the session moves as the SMF instructed")] ++
  mFlags "8.2.268" 384 psiNames ++ mWhole "8.2.268" 384 "importance 1 is the highest, 15 the lowest, 0 is not defined by the sender" ++
  mFlags "8.2.269" 385 [("MQREI", "the MoQ relay is enabled"), ("MQRAI", "the CP function asks for a MoQ relay address")] ++
  addressFlags "8.2.270" 387 "the MoQ relay" ++
  mValues "8.2.271" 388 "Transferring method" [(0, "the method is not said"), (1, "the information goes in a UDP option of the outer datagram")] ++
  mFlags "8.2.272" 389 [("UELM", "QoS monitoring is for UE level measurement")] ++
  mFlags "8.2.273" 390 [("INTP", "integrity protection is wanted"), ("CONP", "confidentiality protection is wanted")] ++
  mWhole "8.2.274" 391 "it is the HMAC key" ++ mWhole "8.2.275" 392 "it is the mode of RFC 4656" ++
  mWhole "8.2.276" 393 "it gives a key ID and its shared secret" ++
  mValues "8.2.277" 394 "Remaining Data Reporting Indication value" [(0, "the collected data are to be discarded"), (1, "the collected data are to be sent to the consumer")] ++
  mFlags "8.2.278" 395 [("TRUE", "expedited transfer is true"), ("FALSE", "expedited transfer is false")] ++
  mFlags "8.2.279" 396 [("SRM", "the session reflector is stateful")] ++
  mFlags "8.2.280" 398 [("TLMIP", "the outer DSCP is derived from the incoming packets")] ++
  mWhole "8.2.281" 402 "it is the value of a binding header without its name" ++
  mWhole "8.2.282" 403 "it is the importance for PDUs unmarked on N6, 1 the highest"

def allMeanings : List IeMeaning := ieMeanings ++ ieMeaningsNext

/-- A node says, of an element of its last message, whether a fact was so; a meaning of the table is about this fact and holds on the element.
From: 29.244 8.2.1 -/
structure IeMeant where
  meaning : IeMeaning
  said : Bool
deriving DecidableEq

def meantBy (s : PfcpStep) : List IeMeant := match s.happens with
  | .acts n (.meant t f b) => (elementsLastSentBy s n).flatMap fun x =>
    if x.type != t || x.read.isNone then [] else (allMeanings.filter fun m => m.type == t && m.figure == x.figure && m.fact == f && m.when.holds x x.got false).map (⟨·, b⟩)
  | _ => []

/-- What the values of an element stand for is so when the element is sent: a cause says whether and why a request is accepted or rejected, an interface says where packets come from or go,
a flag says what it names, a value what its table gives it, a unit what it counts, and a feature bit that the function supports the feature of this name. A value that says the contrary makes the fact not so. -/
abbrev elementsMeanWhatTheTextSays : Rule IeMeant where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.2"⟩, ⟨"29.244", "8.2.24"⟩, ⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.4"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.6"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.8"⟩, ⟨"29.244", "8.2.9"⟩, ⟨"29.244", "8.2.10"⟩, ⟨"29.244", "8.2.11"⟩, ⟨"29.244", "8.2.12"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.14"⟩, ⟨"29.244", "8.2.15"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.17"⟩, ⟨"29.244", "8.2.18"⟩, ⟨"29.244", "8.2.19"⟩, ⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.21"⟩, ⟨"29.244", "8.2.22"⟩, ⟨"29.244", "8.2.23"⟩, ⟨"29.244", "8.2.25"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"29.244", "8.2.27"⟩, ⟨"29.244", "8.2.28"⟩, ⟨"29.244", "8.2.29"⟩, ⟨"29.244", "8.2.30"⟩, ⟨"29.244", "8.2.31"⟩, ⟨"29.244", "8.2.32"⟩, ⟨"29.244", "8.2.33"⟩, ⟨"29.244", "8.2.34"⟩, ⟨"29.244", "8.2.35"⟩, ⟨"29.244", "8.2.36"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.40"⟩, ⟨"29.244", "8.2.41"⟩, ⟨"29.244", "8.2.42"⟩, ⟨"29.244", "8.2.43"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.45"⟩, ⟨"29.244", "8.2.46"⟩, ⟨"29.244", "8.2.47"⟩, ⟨"29.244", "8.2.48"⟩, ⟨"29.244", "8.2.49"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.51"⟩, ⟨"29.244", "8.2.52"⟩, ⟨"29.244", "8.2.53"⟩, ⟨"29.244", "8.2.54"⟩, ⟨"29.244", "8.2.55"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.57"⟩, ⟨"29.244", "8.2.58"⟩, ⟨"29.244", "8.2.59"⟩, ⟨"29.244", "8.2.60"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.64"⟩, ⟨"29.244", "8.2.65"⟩, ⟨"29.244", "8.2.66"⟩, ⟨"29.244", "8.2.67"⟩, ⟨"29.244", "8.2.68"⟩, ⟨"29.244", "8.2.69"⟩, ⟨"29.244", "8.2.70"⟩, ⟨"29.244", "8.2.71"⟩, ⟨"29.244", "8.2.72"⟩, ⟨"29.244", "8.2.73"⟩, ⟨"29.244", "8.2.74"⟩, ⟨"29.244", "8.2.75"⟩,
    ⟨"29.244", "8.2.76"⟩, ⟨"29.244", "8.2.77"⟩, ⟨"29.244", "8.2.78"⟩, ⟨"29.244", "8.2.79"⟩, ⟨"29.244", "8.2.80"⟩, ⟨"29.244", "8.2.81"⟩, ⟨"29.244", "8.2.83"⟩, ⟨"29.244", "8.2.84"⟩, ⟨"29.244", "8.2.85"⟩, ⟨"29.244", "8.2.86"⟩, ⟨"29.244", "8.2.87"⟩, ⟨"29.244", "8.2.88"⟩, ⟨"29.244", "8.2.89"⟩, ⟨"29.244", "8.2.90"⟩, ⟨"29.244", "8.2.91"⟩, ⟨"29.244", "8.2.92"⟩, ⟨"29.244", "8.2.93"⟩, ⟨"29.244", "8.2.94"⟩, ⟨"29.244", "8.2.95"⟩, ⟨"29.244", "8.2.96"⟩, ⟨"29.244", "8.2.97"⟩, ⟨"29.244", "8.2.98"⟩, ⟨"29.244", "8.2.99"⟩, ⟨"29.244", "8.2.100"⟩, ⟨"29.244", "8.2.101"⟩, ⟨"29.244", "8.2.102"⟩, ⟨"29.244", "8.2.103"⟩, ⟨"29.244", "8.2.104"⟩, ⟨"29.244", "8.2.105"⟩, ⟨"29.244", "8.2.106"⟩, ⟨"29.244", "8.2.107"⟩, ⟨"29.244", "8.2.108"⟩, ⟨"29.244", "8.2.109"⟩, ⟨"29.244", "8.2.110"⟩, ⟨"29.244", "8.2.111"⟩, ⟨"29.244", "8.2.112"⟩, ⟨"29.244", "8.2.113"⟩, ⟨"29.244", "8.2.114"⟩, ⟨"29.244", "8.2.115"⟩, ⟨"29.244", "8.2.116"⟩, ⟨"29.244", "8.2.117"⟩, ⟨"29.244", "8.2.118"⟩, ⟨"29.244", "8.2.119"⟩, ⟨"29.244", "8.2.120"⟩, ⟨"29.244", "8.2.121"⟩, ⟨"29.244", "8.2.122"⟩, ⟨"29.244", "8.2.123"⟩, ⟨"29.244", "8.2.124"⟩, ⟨"29.244", "8.2.125"⟩, ⟨"29.244", "8.2.126"⟩, ⟨"29.244", "8.2.127"⟩, ⟨"29.244", "8.2.128"⟩, ⟨"29.244", "8.2.129"⟩, ⟨"29.244", "8.2.130"⟩, ⟨"29.244", "8.2.131"⟩, ⟨"29.244", "8.2.132"⟩, ⟨"29.244", "8.2.133"⟩, ⟨"29.244", "8.2.134"⟩, ⟨"29.244", "8.2.135"⟩, ⟨"29.244", "8.2.136"⟩, ⟨"29.244", "8.2.137"⟩, ⟨"29.244", "8.2.138"⟩, ⟨"29.244", "8.2.139"⟩, ⟨"29.244", "8.2.140"⟩, ⟨"29.244", "8.2.141"⟩, ⟨"29.244", "8.2.142"⟩, ⟨"29.244", "8.2.143"⟩, ⟨"29.244", "8.2.144"⟩, ⟨"29.244", "8.2.145"⟩, ⟨"29.244", "8.2.146"⟩, ⟨"29.244", "8.2.147"⟩, ⟨"29.244", "8.2.148"⟩, ⟨"29.244", "8.2.149"⟩, ⟨"29.244", "8.2.150"⟩, ⟨"29.244", "8.2.151"⟩, ⟨"29.244", "8.2.152"⟩, ⟨"29.244", "8.2.153"⟩, ⟨"29.244", "8.2.154"⟩, ⟨"29.244", "8.2.155"⟩, ⟨"29.244", "8.2.156"⟩, ⟨"29.244", "8.2.157"⟩, ⟨"29.244", "8.2.158"⟩, ⟨"29.244", "8.2.159"⟩, ⟨"29.244", "8.2.160"⟩, ⟨"29.244", "8.2.161"⟩, ⟨"29.244", "8.2.162"⟩, ⟨"29.244", "8.2.163"⟩, ⟨"29.244", "8.2.164"⟩, ⟨"29.244", "8.2.165"⟩, ⟨"29.244", "8.2.166"⟩, ⟨"29.244", "8.2.167"⟩, ⟨"29.244", "8.2.168"⟩, ⟨"29.244", "8.2.169"⟩, ⟨"29.244", "8.2.170"⟩, ⟨"29.244", "8.2.171"⟩, ⟨"29.244", "8.2.172"⟩, ⟨"29.244", "8.2.173"⟩, ⟨"29.244", "8.2.174"⟩, ⟨"29.244", "8.2.175"⟩, ⟨"29.244", "8.2.176"⟩, ⟨"29.244", "8.2.177"⟩, ⟨"29.244", "8.2.178"⟩, ⟨"29.244", "8.2.179"⟩, ⟨"29.244", "8.2.180"⟩, ⟨"29.244", "8.2.181"⟩, ⟨"29.244", "8.2.182"⟩, ⟨"29.244", "8.2.183"⟩, ⟨"29.244", "8.2.184"⟩, ⟨"29.244", "8.2.185"⟩, ⟨"29.244", "8.2.186"⟩, ⟨"29.244", "8.2.187"⟩, ⟨"29.244", "8.2.188"⟩, ⟨"29.244", "8.2.189"⟩, ⟨"29.244", "8.2.190"⟩, ⟨"29.244", "8.2.191"⟩, ⟨"29.244", "8.2.192"⟩, ⟨"29.244", "8.2.193"⟩, ⟨"29.244", "8.2.194"⟩, ⟨"29.244", "8.2.195"⟩, ⟨"29.244", "8.2.196"⟩, ⟨"29.244", "8.2.197"⟩, ⟨"29.244", "8.2.198"⟩, ⟨"29.244", "8.2.199"⟩, ⟨"29.244", "8.2.200"⟩, ⟨"29.244", "8.2.201"⟩, ⟨"29.244", "8.2.202"⟩, ⟨"29.244", "8.2.203"⟩, ⟨"29.244", "8.2.204"⟩, ⟨"29.244", "8.2.205"⟩, ⟨"29.244", "8.2.206"⟩, ⟨"29.244", "8.2.207"⟩, ⟨"29.244", "8.2.208"⟩, ⟨"29.244", "8.2.209"⟩, ⟨"29.244", "8.2.210"⟩, ⟨"29.244", "8.2.211"⟩, ⟨"29.244", "8.2.212"⟩, ⟨"29.244", "8.2.213"⟩, ⟨"29.244", "8.2.214"⟩, ⟨"29.244", "8.2.215"⟩, ⟨"29.244", "8.2.216"⟩, ⟨"29.244", "8.2.217"⟩, ⟨"29.244", "8.2.218"⟩, ⟨"29.244", "8.2.219"⟩, ⟨"29.244", "8.2.220"⟩, ⟨"29.244", "8.2.221"⟩, ⟨"29.244", "8.2.222"⟩, ⟨"29.244", "8.2.223"⟩, ⟨"29.244", "8.2.224"⟩, ⟨"29.244", "8.2.225"⟩, ⟨"29.244", "8.2.226"⟩, ⟨"29.244", "8.2.227"⟩, ⟨"29.244", "8.2.229"⟩, ⟨"29.244", "8.2.230"⟩, ⟨"29.244", "8.2.231"⟩, ⟨"29.244", "8.2.232"⟩, ⟨"29.244", "8.2.233"⟩, ⟨"29.244", "8.2.234"⟩, ⟨"29.244", "8.2.235"⟩, ⟨"29.244", "8.2.236"⟩, ⟨"29.244", "8.2.237"⟩, ⟨"29.244", "8.2.238"⟩, ⟨"29.244", "8.2.239"⟩, ⟨"29.244", "8.2.240"⟩, ⟨"29.244", "8.2.241"⟩, ⟨"29.244", "8.2.242"⟩, ⟨"29.244", "8.2.243"⟩, ⟨"29.244", "8.2.244"⟩, ⟨"29.244", "8.2.245"⟩, ⟨"29.244", "8.2.246"⟩, ⟨"29.244", "8.2.247"⟩, ⟨"29.244", "8.2.248"⟩, ⟨"29.244", "8.2.249"⟩, ⟨"29.244", "8.2.250"⟩, ⟨"29.244", "8.2.251"⟩, ⟨"29.244", "8.2.252"⟩, ⟨"29.244", "8.2.253"⟩, ⟨"29.244", "8.2.254"⟩, ⟨"29.244", "8.2.255"⟩, ⟨"29.244", "8.2.256"⟩, ⟨"29.244", "8.2.257"⟩, ⟨"29.244", "8.2.258"⟩, ⟨"29.244", "8.2.259"⟩, ⟨"29.244", "8.2.260"⟩, ⟨"29.244", "8.2.261"⟩, ⟨"29.244", "8.2.262"⟩, ⟨"29.244", "8.2.263"⟩, ⟨"29.244", "8.2.264"⟩, ⟨"29.244", "8.2.265"⟩, ⟨"29.244", "8.2.266"⟩, ⟨"29.244", "8.2.267"⟩, ⟨"29.244", "8.2.268"⟩, ⟨"29.244", "8.2.269"⟩, ⟨"29.244", "8.2.270"⟩, ⟨"29.244", "8.2.271"⟩, ⟨"29.244", "8.2.272"⟩, ⟨"29.244", "8.2.273"⟩, ⟨"29.244", "8.2.274"⟩, ⟨"29.244", "8.2.275"⟩, ⟨"29.244", "8.2.276"⟩, ⟨"29.244", "8.2.277"⟩, ⟨"29.244", "8.2.278"⟩, ⟨"29.244", "8.2.279"⟩, ⟨"29.244", "8.2.280"⟩, ⟨"29.244", "8.2.281"⟩, ⟨"29.244", "8.2.282"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.meaning ∈ allMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"8.2.7", 25, "", .is "UL Gate" 0, "uplink traffic may be forwarded", true⟩, true⟩
  broken := ⟨⟨"8.2.7", 25, "", .is "UL Gate" 0, "uplink traffic may be forwarded", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsMeanWhatTheTextSays.watch : Watch elementsMeanWhatTheTextSays where read := observe meantBy

/-! ## Values kept for later -/

/-- A value that this release keeps for later, and the value as which a receiver takes it. `written`: the values of the field concerned.
From: 29.244 8.2.1, 29.244 8.2.7, 29.244 8.2.29, 29.244 8.2.34, 29.244 8.2.35, 29.244 8.2.61, 29.244 8.2.63, 29.244 8.2.78, 29.244 8.2.80, 29.244 8.2.126, 29.244 8.2.196, 29.244 8.2.263 -/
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
  ⟨"8.2.63", 94, "Additional Uplink Time Unit", [5, 6, 7], 0⟩, ⟨"8.2.63", 94, "Additional Downlink Time Unit", [5, 6, 7], 0⟩,
  ⟨"8.2.78", 112, "Timer unit", [5, 6], 1⟩,
  ⟨"8.2.80", 114, "Rule ID Type", (List.range 25).map (· + 7), 1⟩,
  ⟨"8.2.126", 173, "Weight Value", (List.range 155).map (· + 101), 0⟩,
  ⟨"8.2.196", 288, "Packet Loss Rate value", (List.range 155).map (· + 101), 0⟩,
  ⟨"8.2.263", 376, "Failure cause", (List.range 252).map (· + 4), 0⟩]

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
a timer unit 5 or 6 as minutes, also for the Graceful Release Period; a metric, a weight or a packet loss rate over 100 as 0; a flow direction from 4 as unspecified; a time unit of a packet rate from 5 as minutes;
a Rule ID Type from 7 as a FAR; a failure cause of N6 delay measurement from 4 as unspecified. -/
abbrev laterValuesAreTakenAsTheTextSays : Rule ValueTaken where
  sources := [⟨"29.244", "8.2.1"⟩, ⟨"29.244", "8.2.7"⟩, ⟨"29.244", "8.2.29"⟩, ⟨"29.244", "8.2.35"⟩, ⟨"29.244", "8.2.34"⟩, ⟨"29.244", "8.2.61"⟩, ⟨"29.244", "8.2.63"⟩,
    ⟨"29.244", "8.2.78"⟩, ⟨"29.244", "8.2.80"⟩, ⟨"29.244", "8.2.126"⟩, ⟨"29.244", "8.2.196"⟩, ⟨"29.244", "8.2.263"⟩]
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
