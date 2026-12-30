"""Turn a recording of the interop lab into the lines of a capture, `captures/*.tsv` (see the README).

    python tools/capture.py <recording.pcap> <capture.tsv>      write the capture, print what was left out
    python tools/capture.py <recording.pcap> -                  the same on standard output
    python tools/capture.py --after 8 <recording.pcap> <capture.tsv>   leave out what comes before second 8 (see `cut`)

The recording is a pcap file taken on the bridge of the lab (`tcpdump -w`, Ethernet, IPv4). What it becomes:

| Protocol of the line | From | Payload |
|---|---|---|
| `pfcp` | UDP port 8805 | the PFCP message(s) of the datagram, as they are |
| `gtpu` | UDP port 2152 | the datagram, packed as `FiveG/Gtpu/Events.lean` says |
| `ngap-ies` | SCTP, NGAP | the message as `FiveG/Ngap/Events.lean` writes it: names, nesting and values of the tables of 38.413 9.2 and 9.3 |
| `nas-5gs` | each NAS-PDU of an NGAP message | the NAS message as sent; the plain message in the last column when it was protected |
| `http` | HTTP/2 on the SBI port | each request and response, rewritten as HTTP/1.1 writes it (`FiveG/Http.lean`) |

tshark dissects NGAP (APER) and HTTP/2 (HPACK); UDP is read directly. The names of the NGAP elements come from the 38.413 ASN.1
identifiers (`NGAP_IDS`, `COMPONENTS`, `ALTERNATIVES` below) and the words of an ENUMERATED from the tables of the library
(`FiveG/Ngap/ElementTables.lean`), never from what Wireshark calls them. An element that is not in these tables is not guessed:
its message is left out if it is an IE of the message, otherwise it is written as a stand-in, its name with no value and no
part, which the vocabulary reads as "not known". Both are counted and printed.

The line number is the number of the frame in the recording times 100, plus the place of the message in the frame: a frame can
carry several NGAP messages, an NGAP message several NAS messages. The time is in microseconds since the first frame.

Besides the messages, the program says only what the laboratory decides (`LAB`):
- what each node is: `holds isUe`, `holds isNetwork` (NAS), `nodeIs` (NGAP), `GTP-U is configured` with the kind of node and its
  address and `tunnelsWritten := false`, since the tunnels are not written (GTP-U), `SBI is configured` with the NF type (SBI).
  The PFCP nodes are named `smf` and `upf`, which tells their side. The GTP-U configuration keeps the defaults of the vocabulary
  for what it does not say: the extension headers, the optional uses of a frame.
- the end: a node that has sent and received nothing of a protocol during the last `QUIET` microseconds of the recording, 20 seconds, is
  said to have had all the time it needs (`settles`, `settled`, `GTP-U settled`, `PFCP has had its time`, `SBI settled`), at the
  end of the recording. 20 seconds is more than the NAS timers that guard an answer (T3550, T3560, T3570: 6 s; T3580 to T3582:
  16 s) and more than the T3-RESPONSE of GTP-U and the T1 of PFCP of the lab.
- one phone: every UE-associated NGAP connection is that phone, `UE1` and `NW1` for NAS, number 1 for NGAP. NGAP messages about
  no UE are numbered 2 and up, one number for each pair of an NG-RAN node and an AMF.
- the UP transport layer information of NGAP is a number for each endpoint (address and TEID), from 1, in the order seen.

What the program leaves out, and counts: transport (TCP and SCTP without data, ARP), HTTP/2 frames that carry no message (SETTINGS,
WINDOW_UPDATE, PING, RST_STREAM, GOAWAY), IP fragments, NAS messages ciphered with another algorithm than NEA0 (no key is used),
and any packet of another protocol.
"""
import argparse, collections, re, struct, subprocess, sys, xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TSHARK = r"C:\Program Files\Wireshark\tshark.exe"
QUIET = 20_000_000
SBI_PORT = 7777
# The laboratory: Open5GS 2.7.5 and UERANSIM 3.2.6 in Docker, on the bridge 172.31.0.0/24.
LAB = {"phones": 1, "nodes": {
    "172.31.0.10": ("nrf", "NRF"), "172.31.0.11": ("ausf", "AUSF"), "172.31.0.12": ("udm", "UDM"), "172.31.0.13": ("udr", "UDR"),
    "172.31.0.14": ("pcf", "PCF"), "172.31.0.15": ("nssf", "NSSF"), "172.31.0.16": ("bsf", "BSF"), "172.31.0.20": ("amf", "AMF"),
    "172.31.0.21": ("smf", "SMF"), "172.31.0.22": ("upf", "UPF"), "172.31.0.30": ("gnb", "gNB")}}


class Unknown(Exception): pass


# ---------------------------------------------------------------- reading the recording

def frames(path):
    """(number, microseconds, bytes of the Ethernet frame) of a pcap file."""
    data = Path(path).read_bytes()
    magic = data[:4]
    e, nano = {b"\xd4\xc3\xb2\xa1": ("<", False), b"\xa1\xb2\xc3\xd4": (">", False), b"\x4d\x3c\xb2\xa1": ("<", True), b"\xa1\xb2\x3c\x4d": (">", True)}.get(magic, (None, None))
    if e is None: raise SystemExit(f"{path}: not a pcap file (pcapng is not read)")
    if struct.unpack(e + "I", data[20:24])[0] != 1: raise SystemExit(f"{path}: the link layer is not Ethernet")
    off, n = 24, 0
    while off + 16 <= len(data):
        s, f, incl, _ = struct.unpack(e + "IIII", data[off:off + 16]); n += 1
        yield n, s * 1_000_000 + (f // 1000 if nano else f), data[off + 16:off + 16 + incl]
        off += 16 + incl


def ip_of(frame):
    """The IPv4 packet of an Ethernet frame: dict, or None."""
    t, p = struct.unpack(">H", frame[12:14])[0], 14
    while t == 0x8100: t, p = struct.unpack(">H", frame[p + 2:p + 4])[0], p + 4
    if t != 0x0800: return None
    h = frame[p:]; ihl = (h[0] & 15) * 4; total = struct.unpack(">H", h[2:4])[0]; fl = struct.unpack(">H", h[6:8])[0]
    return {"src": h[12:16], "dst": h[16:20], "dscp": h[1] >> 2, "proto": h[9], "fragment": bool(fl & 0x2000 or fl & 0x1fff), "payload": h[ihl:total]}


def dotted(b): return ".".join(str(x) for x in b)


# ---------------------------------------------------------------- packing, as the vocabularies read it

def join(parts): return b"".join(len(p).to_bytes(4, "big") + p for p in parts)
def n8(n): return n.to_bytes(8, "big")
def boolean(b): return bytes([1 if b else 0])

GTP_KINDS = ["rnc", "sgsn", "ggsn", "enb", "sgw", "epdg", "pgw", "twan", "mme", "gnb", "ngEnb", "n3iwf", "upf", "mbUpf", "mbmsGw", "wlanTermination", "other"]
USED_FIELDS = ["spareBit", "sequenceNumber", "npduNumber", "nextExtension", "restartCounter", "elementSpare", "serviceClass", "frameSpare", "qfi", "rqi", "ppi", "qmp", "delays",
               "d1Indication", "flowSequence", "mbsSequence", "congestion", "bitrate", "setSpare", "setQfi"]


def datagram(ip, udp):
    """`FiveG.Gtpu.Datagram`, packed."""
    return join([ip["src"], ip["dst"], udp["payload"], n8(udp["sport"]), n8(udp["dport"]), n8(17), n8(ip["dscp"]), n8(0), boolean(udp["checksum"] == 0), b""])


def gtp_configured(kind, address):
    """`GtpuAct.configured`: the kind and the address; the tunnels are not written; the rest is the default of `NodeConfig`."""
    return join([bytes([GTP_KINDS.index(kind)]), join([address]), join([n8(x) for x in [0x03, 0x04, 0x20, 0x40, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0xc0]]),
                 boolean(False), boolean(False), boolean(False), b"", boolean(False), b"", b"", boolean(False), join([bytes([USED_FIELDS.index(u)]) for u in ["delays", "congestion", "bitrate"]])])


def sbi_configured(nf_type):
    """`SbiAct.configured`: a network function of this type; nothing else is said of it."""
    return join([b"\x00", nf_type.encode(), b"", b"", b"", b"", boolean(False), boolean(True)])


def nas_act(saying, name="", about=b""):
    """`FiveG.Nas.Act.payload`, without access."""
    return bytes([["cause", "deed", "omission", "fact", "noFact", "settled"].index(saying), 0, len(name)]) + name.encode() + b"\x00" + about


def put_nat(n):
    d = n.to_bytes((n.bit_length() + 7) // 8, "big") if n else b""
    return bytes([len(d)]) + d
def ue_of(data): return int.from_bytes(data[1:1 + data[0]], "big")      # the number put_nat put first
def put_text(s): b = s.encode("latin-1"); return put_nat(len(b)) + b


class Ie:
    """An NGAP IE as `FiveG.Ngap.Ie`: a name, a value (None, int, str or bytes) and parts."""
    def __init__(self, name, value=None, parts=()): self.name, self.value, self.parts = name, value, list(parts)
    def octets(self):
        v = self.value
        val = b"\x00" if v is None else b"\x01" + put_nat(v) if isinstance(v, int) else b"\x02" + put_text(v) if isinstance(v, str) else b"\x03" + put_nat(len(v)) + bytes(v)
        return put_text(self.name) + val + put_nat(len(self.parts)) + b"".join(p.octets() for p in self.parts)
    def walk(self):
        yield self
        for p in self.parts: yield from p.walk()
    def __repr__(self): return f"{self.name}={self.value!r}{self.parts if self.parts else ''}"


def ngap_message(name, ies, criticality):
    return put_text(name) + put_nat(len(ies)) + b"".join(i.octets() for i in ies) + put_nat(len(criticality)) + b"".join(put_text(n) + bytes([c]) for n, c in criticality)


def ngap_act(ue, detail=""):
    """`FiveG.Ngap.Act.octets` of an act with no session, flow, number or IE, after the UE."""
    return put_nat(ue) + b"\x00\x00\x01" + put_text(detail) + put_nat(0) + put_nat(0)


# ---------------------------------------------------------------- NGAP: from the ASN.1 of 38.413 9.4 to the tables of 9.2 and 9.3

# The protocol IEs, by the identifier of their id: the name of their row.
NGAP_IDS = {
    "AMF-UE-NGAP-ID": "AMF UE NGAP ID", "RAN-UE-NGAP-ID": "RAN UE NGAP ID", "NAS-PDU": "NAS-PDU", "UserLocationInformation": "User Location Information",
    "RRCEstablishmentCause": "RRC Establishment Cause", "UEContextRequest": "UE Context Request", "FiveG-S-TMSI": "5G-S-TMSI", "AMFSetID": "AMF Set ID",
    "AllowedNSSAI": "Allowed NSSAI", "GlobalRANNodeID": "Global RAN Node ID", "RANNodeName": "RAN Node Name", "SupportedTAList": "Supported TA List",
    "DefaultPagingDRX": "Default Paging DRX", "AMFName": "AMF Name", "ServedGUAMIList": "Served GUAMI List", "RelativeAMFCapacity": "Relative AMF Capacity",
    "PLMNSupportList": "PLMN Support List", "CriticalityDiagnostics": "Criticality Diagnostics", "GUAMI": "GUAMI", "UESecurityCapabilities": "UE Security Capabilities",
    "SecurityKey": "Security Key", "MaskedIMEISV": "Masked IMEISV", "UEAggregateMaximumBitRate": "UE Aggregate Maximum Bit Rate", "UERadioCapability": "UE Radio Capability",
    "PDUSessionResourceSetupListSUReq": "PDU Session Resource Setup Request List", "PDUSessionResourceSetupListCxtReq": "PDU Session Resource Setup Request List",
    "PDUSessionResourceSetupListSURes": "PDU Session Resource Setup Response List", "PDUSessionResourceSetupListCxtRes": "PDU Session Resource Setup Response List",
    "PDUSessionResourceFailedToSetupListSURes": "PDU Session Resource Failed to Setup List", "PDUSessionResourceFailedToSetupListCxtRes": "PDU Session Resource Failed to Setup List",
    "PDUSessionResourceToReleaseListRelCmd": "PDU Session Resource to Release List", "PDUSessionResourceReleasedListRelRes": "PDU Session Resource Released List",
    "PDUSessionResourceListCxtRelCpl": "PDU Session Resource List", "UE-NGAP-IDs": "UE NGAP IDs", "Cause": "Cause", "TimeToWait": "Time to Wait",
    "PDUSessionAggregateMaximumBitRate": "PDU Session Aggregate Maximum Bit Rate", "UL-NGU-UP-TNLInformation": "UL NG-U UP TNL Information",
    "PDUSessionType": "PDU Session Type", "QosFlowSetupRequestList": "QoS Flow Setup Request List", "SecurityIndication": "Security Indication",
    "NetworkInstance": "Network Instance", "DataForwardingNotPossible": "Data Forwarding Not Possible", "RANPagingPriority": "RAN Paging Priority",
}
# The CHOICEs that a message writes by their alternative alone (`choices` of FiveG/Ngap/Tables.lean).
MESSAGE_CHOICES = {"UE NGAP IDs"}
# The components of the SEQUENCEs, by their ASN.1 identifier (tshark writes "-" as "_"): the name of their row.
COMPONENTS = {
    "pLMNIdentity": "PLMN Identity", "tAC": "TAC", "nR_CGI": "NR CGI", "nRCellIdentity": "NR Cell Identity", "NRCellIdentity": "NR Cell Identity", "tAI": "TAI",
    "timeStamp": "Age of Location", "gNB_ID": "gNB ID", "broadcastPLMNList": "Broadcast PLMN List", "tAISliceSupportList": "TAI Slice Support List",
    "sliceSupportList": "Slice Support List", "s_NSSAI": "S-NSSAI", "gUAMI": "GUAMI", "backupAMFName": "Backup AMF Name", "aMFRegionID": "AMF Region ID",
    "aMFSetID": "AMF Set ID", "aMFPointer": "AMF Pointer", "fiveG_TMSI": "5G-TMSI",
    "nRencryptionAlgorithms": "NR Encryption Algorithms", "nRintegrityProtectionAlgorithms": "NR Integrity Protection Algorithms",
    "eUTRAencryptionAlgorithms": "E-UTRA Encryption Algorithms", "eUTRAintegrityProtectionAlgorithms": "E-UTRA Integrity Protection Algorithms",
    "uEAggregateMaximumBitRateDL": "UE Aggregate Maximum Bit Rate Downlink", "uEAggregateMaximumBitRateUL": "UE Aggregate Maximum Bit Rate Uplink",
    "pDUSessionAggregateMaximumBitRateDL": "PDU Session Aggregate Maximum Bit Rate Downlink", "pDUSessionAggregateMaximumBitRateUL": "PDU Session Aggregate Maximum Bit Rate Uplink",
    "pDUSessionID": "PDU Session ID", "pDUSessionNAS_PDU": "PDU Session NAS-PDU",
    "pDUSessionResourceSetupRequestTransfer": "PDU Session Resource Setup Request Transfer", "pDUSessionResourceSetupResponseTransfer": "PDU Session Resource Setup Response Transfer",
    "pDUSessionResourceSetupUnsuccessfulTransfer": "PDU Session Resource Setup Unsuccessful Transfer",
    "pDUSessionResourceReleaseCommandTransfer": "PDU Session Resource Release Command Transfer", "pDUSessionResourceReleaseResponseTransfer": "PDU Session Resource Release Response Transfer",
    "qosFlowIdentifier": "QoS Flow Identifier", "qosFlowLevelQosParameters": "QoS Flow Level QoS Parameters", "qosCharacteristics": None, "fiveQI": "5QI",
    "allocationAndRetentionPriority": "Allocation and Retention Priority", "priorityLevelARP": "Priority Level", "pre_emptionCapability": "Pre-emption Capability",
    "pre_emptionVulnerability": "Pre-emption Vulnerability", "dLQosFlowPerTNLInformation": "DL QoS Flow per TNL Information",
    "uPTransportLayerInformation": "UP Transport Layer Information", "associatedQosFlowList": "Associated QoS Flow List", "cause": "Cause",
    "aMF_UE_NGAP_ID": "AMF UE NGAP ID", "rAN_UE_NGAP_ID": "RAN UE NGAP ID", "AMF_UE_NGAP_ID": "AMF UE NGAP ID", "RAN_UE_NGAP_ID": "RAN UE NGAP ID", "e_RAB_ID": "E-RAB ID", "qosFlowMappingIndication": "QoS Flow Mapping Indication",
}
# The alternatives of the CHOICEs: the rows that are written in their place. `[]`: the alternative has the name of the CHOICE and is written once.
ALTERNATIVES = {
    "userLocationInformationNR": ["NR user location information"], "userLocationInformationEUTRA": ["E-UTRA user location information"],
    "globalGNB_ID": ["gNB", "Global gNB ID"], "globalNgENB_ID": ["ng-eNB", "Global ng-eNB ID"], "gNB_ID": [],
    "uE_NGAP_ID_pair": ["UE NGAP ID pair"], "aMF_UE_NGAP_ID": ["AMF UE NGAP ID"],
    "nonDynamic5QI": ["Non-dynamic 5QI", "Non Dynamic 5QI Descriptor"], "dynamic5QI": ["Dynamic 5QI", "Dynamic 5QI Descriptor"],
}
# The groups of the Cause: the row of the table that gives its words.
CAUSE_GROUPS = {"radioNetwork": "Radio Network Layer Cause", "transport": "Transport Layer Cause", "nas": "NAS Cause", "protocol": "Protocol Cause", "misc": "Miscellaneous Cause"}
# What a value that is not made of others is, by its ASN.1 identifier or type. `("enum", row)`: an ENUMERATED with the words of that row.
LEAVES = {
    **{k: "num" for k in ["RAN_UE_NGAP_ID", "AMF_UE_NGAP_ID", "aMF_UE_NGAP_ID", "rAN_UE_NGAP_ID", "RelativeAMFCapacity", "pDUSessionID", "qosFlowIdentifier", "fiveQI",
                          "priorityLevelARP", "pDUSessionAggregateMaximumBitRateDL", "pDUSessionAggregateMaximumBitRateUL", "uEAggregateMaximumBitRateDL",
                          "uEAggregateMaximumBitRateUL", "e_RAB_ID", "RANPagingPriority"]},
    **{k: "raw" for k in ["NAS_PDU", "pDUSessionNAS_PDU", "timeStamp", "fiveG_TMSI", "UERadioCapability", "nRencryptionAlgorithms", "nRintegrityProtectionAlgorithms",
                          "eUTRAencryptionAlgorithms", "eUTRAintegrityProtectionAlgorithms", "NetworkInstance"]},
    **{k: "bits" for k in ["gNB_ID", "NRCellIdentity", "nRCellIdentity", "aMFRegionID", "aMFSetID", "AMFSetID", "aMFPointer", "SecurityKey", "MaskedIMEISV"]},
    "pLMNIdentity": "plmn", "tAC": "tac", "AMFName": "text", "RANNodeName": "text", "backupAMFName": "text",
    "RRCEstablishmentCause": ("enum", "RRC Establishment Cause"), "PagingDRX": ("enum", "Paging DRX"), "PDUSessionType": ("enum", "PDU Session Type"),
    "pre_emptionCapability": ("enum", "Pre-emption Capability"), "pre_emptionVulnerability": ("enum", "Pre-emption Vulnerability"),
    "qosFlowMappingIndication": ("enum", "QoS Flow Mapping Indication"), "TimeToWait": ("enum", "Time to Wait"),
    "UEContextRequest": ("words", ["requested"]),                       # 38.413 9.2.5.1: ENUMERATED (requested, ...)
}
BIT_LENGTHS = {"NRCellIdentity": 36, "nRCellIdentity": 36}
TRANSFERS = {k for k, v in COMPONENTS.items() if v and v.endswith("Transfer")}
ENDPOINTS = {"UPTransportLayerInformation", "uPTransportLayerInformation"}


def library_words(root=ROOT):
    """The words of each ENUMERATED row of the NGAP element tables, by the name of the row."""
    out = {}
    for f in (root / "FiveG/Ngap").glob("*Tables.lean"):
        for name, words in re.findall(r'(?:req|opt|cond|one) "([^"]+)" \(\.words \[([^\]]*)\]', f.read_text(encoding="utf-8")):
            out.setdefault(name, []).append(re.findall(r'"([^"]*)"', words))
    return {k: v[0] for k, v in out.items() if all(w == v[0] for w in v)}


def library_titles(root=ROOT):
    """The titles of the NGAP messages, by their letters in lower case."""
    out = {}
    for f in (root / "FiveG/Ngap").glob("*.lean"):
        for t in re.findall(r'MessageTable := ⟨"([^"]+)"', f.read_text(encoding="utf-8")): out[key(t)] = t
    return out


def key(s): return re.sub(r"[^a-z0-9]", "", s.lower())


def abbrev(f):
    """The ASN.1 identifier or type of a field of tshark: `ngap.globalGNB_ID.gNB_ID` is `gNB_ID`."""
    return re.sub(r"_element$", "", f.get("name", "")[5:]).split(".")[-1] if f.get("name", "").startswith("ngap.") else ""
def kids(f): return [c for c in f if c.tag == "field" and not c.get("name", "").startswith("per.") and c.get("hide") != "yes" and (c.get("name", "").startswith("ngap.") or c.get("name") == "")]
def items(f): return [c for c in kids(f) if c.get("name") == "" and c.get("show", "").startswith("Item ")]
def hexval(f): return bytes.fromhex(f.get("value", ""))


class Ngap:
    """Turns the NGAP of tshark's PDML into messages of the vocabulary."""
    def __init__(self, root=ROOT):
        self.words, self.titles, self.endpoints, self.stand_ins = library_words(root), library_titles(root), {}, collections.Counter()

    def enum(self, row, index):
        w = self.words.get(row)
        if w is None or index >= len(w): raise Unknown(f"ENUMERATED {row} value {index}")
        return w[index]

    def endpoint(self, f):
        tunnel = kids(f)
        if len(tunnel) != 1 or abbrev(tunnel[0]) != "gTPTunnel": raise Unknown("UP transport layer information other than a GTP tunnel")
        parts = {abbrev(c): hexval(c) for c in kids(tunnel[0])}
        return self.endpoints.setdefault((parts.get("transportLayerAddress"), parts.get("gTP_TEID")), len(self.endpoints) + 1)

    def leaf(self, name, f, a):
        kind = LEAVES.get(a)
        if kind is None: raise Unknown(f"value {a}")
        if kind == "num": return Ie(name, int(f.get("show")))
        if kind == "raw": return Ie(name, hexval(f))
        if kind == "text": return Ie(name, f.get("show"))
        if kind == "tac": return Ie(name, int.from_bytes(hexval(f), "big"))
        if kind == "plmn":
            d = [x for b in hexval(f) for x in (b & 15, b >> 4) if x != 15]
            return Ie(name, int("".join(map(str, d))))
        if kind == "bits":
            m = re.search(r"\[bit length (\d+)", f.get("showname", "")); n = int(m[1]) if m else BIT_LENGTHS.get(a)
            if n is None: raise Unknown(f"length of the BIT STRING {a}")
            return Ie(name, "".join(f"{b:08b}" for b in bytes.fromhex(f.get("unmaskedvalue") or f.get("value", "")))[:n])
        if kind[0] == "enum": return Ie(name, self.enum(kind[1], int(f.get("show"))))
        if kind[0] == "words":
            i = int(f.get("show"))
            if i >= len(kind[1]): raise Unknown(f"ENUMERATED {a} value {i}")
            return Ie(name, kind[1][i])

    def value(self, name, f):
        """The IE `name` whose ASN.1 value is the field `f`; a CHOICE gives the IEs of its alternative, so this is a list."""
        a, ch = abbrev(f), kids(f)
        if a in ENDPOINTS: return [Ie(name, self.endpoint(f))]
        if a == "s_NSSAI":
            p = {abbrev(c): hexval(c) for c in ch}
            return [Ie(name, p.get("sST", b"") + p.get("sD", b""))]
        if a in ("Cause", "cause"):
            if len(ch) != 1 or abbrev(ch[0]) not in CAUSE_GROUPS: raise Unknown("Cause group")
            return [Ie(name, self.enum(CAUSE_GROUPS[abbrev(ch[0])], int(ch[0].get("show"))))]
        choice = len(ch) == 1 and re.search(r"\(\d+\)$", f.get("showname", "")) and not f.get("name", "").endswith("_element") and abbrev(ch[0]) in ALTERNATIVES
        if not ch or (a in LEAVES and not choice): return [self.leaf(name, f, a)]
        if a in TRANSFERS:
            if len(ch) != 1: raise Unknown(f"content of {a}")
            return [Ie(name, None, self.sequence(ch[0]))]
        if items(f) and len(items(f)) == len(ch):
            return [Ie(name, None, [Ie("Item", None, self.item(i)) for i in ch])]
        if len(ch) == 1 and re.search(r"\(\d+\)$", f.get("showname", "")) and not f.get("name", "").endswith("_element"):
            alt = abbrev(ch[0])
            if not choice: raise Unknown(f"alternative {alt}")
            path = ALTERNATIVES[alt]
            if not path: return self.value(name, ch[0])
            inner = self.value(path[-1], ch[0])
            for p in reversed(path[:-1]): inner = [Ie(p, None, inner)]
            return inner if name is None or name in MESSAGE_CHOICES else [Ie(name, None, inner)]
        if f.get("name", "").endswith("_element"): return [Ie(name, None, self.sequence(f))]
        raise Unknown(f"form of {a}")

    def item(self, wrapper):
        ch = kids(wrapper)
        if len(ch) != 1: raise Unknown("item of a list")
        if abbrev(ch[0]) in ("ProtocolIE_Field", "ProtocolExtensionField", "ProtocolIE_SingleContainer"): return self.field(ch[0])[0]
        return self.sequence(ch[0])

    def sequence(self, f):
        out = []
        for c in kids(f):
            a = abbrev(c)
            if a in ("protocolIEs", "iE_Extensions", "protocolExtensions"):
                for w in kids(c): out += self.item(w)
                continue
            if a not in COMPONENTS: raise Unknown(f"component {a}")
            name = COMPONENTS[a]
            try: out += self.value(name, c)
            except Unknown as e:
                if name is None: raise
                self.stand_ins[f"{name}: {e}"] += 1; out.append(Ie(name))
        return out

    def field(self, f):
        """A ProtocolIE-Field: its IEs and its criticality."""
        p = {c.get("name"): c for c in f if c.tag == "field"}
        m = re.match(r"id: id-(\S+) \(", p["ngap.id"].get("showname", ""))
        if not m or m[1] not in NGAP_IDS: raise Unknown(f"IE {m[1] if m else '?'}")
        crit = int(p["ngap.criticality"].get("show"))
        value = [c for k, c in p.items() if k.startswith("ngap.") and k not in ("ngap.id", "ngap.criticality")]
        if len(value) != 1 or len(kids(value[0])) != 1: raise Unknown(f"value of {m[1]}")
        return self.value(NGAP_IDS[m[1]], kids(value[0])[0]), (NGAP_IDS[m[1]], crit)

    def message(self, proto):
        """(title, IEs, criticalities) of one NGAP PDU of the PDML."""
        pdu = next(c for c in proto.iter("field") if c.get("name") == "ngap.NGAP_PDU")
        outcome = kids(pdu)[0]
        p = {c.get("name"): c for c in kids(outcome)}
        value = next(c for k, c in p.items() if k.endswith("value_element"))
        body = kids(value)[0]
        title = self.titles.get(key(abbrev(body)))
        if title is None: raise Unknown(f"message {abbrev(body)}")
        ies, crit = [], [("Message Type", int(p["ngap.criticality"].get("show")))]
        for w in kids(next(c for c in kids(body) if abbrev(c) == "protocolIEs")):
            got, c = self.field(kids(w)[0]); ies += got; crit.append(c)
        return title, ies, crit


# ---------------------------------------------------------------- NAS

class Nas:
    """The NAS messages of one phone: the plain message of a protected one, when the ciphering is NEA0."""
    def __init__(self): self.cipher = None
    def plain(self, pdu):
        """(plain message or None, reason it is not converted or None)."""
        if len(pdu) < 3 or pdu[0] != 0x7e or pdu[1] & 15 == 0: return None, None
        sht, inner = pdu[1] & 15, pdu[7:]
        if sht in (2, 4) and self.cipher != 0: return None, "NAS ciphered with an unknown algorithm" if self.cipher is not None else "NAS ciphered before any SECURITY MODE COMMAND"
        if len(inner) >= 4 and inner[0] == 0x7e and inner[2] == 0x5d: self.cipher = inner[3] >> 4
        return inner, None


# ---------------------------------------------------------------- HTTP/2

class Http:
    """Requests and responses of HTTP/2, by connection and stream, rewritten as HTTP/1.1 writes them."""
    def __init__(self): self.streams, self.left, self.done = {}, collections.Counter(), []
    def frame(self, src, dst, ends, f):
        """`ends`: the two (address, port) of the TCP connection, the sender first."""
        p = {c.get("name"): c for c in f if c.tag == "field"}
        kind = int(p["http2.type"].get("show")) if "http2.type" in p else -1
        if kind not in (0, 1): self.left[f"HTTP/2 {re.sub(r'^Type: ', '', p['http2.type'].get('showname', '?')) if 'http2.type' in p else 'connection preface'}"] += 1; return None
        sid = int(p["http2.streamid"].get("show")); conn = tuple(sorted(ends))
        s = self.streams.setdefault((conn, sid), {"client": ends[0], "parts": {}})
        side = "request" if ends[0] == s["client"] else "response"
        m = s["parts"].setdefault(side, {"headers": [], "body": b""})
        if kind == 1:
            m["headers"] += [(bytes.fromhex(h.find("field[@name='http2.header.name']").get("value", "")), bytes.fromhex(h.find("field[@name='http2.header.value']").get("value", "")))
                             for h in f.iter("field") if h.get("name") == "http2.header"]
        else:
            d = p.get("http2.data.data")
            if d is not None: m["body"] += bytes.fromhex(d.get("value", ""))
        flags = next((c for c in f.iter("field") if c.get("name") == "http2.flags.end_stream"), None)
        status = dict(m["headers"]).get(b":status", b"")
        if (flags is not None and flags.get("show") in ("True", "1")) or (side == "response" and kind == 1 and status.startswith(b"1")):
            del s["parts"][side]
            if not (side == "response" and status.startswith(b"1")): self.done.append((side, src, dst, (conn, sid)))
            return side, src, dst, self.text(side, m)
        return None

    def misread(self):
        """How many final responses the reading of `FiveG/Http.lean`, which answers the oldest open request between the same two
        nodes, would pair with another request than the one of their stream."""
        open_, bad = collections.defaultdict(list), 0
        for side, src, dst, stream in self.done:
            if side == "request": open_[(src, dst)].append(stream)
            elif open_[(dst, src)]: bad += open_[(dst, src)].pop(0) != stream
        return bad

    @staticmethod
    def text(side, m):
        h = dict(m["headers"]); rest = [(k, v) for k, v in m["headers"] if not k.startswith(b":")]
        first = h.get(b":method", b"") + b" " + h.get(b":path", b"") + b" HTTP/1.1" if side == "request" else b"HTTP/1.1 " + h.get(b":status", b"")
        head = [first] + ([b"host: " + h[b":authority"]] if side == "request" and b":authority" in h else []) + [k.lower() + b": " + v for k, v in rest]
        return b"\r\n".join(head) + b"\r\n\r\n" + m["body"]


# ---------------------------------------------------------------- the whole recording

def pdml(pcap, tshark):
    """The packets of tshark's PDML that hold NGAP or HTTP/2, by frame number."""
    args = [tshark, "-r", str(pcap), "-d", f"tcp.port=={SBI_PORT},http2", "-Y", "ngap or http2", "-T", "pdml"]
    proc = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    for _, el in ET.iterparse(proc.stdout, events=("end",)):
        if el.tag == "packet":
            num = next(int(f.get("show")) for f in el.iter("field") if f.get("name") == "num")
            yield num, el
    proc.wait()


def cut(out, after):
    """The first time from `after` (microseconds) at which no exchange straddles: no HTTP stream and no PFCP sequence number
    between the same two nodes has a message before it and one after it. None if there is none."""
    def key(o):
        if o[2] == "http": return ("http", o[7])
        if o[2] == "pfcp" and len(o[5]) >= 8:
            seq = o[5][12:15] if o[5][0] & 1 else o[5][4:7]                     # S flag: a SEID comes before the sequence number
            kind = o[5][1]; request = kind % 2 == 1 if kind < 12 else kind % 2 == 0   # 29.244 7.3: the types of requests
            return ("pfcp", (o[3], o[4]) if request else (o[4], o[3]), bytes(seq))
        return None
    span = {}
    for o in out:
        k = key(o)
        if k: span[k] = (span.get(k, (o[1], o[1]))[0], o[1])
    for t in sorted({o[1] for o in out if o[1] >= after}):
        if not any(a < t <= b for a, b in span.values()): return t
    return None


def convert(pcap, tshark=TSHARK, lab=LAB, root=ROOT, packets=None, after=None):
    """The lines of the capture, and what was left out and not converted, as two Counters. With `after` (microseconds), the
    lines before the first time from `after` at which no exchange straddles are left out, and counted."""
    names = {k: v[0] for k, v in lab["nodes"].items()}; roles = {v[0]: v[1] for v in lab["nodes"].values()}
    if lab["phones"] != 1: raise SystemExit("this lab has more than one phone: their NGAP connections cannot be told apart")
    left, failed = collections.Counter(), collections.Counter()
    out = []                                      # (number, time, protocol, source, destination, payload, plain)
    active = collections.defaultdict(dict)        # protocol -> node -> last time it sent or received something
    seen = collections.defaultdict(set)           # protocol -> nodes
    ngap_ues = collections.defaultdict(set)       # NGAP node -> numbers
    interfaces = {}
    ngap, nas, http = Ngap(root), Nas(), Http()
    xml = dict(packets) if packets is not None else dict(pdml(pcap, tshark))
    first = last = None

    def emit(n, t, proto, src, dst, data, plain=None, stream=None):
        out.append((n, t, proto, src, dst, data, plain, stream))

    for num, us, fr in frames(pcap):
        first = us if first is None else first; t = us - first; last = t; part = 0
        ip = ip_of(fr)
        if ip is None: left["not IPv4 (ARP...)"] += 1; continue
        if ip["fragment"]: left["IP fragment"] += 1; continue
        src, dst = names.get(dotted(ip["src"])), names.get(dotted(ip["dst"]))
        if ip["proto"] == 17:
            sp, dp, _, ck = struct.unpack(">HHHH", ip["payload"][:8]); udp = {"sport": sp, "dport": dp, "checksum": ck, "payload": ip["payload"][8:]}
            if 8805 in (sp, dp): emit(num * 100, t, "pfcp", src, dst, udp["payload"])
            elif 2152 in (sp, dp): emit(num * 100, t, "gtpu", src, dst, datagram(ip, udp))
            else: left[f"UDP port {min(sp, dp)}"] += 1
            if None in (src, dst) and (8805 in (sp, dp) or 2152 in (sp, dp)): raise SystemExit(f"frame {num}: an address that is not of the lab")
            continue
        el = xml.get(num)
        if ip["proto"] == 132:
            protos = [] if el is None else [p for p in el.iter("proto") if p.get("name") == "ngap"]
            if not protos: left["SCTP without NGAP (INIT, SACK, HEARTBEAT...)"] += 1; continue
            for p in protos:
                try: title, ies, crit = ngap.message(p)
                except Unknown as e: failed[f"NGAP message left out, {e}"] += 1; continue
                ue_ies = [i for i in ies if i.name in ("AMF UE NGAP ID", "RAN UE NGAP ID", "UE NGAP ID pair")]
                ue = 1 if ue_ies else interfaces.setdefault(tuple(sorted([src, dst])), lab["phones"] + 1 + len(interfaces))
                emit(num * 100 + part, t, "ngap-ies", src, dst, put_nat(ue) + ngap_message(title, ies, crit)); part += 1
                up = roles.get(src) == "gNB"
                for i in ies:
                    for x in i.walk():
                        if x.name in ("NAS-PDU", "PDU Session NAS-PDU") and isinstance(x.value, bytes):
                            plain, why = nas.plain(x.value)
                            if why: failed[why] += 1; continue
                            emit(num * 100 + part, t, "nas-5gs", "UE1" if up else "NW1", "NW1" if up else "UE1", x.value, plain); part += 1
            continue
        if ip["proto"] == 6:
            frames2 = [] if el is None else [s for p in el.iter("proto") if p.get("name") == "http2" for s in p if s.tag == "field" and s.get("name") == "http2.stream"]
            if not frames2: left["TCP without HTTP/2 frame (handshake, ACK)"] += 1; continue
            sp, dp = struct.unpack(">HH", ip["payload"][:4]); ends = ((ip["src"], sp), (ip["dst"], dp))
            for s in frames2:
                got = http.frame(src, dst, ends, s)
                if got: emit(num * 100 + part, t, "http", got[1], got[2], got[3], stream=http.done[-1][3] if http.done else None); part += 1
            continue
        left[f"IP protocol {ip['proto']}"] += 1
    left.update(http.left)
    open_ = sum(len(s["parts"]) for s in http.streams.values())
    if open_: failed["HTTP message not complete at the end"] += open_
    if http.misread(): failed["HTTP response that the reading by the oldest open request pairs with another request"] += http.misread()
    failed.update({f"NGAP stand-in, {k}": v for k, v in ngap.stand_ins.items()})

    if after is not None:
        start = cut(out, after)
        if start is None: raise SystemExit("no time from --after at which no exchange straddles")
        left["message before the cut"] += sum(o[1] < start for o in out); out = [o for o in out if o[1] >= start]
    for o in out:
        seen[o[2]] |= {o[3], o[4]}; active[o[2]][o[3]] = active[o[2]][o[4]] = o[1]
        if o[2] == "ngap-ies": ngap_ues[o[3]].add(ue_of(o[5])); ngap_ues[o[4]].add(ue_of(o[5]))
    head, tail = [], []
    def inside(lst, node, what, data): lst.append((node, what, data))
    for node in sorted(seen["nas-5gs"]): inside(head, node, "is", nas_act("fact", "a UE" if node.startswith("UE") else "the network"))
    for node in sorted(seen["ngap-ies"]): inside(head, node, "is", ngap_act(0, "NG-RAN node" if roles.get(node) == "gNB" else roles.get(node, "")))
    addr = {v[0]: bytes(int(x) for x in k.split(".")) for k, v in lab["nodes"].items()}
    for node in sorted(seen["gtpu"]): inside(head, node, "GTP-U is configured", gtp_configured("gnb" if roles.get(node) == "gNB" else "upf", addr[node]))
    for node in sorted(seen["http"]): inside(head, node, "SBI is configured", sbi_configured(roles[node]))
    for node in sorted(seen["nas-5gs"]):
        if node.startswith("UE"): inside(head, node, "is", nas_act("fact", "one whose own check of the challenge the course does not tell"))      # nobody saw what it computed
    quiet = lambda proto, node: last - active[proto][node] >= QUIET
    for node in sorted(seen["nas-5gs"]):
        if quiet("nas-5gs", node): inside(tail, node, "settles", nas_act("settled"))
    for node in sorted(seen["ngap-ies"]):
        if quiet("ngap-ies", node):
            for ue in sorted(ngap_ues[node]): inside(tail, node, "settled", ngap_act(ue))
    for proto, words in (("gtpu", "GTP-U settled"), ("pfcp", "PFCP has had its time"), ("http", "SBI settled")):
        for node in sorted(seen[proto]):
            if quiet(proto, node): inside(tail, node, words, b"")
    end = (max((o[0] for o in out), default=0) // 100 + 1) * 100
    lines = [(i + 1, 0, "inside", n, w, d, None) for i, (n, w, d) in enumerate(head)] + [o[:7] for o in out] + [(end + i, last, "inside", n, w, d, None) for i, (n, w, d) in enumerate(tail)]
    return lines, left, failed


def tsv(lines):
    return "".join(f"{n}\t{t}\t{p}\t{s}\t{d}\t{bytes(data).hex()}\t{'-' if plain is None else bytes(plain).hex()}\n" for n, t, p, s, d, data, plain in lines)


def main():
    a = argparse.ArgumentParser(description=__doc__.split("\n")[0]); a.add_argument("recording"); a.add_argument("out"); a.add_argument("--tshark", default=TSHARK)
    a.add_argument("--after", type=float, help="seconds: leave out what comes before the first moment from then at which no exchange straddles")
    o = a.parse_args()
    lines, left, failed = convert(o.recording, o.tshark, after=None if o.after is None else round(o.after * 1_000_000))
    text = tsv(lines)
    if o.out == "-": sys.stdout.write(text)
    else: Path(o.out).write_text(text, encoding="utf-8", newline="\n")
    count = collections.Counter(l[2] for l in lines)
    print(f"{len(lines)} lines: " + ", ".join(f"{v} {k}" for k, v in sorted(count.items())), file=sys.stderr)
    for k, v in sorted(left.items()): print(f"left out: {v} {k}", file=sys.stderr)
    for k, v in sorted(failed.items()): print(f"NOT CONVERTED: {v} {k}", file=sys.stderr)


if __name__ == "__main__":
    main()
