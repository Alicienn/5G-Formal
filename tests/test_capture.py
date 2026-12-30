"""python tests/test_capture.py"""
import struct, sys, tempfile, unittest, xml.etree.ElementTree as ET
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))
import capture

LAB = capture.LAB
SMF, UPF, GNB = bytes([172, 31, 0, 21]), bytes([172, 31, 0, 22]), bytes([172, 31, 0, 30])


def frame(src, dst, proto, payload, flags=0):
    ip = struct.pack(">BBHHHBBH4s4s", 0x45, 0, 20 + len(payload), 0, flags, 64, proto, 0, src, dst) + payload
    return b"\x02" * 6 + b"\x04" * 6 + b"\x08\x00" + ip

def udp(sport, dport, payload, checksum=1): return struct.pack(">HHHH", sport, dport, 8 + len(payload), checksum) + payload

def pcap(path, frames):
    """frames: (seconds, bytes)."""
    out = struct.pack("<IHHiIII", 0xa1b2c3d4, 2, 4, 0, 0, 65535, 1)
    for t, f in frames: out += struct.pack("<IIII", int(t), round((t % 1) * 1e6), len(f), len(f)) + f
    Path(path).write_bytes(out)

def heartbeat(kind, seq): return bytes([0x20, kind]) + struct.pack(">H", 12) + seq.to_bytes(3, "big") + b"\x00" + b"\x00\x60\x00\x04\xee\xdc\xf9\x35"
def gpdu(teid): return bytes([0x30, 0xff, 0, 4]) + teid.to_bytes(4, "big") + b"\x45\x00\x00\x00"


class Recording(unittest.TestCase):
    def setUp(self): self.tmp = tempfile.TemporaryDirectory(); self.path = Path(self.tmp.name) / "r.pcap"
    def tearDown(self): self.tmp.cleanup()
    def convert(self, frames, **k):
        pcap(self.path, frames); return capture.convert(self.path, packets=[], **k)

    def test_frames_and_ip(self):
        pcap(self.path, [(1.5, frame(SMF, UPF, 17, udp(8805, 8805, heartbeat(1, 7))))])
        (n, us, f), = capture.frames(self.path)
        ip = capture.ip_of(f)
        self.assertEqual((n, us, ip["src"], ip["dst"], ip["proto"], ip["fragment"]), (1, 1_500_000, SMF, UPF, 17, False))

    def test_pfcp_and_gtpu_lines(self):
        lines, left, failed = self.convert([(0, frame(SMF, UPF, 17, udp(8805, 8805, heartbeat(1, 7)))), (0.5, frame(UPF, SMF, 17, udp(8805, 8805, heartbeat(2, 7)))),
                                            (1, frame(GNB, UPF, 17, udp(2152, 2152, gpdu(5), checksum=0))), (2, b"\x00" * 12 + b"\x08\x06" + b"\x00" * 28)])
        packets = [l for l in lines if l[2] != "inside"]
        self.assertEqual([(l[0], l[1], l[2], l[3], l[4]) for l in packets], [(100, 0, "pfcp", "smf", "upf"), (200, 500_000, "pfcp", "upf", "smf"), (300, 1_000_000, "gtpu", "gnb", "upf")])
        self.assertEqual(packets[0][5], heartbeat(1, 7))
        d = packets[2][5]
        self.assertEqual(d[:16], b"\x00\x00\x00\x04" + GNB + b"\x00\x00\x00\x04" + UPF)
        self.assertEqual(d[-9:], b"\x00\x00\x00\x01\x01" + b"\x00\x00\x00\x00")       # zero checksum true, then an empty list
        self.assertEqual((dict(left), dict(failed)), ({"not IPv4 (ARP...)": 1}, {}))

    def test_what_each_node_is(self):
        lines, _, _ = self.convert([(0, frame(GNB, UPF, 17, udp(2152, 2152, gpdu(5))))])
        acts = [(l[3], l[4]) for l in lines if l[2] == "inside"]
        self.assertEqual(acts, [("gnb", "GTP-U is configured"), ("upf", "GTP-U is configured")])
        gnb = next(l for l in lines if l[3] == "gnb")[5]
        self.assertEqual(gnb[:5], b"\x00\x00\x00\x01" + bytes([capture.GTP_KINDS.index("gnb")]))
        self.assertIn(b"\x00\x00\x00\x04" + GNB, gnb)

    def test_settled_only_after_quiet(self):
        hb = lambda t, k, s: (t, frame(SMF if k == 1 else UPF, UPF if k == 1 else SMF, 17, udp(8805, 8805, heartbeat(k, s))))
        lines, _, _ = self.convert([hb(0, 1, 1), hb(0.1, 2, 1), (25, frame(GNB, UPF, 17, udp(2152, 2152, gpdu(5))))])
        tail = [(l[0], l[1], l[3], l[4]) for l in lines if l[2] == "inside" and l[0] > 100]
        self.assertEqual(tail, [(400, 25_000_000, "smf", "PFCP has had its time"), (401, 25_000_000, "upf", "PFCP has had its time")])
        lines, _, _ = self.convert([hb(0, 1, 1), hb(0.1, 2, 1), hb(6, 1, 2), (25, frame(GNB, UPF, 17, udp(2152, 2152, gpdu(5))))])
        self.assertEqual([w for _, _, _, _, w, _, _ in lines if w.endswith("time")], [])          # both 19 s after the last request
        lines, _, _ = self.convert([(0, frame(GNB, UPF, 17, udp(2152, 2152, gpdu(5))))])
        self.assertEqual([l[4] for l in lines if l[2] == "inside"], ["GTP-U is configured"] * 2)  # a short recording settles nobody

    def test_cut_keeps_exchanges_whole(self):
        hb = lambda t, k, s: (t, frame(SMF if k == 1 else UPF, UPF if k == 1 else SMF, 17, udp(8805, 8805, heartbeat(k, s))))
        lines, left, _ = self.convert([hb(0, 1, 1), hb(9, 2, 1), hb(10, 1, 2), hb(10.1, 2, 2), hb(11, 1, 3)], after=8_000_000)
        self.assertEqual([l[1] for l in lines if l[2] == "pfcp"], [10_000_000, 10_100_000, 11_000_000])
        self.assertEqual(left["message before the cut"], 2)
        with self.assertRaises(SystemExit): self.convert([hb(0, 1, 1), hb(9, 2, 1)], after=1_000_000)

    def test_address_outside_the_lab(self):
        with self.assertRaises(SystemExit): self.convert([(0, frame(bytes([10, 0, 0, 1]), UPF, 17, udp(8805, 8805, heartbeat(1, 1))))])

    def test_fragment_left_out(self):
        _, left, _ = self.convert([(0, frame(SMF, UPF, 17, udp(8805, 8805, heartbeat(1, 1)), flags=0x2000))])
        self.assertEqual(left["IP fragment"], 1)


class Nas(unittest.TestCase):
    SMC = bytes([0x7e, 0x03, 1, 2, 3, 4, 0, 0x7e, 0x00, 0x5d, 0x00, 0x00])        # integrity protected, new context; NEA0, NIA0
    def test_plain_after_nea0(self):
        n = capture.Nas()
        self.assertEqual(n.plain(bytes([0x7e, 0x00, 0x41])), (None, None))
        self.assertEqual(n.plain(self.SMC), (self.SMC[7:], None))
        self.assertEqual(n.plain(bytes([0x7e, 0x02, 9, 9, 9, 9, 1, 0x7e, 0x00, 0x43])), (bytes([0x7e, 0x00, 0x43]), None))
    def test_ciphered_is_not_guessed(self):
        n = capture.Nas()
        self.assertEqual(n.plain(bytes([0x7e, 0x02, 9, 9, 9, 9, 1, 0x7e]))[1], "NAS ciphered before any SECURITY MODE COMMAND")
        n.plain(self.SMC[:10] + bytes([0x10, 0x00]))
        self.assertEqual(n.plain(bytes([0x7e, 0x02, 9, 9, 9, 9, 1, 0x7e]))[0], None)


def field(name, show="", value="", showname="", kids=()):
    f = ET.Element("field", {"name": name, "show": show, "value": value, "showname": showname})
    f.extend(kids); return f


class Ngap(unittest.TestCase):
    @classmethod
    def setUpClass(cls): cls.n = capture.Ngap()
    def test_numbers_and_identities(self):
        self.assertEqual(self.n.leaf("PLMN Identity", field("ngap.pLMNIdentity", value="99f907"), "pLMNIdentity").value, 99970)
        self.assertEqual(self.n.leaf("TAC", field("ngap.tAC", value="000001"), "tAC").value, 1)
        cell = field("ngap.nRCellIdentity", value="0000000100", showname="nRCellIdentity: 0000000010 [bit length 36]")
        self.assertEqual(self.n.leaf("NR Cell Identity", cell, "nRCellIdentity").value, "0" * 31 + "1" + "0000")
    def test_words_from_the_library(self):
        for value, word in (("0", "Normal release"), ("2", "Deregister")):
            cause = field("ngap.Cause", kids=[field("ngap.nas", show=value)])
            self.assertEqual([(i.name, i.value) for i in self.n.value("Cause", cause)], [("Cause", word)])
    def test_unknown_is_not_guessed(self):
        with self.assertRaises(capture.Unknown): self.n.leaf("X", field("ngap.zzz", show="1"), "zzz")
        f = field("ngap.ProtocolIE_Field_element", kids=[field("ngap.id", showname="id: id-SomethingNew (999)"), field("ngap.criticality", show="0")])
        with self.assertRaises(capture.Unknown): self.n.field(f)
        with self.assertRaises(capture.Unknown): self.n.enum("NAS Cause", 99)
    def test_packing(self):
        for u in (0, 1, 2, 300): self.assertEqual(capture.ue_of(capture.put_nat(u) + b"rest"), u)
        m = capture.ngap_message("NG SETUP REQUEST", [capture.Ie("TAC", 1)], [("Message Type", 0)])
        self.assertTrue(m.startswith(capture.put_text("NG SETUP REQUEST")))


def h2(kind, sid, headers=(), data=None, end=False):
    k = [field("http2.type", show=str(kind), showname=f"Type: {'HEADERS' if kind == 1 else 'DATA'} ({kind})"), field("http2.streamid", show=str(sid)),
         field("http2.flags", kids=[field("http2.flags.end_stream", show="True" if end else "False")])]
    k += [field("http2.header", kids=[field("http2.header.name", value=n.encode().hex()), field("http2.header.value", value=v.encode().hex())]) for n, v in headers]
    if data is not None: k.append(field("http2.data.data", value=data.hex()))
    return field("http2.stream", kids=k)


class Http(unittest.TestCase):
    A, B = ((b"a", 1000), (b"b", 7777)), ((b"b", 7777), (b"a", 1000))
    def test_request_and_response(self):
        h = capture.Http()
        self.assertIsNone(h.frame("amf", "nrf", self.A, h2(1, 1, [(":method", "GET"), (":path", "/x"), (":authority", "b:7777"), ("accept", "*/*")])))
        side, _, _, text = h.frame("amf", "nrf", self.A, h2(0, 1, data=b"{}", end=True))
        self.assertEqual((side, text), ("request", b"GET /x HTTP/1.1\r\nhost: b:7777\r\naccept: */*\r\n\r\n{}"))
        side, _, _, text = h.frame("nrf", "amf", self.B, h2(1, 1, [(":status", "200")], end=True))
        self.assertEqual((side, text, h.misread()), ("response", b"HTTP/1.1 200\r\n\r\n", 0))
    def test_frames_without_message_are_counted(self):
        h = capture.Http()
        h.frame("amf", "nrf", self.A, field("http2.stream", kids=[field("http2.type", show="4", showname="Type: SETTINGS (4)")]))
        self.assertEqual(dict(h.left), {"HTTP/2 SETTINGS (4)": 1})
    def test_pairing_that_the_reading_gets_wrong(self):
        h = capture.Http()
        for sid in (1, 3): h.frame("amf", "nrf", self.A, h2(1, sid, [(":method", "GET"), (":path", "/x")], end=True))
        h.frame("nrf", "amf", self.B, h2(1, 3, [(":status", "200")], end=True))
        self.assertEqual(h.misread(), 1)


if __name__ == "__main__":
    unittest.main()
