import FiveG.Nas.Elements.MmReading

/-! The figures of the elements of 24.501 9.11.2, 9.11.3 and D.6 as data, in groups that follow the order of the clauses, and the length of their value part. The figure of an element is
named by its clause, a figure inside it by its own name; a figure that several elements use, such as a partial tracking area identity list, is written once and read in each of them. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-- The odd numbers on one octet. -/
def oddNumbers : List Nat := (List.range 128).map (2 * · + 1)
/-- The octets of the pairs of MCCs among so many MCCs: three for each pair. -/
def mccPairSizes : List (Nat × Nat) := (List.range 256).map fun n => (n, n / 2 * 3)

def mmPartialTAIListFigure : SmFigure := ⟨"9.11.3.9", "partial TAI list", [
      flagsOf [spareOf 1, ("Type of list", 2), ("Number of elements", 5)], flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)] (.atMost "Type of list" 2),
      flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)] (.atMost "Type of list" 2), flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)] (.atMost "Type of list" 2),
      sf "TAC" (.octets 3) (.atMost "Type of list" 2),
      sf "TAC" (.repeated "Number of elements" 3) (.all [(.is "Type of list" 0), (.atMost "Number of elements" 15)]),
      sf "Other TACs" (.sizedBy "Number of elements" [(16, 45), (17, 45), (18, 45), (19, 45), (20, 45), (21, 45), (22, 45), (23, 45), (24, 45), (25, 45), (26, 45), (27, 45), (28, 45), (29, 45), (30, 45), (31, 45)]) (.all [(.is "Type of list" 0), (.atLeast "Number of elements" 16)]),
      sf "Other TAIs" (.group (some "Number of elements") "TAI") (.all [(.is "Type of list" 2), (.atMost "Number of elements" 15)]),
      sf "Other TAIs" (.sizedBy "Number of elements" [(16, 90), (17, 90), (18, 90), (19, 90), (20, 90), (21, 90), (22, 90), (23, 90), (24, 90), (25, 90), (26, 90), (27, 90), (28, 90), (29, 90), (30, 90), (31, 90)]) (.all [(.is "Type of list" 2), (.atLeast "Number of elements" 16)]),
      sf "List of reserved type" .rest (.is "Type of list" 3)]⟩
def mmTAIFigure : SmFigure := ⟨"9.11.3.9", "TAI", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      sf "TAC" (.octets 3)]⟩
def mmDNNWithItsLengthFigure : SmFigure := ⟨"9.11.3.29", "DNN with its length", [
      sf "Length of the DNN" (.octets 1), sf "DNN value" .rest]⟩
def mmSNSSAIValueFigure : SmFigure := ⟨"9.11.3.37", "S-NSSAI value", [
      sf "Length of S-NSSAI contents" (.octets 1), sf "SST" (.octets 1), sf "SD" (.octets 3) (.among "Length of S-NSSAI contents" [4, 5, 8]),
      sf "Mapped HPLMN SST" (.octets 1) (.among "Length of S-NSSAI contents" [2, 5, 8]), sf "Mapped HPLMN SD" (.octets 3) (.is "Length of S-NSSAI contents" 8)]⟩
def mmCAGIDFigure : SmFigure := ⟨"9.11.3.18A", "CAG-ID", [
      sf "CAG-ID" (.octets 4)]⟩

/-- The elements common to mobility and session management (24.501 9.11.2). -/
def mmCommonTable : MmTable where
  figures := [
    ⟨"9.11.2.1", "9.11.2.1", [
      sf "Additional information value" .rest]⟩,
    ⟨"9.11.2.1A", "9.11.2.1A", [
      flagsOf [ieiHalf, spareOf 2, ("Access type", 2)]]⟩,
    ⟨"9.11.2.1B", "9.11.2.1B", [
      sf "DNN value" .rest]⟩,
    ⟨"9.11.2.2", "9.11.2.2", [
      sf "EAP message" .rest]⟩,
    ⟨"9.11.2.3", "9.11.2.3", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.2.4", "9.11.2.4", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.2.5", "9.11.2.5", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.2.6", "9.11.2.6", [
      sf "Message authentication code" (.octets 4), flagsOf [("Type of ciphering algorithm", 4), ("Type of integrity protection algorithm", 4)],
      flagsOf [spareOf 3, ("KACF", 1), ("TSC", 1), ("Key set identifier in 5G", 3)], sf "Sequence number" (.octets 1)]⟩,
    ⟨"9.11.2.7", "9.11.2.7", [
      sf "Sequence number" (.octets 1)]⟩,
    ⟨"9.11.2.8", "9.11.2.8", [
      sf "SST" (.octets 1), sf "SD" (.octets 3) (.among "length of the value part" [4, 5, 8]),
      sf "Mapped HPLMN SST" (.octets 1) (.among "length of the value part" [2, 5, 8]), sf "Mapped HPLMN SD" (.octets 3) (.is "length of the value part" 8)]⟩,
    ⟨"9.11.2.9", "9.11.2.9", [
      sf "Message authentication code" (.octets 4), flagsOf [("Type of ciphering algorithm", 4), ("Type of integrity protection algorithm", 4)],
      flagsOf [spareOf 1, ("NCC", 3), ("TSC", 1), ("Key set identifier in 5G", 3)], flagsOf [spareOf 8], flagsOf [spareOf 8]]⟩,
    ⟨"9.11.2.10", "9.11.2.10", [
      sf "Service-level-AA parameter" (.group none "service-level-AA parameter")]⟩,
    ⟨"9.11.2.10", "service-level-AA parameter", [
      sf "Type of service-level-AA parameter" (.octets 1), sf "Value of type 4 parameter" (.counted 1) (.atMost "Type of service-level-AA parameter" 111),
      sf "Value of type 6 parameter" (.counted 2) (.all [(.atLeast "Type of service-level-AA parameter" 112), (.atMost "Type of service-level-AA parameter" 127)]),
      sf "Type of what follows the payload type" (.octets 1) (.is "Type of service-level-AA parameter" 64),
      sf "Payload that follows its type" (.counted 2) (.is "Type of service-level-AA parameter" 64)]⟩,
    ⟨"9.11.2.11", "9.11.2.11", [
      sf "Service-level device ID" .rest]⟩,
    ⟨"9.11.2.12", "9.11.2.12", [
      sf "Service-level-AA server address type" (.octets 1), sf "IPv4 address" (.octets 4) (.among "Service-level-AA server address type" [1, 3]),
      sf "IPv6 address" (.octets 16) (.among "Service-level-AA server address type" [2, 3]), sf "FQDN" .rest (.is "Service-level-AA server address type" 4),
      sf "Address of spare type" .rest (.not (.among "Service-level-AA server address type" [1, 2, 3, 4]))]⟩,
    ⟨"9.11.2.13", "9.11.2.13", [
      sf "Service-level-AA payload" .rest]⟩,
    ⟨"9.11.2.14", "9.11.2.14", [
      flagsOf [spareOf 4, ("C2AR", 2), ("SLAR", 2)]]⟩,
    ⟨"9.11.2.15", "9.11.2.15", [
      sf "Service-level-AA payload type" (.octets 1)]⟩,
    ⟨"9.11.2.17", "9.11.2.17", [
      flagsOf [ieiHalf, spareOf 3, ("SLAPI", 1)]]⟩,
    ⟨"9.11.2.18", "9.11.2.18", [
      flagsOf [spareOf 7, ("UAS", 1)]]⟩,
    ⟨"9.11.2.19", "9.11.2.19", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.2.20", "9.11.2.20", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.2.21", "9.11.2.21", [
      sf "Contents coded elsewhere" .rest]⟩]
  lengths := [
    ("9.11.2.1", 1, 255), ("9.11.2.1A", 1, 1), ("9.11.2.1B", 1, 100), ("9.11.2.2", 4, 1500), ("9.11.2.6", 7, 7), ("9.11.2.7", 1, 1), ("9.11.2.8", 1, 8),
    ("9.11.2.9", 8, 8), ("9.11.2.10", 1, 65535), ("9.11.2.11", 1, 255), ("9.11.2.12", 2, 255), ("9.11.2.13", 1, 65535), ("9.11.2.14", 1, 1), ("9.11.2.15", 1, 1),
    ("9.11.2.17", 1, 1), ("9.11.2.18", 1, 1)]

/-- The elements of 24.501 9.11.3.1 to 9.11.3.18. -/
def mmFirstTable : MmTable where
  figures := [
    ⟨"9.11.3.1", "9.11.3.1", [
      flagsOf [("SGC", 1), ("5G-IPHC-CP CIoT", 1), ("N3 data", 1), ("5G-CP CIoT", 1), ("RestrictEC", 1), ("LPP", 1), ("HO attach", 1), ("S1 mode", 1)],
      flagsOf [("RACS", 1), ("NSSAA", 1), ("5G-LCS", 1), ("V2XCNPC5", 1), ("V2XCEPC5", 1), ("V2X-Uu", 1), ("5G-UP CIoT", 1), ("5GSRVCC", 1)] .more,
      flagsOf [("5G ProSe-l2relay", 1), ("5G ProSe-dc", 1), ("5G ProSe-dd", 1), ("ER-NSSAI", 1), ("5G-EHC-CP CIoT", 1), ("multipleUP", 1), ("WUSA", 1), ("CAG", 1)] .more,
      flagsOf [("PR", 1), ("RPR", 1), ("PIV", 1), ("NCR", 1), ("NR-PSSI", 1), ("5G ProSe-l3rmt", 1), ("5G ProSe-l2rmt", 1), ("5G ProSe-l3relay", 1)] .more,
      flagsOf [("MPSIU", 1), ("UAS", 1), ("NSAG", 1), ("Ex-CAG", 1), ("SSNPNSI", 1), ("EventNotification", 1), ("MINT", 1), ("NSSRG", 1)] .more,
      flagsOf [("SBTS", 1), ("NSR", 1), ("LADN-DS", 1), ("RANtiming", 1), ("ECI", 1), ("ESI", 1), ("RCMAN", 1), ("RCMAP", 1)] .more,
      flagsOf [("5G ProSe-l2end", 1), ("5G ProSe-l3U2U relay", 1), ("5G ProSe-l2U2U relay", 1), ("RSLPS", 1), ("SBNS", 1), ("UN-PER", 1), ("A2XNPC5", 1), ("A2XEPC5", 1)] .more,
      flagsOf [("A2X-Uu", 1), ("SLVI", 1), ("TempNS", 1), ("SUPL", 1), ("LCS-UPP", 1), ("PNS", 1), ("RSLP", 1), ("5G ProSe-l3end", 1)] .more,
      flagsOf [("LP-WUSPSAI-SI", 1), ("ATUC", 1), ("RSLPPU", 1), ("RSLPVU", 1), ("NSUC", 1), ("RSLPL", 1), ("NVL-SATNR", 1), ("MCSIU", 1)] .more,
      flagsOf [("LWD", 1), ("EF5L", 1), ("MINT-EPS", 1), ("5G ProSe-L2IMrelay", 1), ("5G ProSe-L3IMrelay", 1), ("MLCSUP", 1), ("5G ProSe-MCI", 1), ("OPHPAE", 1)] .more,
      flagsOf [spareOf 4, ("LCSCDL", 1), spareOf 2, ("NonSATLSP", 1)] .more, sf "spare" .zeros .more]⟩,
    ⟨"9.11.3.2", "9.11.3.2", [
      sf "Cause value" (.octets 1)]⟩,
    ⟨"9.11.3.2A", "9.11.3.2A", [
      flagsOf [spareOf 4, ("DRX value", 4)]]⟩,
    ⟨"9.11.3.3", "9.11.3.3", [
      flagsOf [ieiHalf, spareOf 1, ("Type of identity", 3)]]⟩,
    ⟨"9.11.3.4", "9.11.3.4", [
      flagsOf [("bit 8", 1), ("SUPI format or bits 5 to 7", 3), ("bit 4", 1), ("Type of identity", 3)],
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)] (.any [(.is "Type of identity" 2), (.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))])]),
      flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)] (.any [(.is "Type of identity" 2), (.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))])]),
      flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)] (.any [(.is "Type of identity" 2), (.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))])]),
      sf "AMF Region ID" (.octets 1) (.is "Type of identity" 2), ⟨"octets", .bits 2 [("AMF Set ID", 10), ("AMF Pointer", 6)], (.among "Type of identity" [2, 4])⟩,
      sf "5G-TMSI" (.octets 4) (.among "Type of identity" [2, 4]), sf "Identity digits" (.group none "identity digits") (.among "Type of identity" [3, 5]),
      sf "SUCI NAI" .rest (.all [(.is "Type of identity" 1), (.among "SUPI format or bits 5 to 7" [1, 2, 3])]),
      flagsOf [("Routing indicator digit 2", 4), ("Routing indicator digit 1", 4)] (.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))]),
      flagsOf [("Routing indicator digit 4", 4), ("Routing indicator digit 3", 4)] (.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))]),
      flagsOf [spareOf 4, ("Protection scheme Id", 4)] (.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))]),
      sf "Home network public key identifier" (.octets 1) (.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))]),
      sf "MSIN" (.group none "MSIN digits") (.all [(.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))]), (.is "Protection scheme Id" 0)]),
      sf "Scheme output" .rest (.all [(.all [(.is "Type of identity" 1), (.not (.among "SUPI format or bits 5 to 7" [1, 2, 3]))]), (.not (.is "Protection scheme Id" 0))]),
      sf "MAC address" (.octets 6) (.is "Type of identity" 6), sf "EUI-64" (.octets 8) (.is "Type of identity" 7)]⟩,
    ⟨"9.11.3.4", "identity digits", [
      flagsOf [("Identity digit p+1", 4), ("Identity digit p", 4)]]⟩,
    ⟨"9.11.3.4", "MSIN digits", [
      flagsOf [("MSIN digit n+1", 4), ("MSIN digit n", 4)]]⟩,
    ⟨"9.11.3.5", "9.11.3.5", [
      flagsOf [("MPSI", 1), ("IWK N26", 1), ("EMF", 2), ("EMC", 2), ("IMS-VoPS-N3GPP", 1), ("IMS-VoPS-3GPP", 1)],
      flagsOf [("5G-UP CIoT", 1), ("5G-IPHC-CP CIoT", 1), ("N3 data", 1), ("5G-CP CIoT", 1), ("RestrictEC", 2), ("MCSI", 1), ("EMCN3", 1)] .more,
      flagsOf [("UN-PER", 1), ("PR", 1), ("RPR", 1), ("PIV", 1), ("NCR", 1), ("5G-EHC-CP CIoT", 1), ("ATS-IND", 1), ("5G-LCS", 1)] .more,
      flagsOf [spareOf 2, ("EF5L", 1), ("MLCSUP", 1), ("RSLP", 1), ("SUPL", 1), ("LCS-UPP", 1), ("NAPS", 1)] .more]⟩,
    ⟨"9.11.3.6", "9.11.3.6", [
      flagsOf [spareOf 1, ("Disaster roaming registration result value", 1), ("Emergency registered", 1), ("NSSAA Performed", 1), ("SMS allowed", 1), ("5GS registration result value", 3)]]⟩,
    ⟨"9.11.3.7", "9.11.3.7", [
      flagsOf [ieiHalf, ("FOR", 1), ("5GS registration type value", 3)]]⟩,
    ⟨"9.11.3.8", "9.11.3.8", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      sf "TAC" (.octets 3)]⟩,
    ⟨"9.11.3.9", "9.11.3.9", [
      sf "Partial tracking area identity list" (.group none "partial TAI list")]⟩,
    mmPartialTAIListFigure,
    mmTAIFigure,
    ⟨"9.11.3.9A", "9.11.3.9A", [
      flagsOf [spareOf 2, ("EPS-PNB-CIoT", 2), ("5GS-PNB-CIoT", 2), ("NG-RAN-RCU", 1), ("SMS requested", 1)]]⟩,
    ⟨"9.11.3.10", "9.11.3.10", [
      sf "ABBA contents" .rest]⟩,
    ⟨"9.11.3.12", "9.11.3.12", [
      flagsOf [spareOf 6, ("RINMR", 1), ("HDP", 1)]]⟩,
    ⟨"9.11.3.12A", "9.11.3.12A", [
      flagsOf [spareOf 7, ("CipherKey", 1)]]⟩,
    ⟨"9.11.3.13", "9.11.3.13", [
      flagsOf [("PSI(7)", 1), ("PSI(6)", 1), ("PSI(5)", 1), ("PSI(4)", 1), ("PSI(3)", 1), ("PSI(2)", 1), ("PSI(1)", 1), spareOf 1],
      flagsOf [("PSI(15)", 1), ("PSI(14)", 1), ("PSI(13)", 1), ("PSI(12)", 1), ("PSI(11)", 1), ("PSI(10)", 1), ("PSI(9)", 1), ("PSI(8)", 1)],
      sf "spare" .zeros .more]⟩,
    ⟨"9.11.3.14", "9.11.3.14", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.15", "9.11.3.15", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.16", "9.11.3.16", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.17", "9.11.3.17", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.18", "9.11.3.18", [
      flagsOf [ieiHalf, spareOf 2, ("RED", 1), ("ACK", 1)]]⟩]
  lengths := [
    ("9.11.3.1", 1, 13), ("9.11.3.2", 1, 1), ("9.11.3.2A", 1, 1), ("9.11.3.3", 1, 1), ("9.11.3.4", 1, 65535), ("9.11.3.5", 1, 4), ("9.11.3.6", 1, 1),
    ("9.11.3.7", 1, 1), ("9.11.3.8", 6, 6), ("9.11.3.9", 7, 112), ("9.11.3.9A", 1, 1), ("9.11.3.10", 2, 255), ("9.11.3.12", 1, 1), ("9.11.3.12A", 1, 1),
    ("9.11.3.13", 2, 32), ("9.11.3.18", 1, 1)]

/-- The elements of 24.501 9.11.3.18A to 9.11.3.37A. -/
def mmSecondTable : MmTable where
  figures := [
    ⟨"9.11.3.18A", "9.11.3.18A", [
      sf "CAG entry" (.entries none 0 1 "CAG entry")]⟩,
    ⟨"9.11.3.18A", "CAG entry", [
      sf "Length of entry contents" (.octets 1), flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)],
      flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)], flagsOf [spareOf 7, ("CAGonly", 1)], sf "CAG-ID" (.group none "CAG-ID")]⟩,
    mmCAGIDFigure,
    ⟨"9.11.3.18B", "9.11.3.18B", [
      flagsOf [("Data type", 3), ("DDX", 2), ("PDU session identity or bits 1 to 3", 3)], sf "Additional information" (.counted 1) (.is "Data type" 2),
      sf "Data contents" .rest]⟩,
    ⟨"9.11.3.18C", "9.11.3.18C", [
      sf "Ciphering data set" (.group none "ciphering data set")]⟩,
    ⟨"9.11.3.18C", "ciphering data set", [
      sf "Ciphering set ID" (.octets 2), sf "Ciphering key" (.octets 16), flagsOf [spareOf 3, ("c0 length", 5)], sf "c0" (.takes "c0 length"),
      flagsOf [spareOf 4, ("E-UTRA posSIB length", 4)],
      flagsOf [("E-UTRA 1-1", 1), ("E-UTRA 1-2", 1), ("E-UTRA 1-3", 1), ("E-UTRA 1-4", 1), ("E-UTRA 1-5", 1), ("E-UTRA 1-6", 1), ("E-UTRA 1-7", 1), ("E-UTRA 1-8", 1)] (.atLeast "E-UTRA posSIB length" 1),
      flagsOf [("E-UTRA 2-1", 1), ("E-UTRA 2-2", 1), ("E-UTRA 2-3", 1), ("E-UTRA 2-4", 1), ("E-UTRA 2-5", 1), ("E-UTRA 2-6", 1), ("E-UTRA 2-7", 1), ("E-UTRA 2-8", 1)] (.atLeast "E-UTRA posSIB length" 2),
      flagsOf [("E-UTRA 2-9", 1), ("E-UTRA 2-10", 1), ("E-UTRA 2-11", 1), ("E-UTRA 2-12", 1), ("E-UTRA 2-13", 1), ("E-UTRA 2-14", 1), ("E-UTRA 2-15", 1), ("E-UTRA 2-16", 1)] (.atLeast "E-UTRA posSIB length" 3),
      flagsOf [("E-UTRA 2-17", 1), ("E-UTRA 2-18", 1), ("E-UTRA 2-19", 1), ("E-UTRA 2-20", 1), ("E-UTRA 2-21", 1), ("E-UTRA 2-22", 1), ("E-UTRA 2-23", 1), ("E-UTRA 2-24", 1)] (.atLeast "E-UTRA posSIB length" 4),
      flagsOf [("E-UTRA 2-25", 1), ("E-UTRA 3-1", 1), ("E-UTRA 4-1", 1), ("E-UTRA 5-1", 1), ("E-UTRA 1-9", 1), ("E-UTRA 1-10", 1), ("E-UTRA 2-17a", 1), ("E-UTRA 2-18a", 1)] (.atLeast "E-UTRA posSIB length" 5),
      flagsOf [("E-UTRA 2-20a", 1), ("E-UTRA 2-26", 1), ("E-UTRA 2-27", 1), ("E-UTRA 1-11", 1), ("E-UTRA 1-12", 1), spareOf 3] (.atLeast "E-UTRA posSIB length" 6),
      sf "spare" (.sizedBy "E-UTRA posSIB length" [(7, 1), (8, 2), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8), (15, 9)]) (.atLeast "E-UTRA posSIB length" 7),
      flagsOf [spareOf 4, ("NR posSIB length", 4)],
      flagsOf [("NR 1-1", 1), ("NR 1-2", 1), ("NR 1-3", 1), ("NR 1-4", 1), ("NR 1-5", 1), ("NR 1-6", 1), ("NR 1-7", 1), ("NR 1-8", 1)] (.atLeast "NR posSIB length" 1),
      flagsOf [("NR 2-1", 1), ("NR 2-2", 1), ("NR 2-3", 1), ("NR 2-4", 1), ("NR 2-5", 1), ("NR 2-6", 1), ("NR 2-7", 1), ("NR 2-8", 1)] (.atLeast "NR posSIB length" 2),
      flagsOf [("NR 2-9", 1), ("NR 2-10", 1), ("NR 2-11", 1), ("NR 2-12", 1), ("NR 2-13", 1), ("NR 2-14", 1), ("NR 2-15", 1), ("NR 2-16", 1)] (.atLeast "NR posSIB length" 3),
      flagsOf [("NR 2-17", 1), ("NR 2-18", 1), ("NR 2-19", 1), ("NR 2-20", 1), ("NR 2-21", 1), ("NR 2-22", 1), ("NR 2-23", 1), ("NR 3-1", 1)] (.atLeast "NR posSIB length" 4),
      flagsOf [("NR 4-1", 1), ("NR 5-1", 1), ("NR 6-1", 1), ("NR 6-2", 1), ("NR 6-3", 1), ("NR 6-4", 1), ("NR 6-5", 1), ("NR 6-6", 1)] (.atLeast "NR posSIB length" 5),
      flagsOf [("NR 1-9", 1), ("NR 1-10", 1), ("NR 2-24", 1), ("NR 2-25", 1), ("NR 2-17a", 1), ("NR 2-18a", 1), ("NR 2-20a", 1), ("NR 2-26", 1)] (.atLeast "NR posSIB length" 6),
      flagsOf [("NR 2-27", 1), ("NR 1-11", 1), ("NR 1-12", 1), ("NR 6-7", 1), ("NR 7-1", 1), ("NR 7-2", 1), ("NR 7-3", 1), ("NR 7-4", 1)] (.atLeast "NR posSIB length" 7),
      sf "spare" (.sizedBy "NR posSIB length" [(8, 1), (9, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8)]) (.atLeast "NR posSIB length" 8),
      sf "Validity start time" (.octets 5), sf "Validity duration" (.octets 2), sf "TAIs list" (.within 1 "partial TAI list")]⟩,
    ⟨"9.11.3.18D", "9.11.3.18D", [
      flagsOf [ieiHalf, spareOf 1, ("Control plane service type value", 3)]]⟩,
    ⟨"9.11.3.19", "9.11.3.19", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.20", "9.11.3.20", [
      flagsOf [ieiHalf, ("Switch off", 1), ("Re-registration required", 1), ("Access type", 2)]]⟩,
    ⟨"9.11.3.23", "9.11.3.23", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.23A", "9.11.3.23A", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.24", "9.11.3.24", [
      sf "EPS NAS message container" .rest]⟩,
    ⟨"9.11.3.25", "9.11.3.25", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.26", "9.11.3.26", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.26A", "9.11.3.26A", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.28", "9.11.3.28", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.29", "9.11.3.29", [
      sf "LADN DNN value" (.entries none 0 1 "DNN with its length")]⟩,
    mmDNNWithItsLengthFigure,
    ⟨"9.11.3.30", "9.11.3.30", [
      sf "LADN" (.group none "LADN")]⟩,
    ⟨"9.11.3.30", "LADN", [
      sf "Length of DNN value" (.octets 1), sf "DNN value" (.takes "Length of DNN value"), sf "Tracking area identity list" (.within 1 "partial TAI list")]⟩,
    ⟨"9.11.3.31", "9.11.3.31", [
      flagsOf [ieiHalf, spareOf 2, ("SPRTI", 1), ("RAAI", 1)]]⟩,
    ⟨"9.11.3.31A", "9.11.3.31A", [
      flagsOf [ieiHalf, ("MA PDU session information value", 4)]]⟩,
    ⟨"9.11.3.31B", "9.11.3.31B", [
      sf "Mapped S-NSSAI" (.entries none 0 1 "mapped S-NSSAI")]⟩,
    ⟨"9.11.3.31B", "mapped S-NSSAI", [
      sf "Length of mapped S-NSSAI content" (.octets 1), sf "Mapped HPLMN SST" (.octets 1),
      sf "Mapped HPLMN SD" (.octets 3) (.is "Length of mapped S-NSSAI content" 4)]⟩,
    ⟨"9.11.3.31C", "9.11.3.31C", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.32", "9.11.3.32", [
      flagsOf [ieiHalf, ("TSC", 1), ("NAS key set identifier", 3)]]⟩,
    ⟨"9.11.3.33", "9.11.3.33", [
      sf "NAS message container contents" .rest]⟩,
    ⟨"9.11.3.34", "9.11.3.34", [
      flagsOf [("Type of ciphering algorithm", 4), ("Type of integrity protection algorithm", 4)]]⟩,
    ⟨"9.11.3.35", "9.11.3.35", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.36", "9.11.3.36", [
      flagsOf [ieiHalf, spareOf 2, ("DCNI", 1), ("NSSCI", 1)]]⟩,
    ⟨"9.11.3.36A", "9.11.3.36A", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.37", "9.11.3.37", [
      sf "S-NSSAI value" (.entries none 0 1 "S-NSSAI value")]⟩,
    mmSNSSAIValueFigure,
    ⟨"9.11.3.37A", "9.11.3.37A", [
      flagsOf [ieiHalf, spareOf 2, ("NSSAI inclusion mode", 2)]]⟩,
    mmPartialTAIListFigure,
    mmTAIFigure]
  lengths := [
    ("9.11.3.18A", 0, 65535), ("9.11.3.18B", 2, 255), ("9.11.3.18C", 31, 2672), ("9.11.3.18D", 1, 1), ("9.11.3.20", 1, 1), ("9.11.3.24", 1, 65535),
    ("9.11.3.29", 0, 808), ("9.11.3.30", 0, 1712), ("9.11.3.31", 1, 1), ("9.11.3.31A", 1, 1), ("9.11.3.31B", 2, 40), ("9.11.3.32", 1, 1), ("9.11.3.33", 1, 65535),
    ("9.11.3.34", 1, 1), ("9.11.3.36", 1, 1), ("9.11.3.37", 2, 144), ("9.11.3.37A", 1, 1)]

/-- The elements of 24.501 9.11.3.38 to 9.11.3.53A. -/
def mmThirdTable : MmTable where
  figures := [
    ⟨"9.11.3.38", "9.11.3.38", [
      sf "Operator-defined access category definition" (.entries none 0 1 "access category definition")]⟩,
    ⟨"9.11.3.38", "access category definition", [
      sf "Length of the definition" (.octets 1), sf "Precedence value" (.octets 1),
      flagsOf [("PSAC", 1), spareOf 2, ("Operator-defined access category number", 5)], sf "Criteria" (.within 1 "criteria component"),
      flagsOf [spareOf 3, ("Standardized access category", 5)] (.set "PSAC")]⟩,
    ⟨"9.11.3.38", "criteria component", [
      sf "Criteria type" (.octets 1), sf "Number of DNNs" (.octets 1) (.is "Criteria type" 0),
      sf "DNN" (.entries (some "Number of DNNs") 0 1 "DNN with its length") (.is "Criteria type" 0), sf "Number of app ids" (.octets 1) (.is "Criteria type" 1),
      sf "App id" (.group (some "Number of app ids") "app id value") (.is "Criteria type" 1), sf "Number of S-NSSAIs" (.octets 1) (.is "Criteria type" 2),
      sf "S-NSSAI" (.entries (some "Number of S-NSSAIs") 0 1 "S-NSSAI criterion") (.is "Criteria type" 2),
      sf "Value of a reserved type" .rest (.not (.atMost "Criteria type" 2))]⟩,
    ⟨"9.11.3.38", "app id value", [
      sf "OS id" (.octets 16), sf "OS app id" (.counted 1)]⟩,
    ⟨"9.11.3.38", "S-NSSAI criterion", [
      sf "S-NSSAI value length" (.octets 1), sf "SST" (.octets 1), sf "SD" (.octets 3) (.is "S-NSSAI value length" 4)]⟩,
    ⟨"9.11.3.39", "9.11.3.39", [
      sf "Payload container contents" .rest]⟩,
    ⟨"9.11.3.39", "9.11.3.39 event notification", [
      sf "Number of event notification indicators" (.octets 1),
      sf "Event notification indicator" (.entries (some "Number of event notification indicators") 1 1 "event notification indicator")]⟩,
    ⟨"9.11.3.39", "event notification indicator", [
      sf "Type of event notification indicator" (.octets 1), sf "Length of event notification indicator" (.octets 1),
      sf "Value of event notification indicator" .rest .more]⟩,
    ⟨"9.11.3.39", "9.11.3.39 multiple payloads", [
      sf "Number of entries" (.octets 1), sf "Payload container entry" (.entries (some "Number of entries") 0 2 "payload container entry")]⟩,
    ⟨"9.11.3.39", "payload container entry", [
      sf "Length of payload container entry" (.octets 2), flagsOf [("Number of optional IEs", 4), ("Payload container type", 4)],
      sf "Optional IE" (.entries (some "Number of optional IEs") 1 1 "optional IE"), sf "Payload container entry contents" .rest]⟩,
    ⟨"9.11.3.39", "optional IE", [
      sf "Type of optional IE" (.octets 1), sf "Length of optional IE" (.octets 1),
      flagsOf [spareOf 4, ("Value on four bits", 4)] (.among "Type of optional IE" [128, 160, 240]),
      sf "Value of optional IE" .rest (.not (.among "Type of optional IE" [128, 160, 240]))]⟩,
    ⟨"9.11.3.40", "9.11.3.40", [
      flagsOf [ieiHalf, ("Payload container type value", 4)]]⟩,
    ⟨"9.11.3.41", "9.11.3.41", [
      sf "PDU session identity 2 value" (.octets 1)]⟩,
    ⟨"9.11.3.42", "9.11.3.42", [
      flagsOf [("PSI(7)", 1), ("PSI(6)", 1), ("PSI(5)", 1), ("PSI(4)", 1), ("PSI(3)", 1), ("PSI(2)", 1), ("PSI(1)", 1), spareOf 1],
      flagsOf [("PSI(15)", 1), ("PSI(14)", 1), ("PSI(13)", 1), ("PSI(12)", 1), ("PSI(11)", 1), ("PSI(10)", 1), ("PSI(9)", 1), ("PSI(8)", 1)],
      sf "spare" .zeros .more]⟩,
    ⟨"9.11.3.43", "9.11.3.43", [
      sf "PDU session with its cause" (.group none "PDU session with its cause")]⟩,
    ⟨"9.11.3.43", "PDU session with its cause", [
      sf "PDU session ID" (.octets 1), sf "Cause value" (.octets 1)]⟩,
    ⟨"9.11.3.44", "9.11.3.44", [
      flagsOf [("PSI(7)", 1), ("PSI(6)", 1), ("PSI(5)", 1), ("PSI(4)", 1), ("PSI(3)", 1), ("PSI(2)", 1), ("PSI(1)", 1), spareOf 1],
      flagsOf [("PSI(15)", 1), ("PSI(14)", 1), ("PSI(13)", 1), ("PSI(12)", 1), ("PSI(11)", 1), ("PSI(10)", 1), ("PSI(9)", 1), ("PSI(8)", 1)],
      sf "spare" .zeros .more]⟩,
    ⟨"9.11.3.45", "9.11.3.45", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.46", "9.11.3.46", [
      sf "Rejected S-NSSAI" (.group none "rejected S-NSSAI")]⟩,
    ⟨"9.11.3.46", "rejected S-NSSAI", [
      flagsOf [("Length of rejected S-NSSAI", 4), ("Cause value", 4)], sf "SST" (.octets 1), sf "SD" (.octets 3) (.not (.is "Length of rejected S-NSSAI" 1))]⟩,
    ⟨"9.11.3.46A", "9.11.3.46A", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.47", "9.11.3.47", [
      flagsOf [ieiHalf, spareOf 1, ("Request type value", 3)]]⟩,
    ⟨"9.11.3.48", "9.11.3.48", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.48A", "9.11.3.48A", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.49", "9.11.3.49", [
      sf "Partial service area list" (.group none "partial service area list")]⟩,
    ⟨"9.11.3.49", "partial service area list", [
      flagsOf [("Allowed type", 1), ("Type of list", 2), ("Number of elements", 5)], flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)],
      flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)], sf "TAC" (.octets 3) (.atMost "Type of list" 2),
      sf "TAC" (.repeated "Number of elements" 3) (.all [(.is "Type of list" 0), (.atMost "Number of elements" 15)]),
      sf "Other TACs" (.sizedBy "Number of elements" [(16, 45), (17, 45), (18, 45), (19, 45), (20, 45), (21, 45), (22, 45), (23, 45), (24, 45), (25, 45), (26, 45), (27, 45), (28, 45), (29, 45), (30, 45), (31, 45)]) (.all [(.is "Type of list" 0), (.atLeast "Number of elements" 16)]),
      sf "Other TAIs" (.group (some "Number of elements") "TAI") (.all [(.is "Type of list" 2), (.atMost "Number of elements" 15)]),
      sf "Other TAIs" (.sizedBy "Number of elements" [(16, 90), (17, 90), (18, 90), (19, 90), (20, 90), (21, 90), (22, 90), (23, 90), (24, 90), (25, 90), (26, 90), (27, 90), (28, 90), (29, 90), (30, 90), (31, 90)]) (.all [(.is "Type of list" 2), (.atLeast "Number of elements" 16)])]⟩,
    ⟨"9.11.3.50", "9.11.3.50", [
      flagsOf [ieiHalf, ("Service type value", 4)]]⟩,
    ⟨"9.11.3.50A", "9.11.3.50A", [
      flagsOf [ieiHalf, spareOf 3, ("SAI", 1)]]⟩,
    ⟨"9.11.3.51", "9.11.3.51", [
      flagsOf [spareOf 3, ("AP", 1), ("ACK or MSSNPNSILS", 1), ("List type or MSSNPNSI", 1), ("List indication or MSSI", 1), ("SOR data type", 1)],
      sf "SOR-MAC" (.octets 16), sf "CounterSOR" (.octets 2) (.is "SOR data type" 0),
      sf "Secured packet" .rest (.all [(.is "SOR data type" 0), (.not (.set "List type or MSSNPNSI")), .more]),
      sf "PLMN ID and access technology list" (.group none "PLMN ID and access technology") (.all [(.is "SOR data type" 0), (.set "List type or MSSNPNSI"), (.not (.set "AP")), (.set "List indication or MSSI")]),
      sf "PLMN ID and access technology list" (.within 1 "PLMN ID and access technology") (.all [(.all [(.is "SOR data type" 0), (.set "List type or MSSNPNSI"), (.set "AP")]), (.set "List indication or MSSI")]),
      flagsOf [spareOf 4, ("SSSLI", 1), ("SSSI", 1), ("SSCMI", 1), ("SI", 1)] (.all [(.is "SOR data type" 0), (.set "List type or MSSNPNSI"), (.set "AP")]),
      sf "SOR-CMCI" (.within 2 "SOR-CMCI rule with its length") (.set "SI"), sf "SOR-SNPN-SI" (.within 2 "SOR-SNPN-SI") (.set "SSSI"),
      sf "SOR-SNPN-SI-LS" (.within 2 "SOR-SNPN-SI-LS") (.set "SSSLI")]⟩,
    ⟨"9.11.3.51", "PLMN ID and access technology", [
      sf "PLMN ID" (.octets 3), sf "Access technology identifier" (.octets 2)]⟩,
    ⟨"9.11.3.51", "SOR-CMCI rule with its length", [
      sf "SOR-CMCI rule" (.within 2 "SOR-CMCI rule")]⟩,
    ⟨"9.11.3.51", "SOR-CMCI rule", [
      sf "Tsor-cm timer value" (.octets 1), sf "Criterion type" (.octets 1), sf "DNN" (.counted 1) (.is "Criterion type" 1),
      sf "SST" (.octets 1) (.among "Criterion type" [2, 3]), sf "SD" (.octets 3) (.is "Criterion type" 3), sf "Superfluous octets" .rest .more]⟩,
    ⟨"9.11.3.51", "SOR-SNPN-SI", [
      flagsOf [spareOf 6, ("CLGI", 1), ("CLSI", 1)], sf "List of preferred SNPNs" (.within 2 "SNPN identity") (.set "CLSI"),
      sf "List of GINs" (.within 2 "GIN") (.set "CLGI"), sf "Superfluous octets" .rest .more]⟩,
    ⟨"9.11.3.51", "SNPN identity", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      flagsOf [spareOf 4, ("NID assignment mode", 4)], sf "NID value" (.octets 5)]⟩,
    ⟨"9.11.3.51", "GIN", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      flagsOf [spareOf 4, ("NID assignment mode", 4)], sf "NID value" (.octets 5)]⟩,
    ⟨"9.11.3.51", "SOR-SNPN-SI-LS", [
      flagsOf [spareOf 6, ("CLGLSI", 1), ("CLSLSI", 1)], sf "List of SNPNs for localized services" (.within 2 "SNPN info with its length") (.set "CLSLSI"),
      sf "List of GINs for localized services" (.within 2 "GIN info with its length") (.set "CLGLSI"), sf "Superfluous octets" .rest .more]⟩,
    ⟨"9.11.3.51", "SNPN info with its length", [
      sf "SNPN info" (.within 2 "SNPN info")]⟩,
    ⟨"9.11.3.51", "GIN info with its length", [
      sf "GIN info" (.within 2 "GIN info")]⟩,
    ⟨"9.11.3.51", "SNPN info", [
      flagsOf [spareOf 5, ("LVII", 1), ("LAII", 1), ("Time indication", 1)], flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)],
      flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)], flagsOf [spareOf 4, ("NID assignment mode", 4)],
      sf "NID value" (.octets 5), sf "Number of time periods" (.octets 1) (.set "Time indication"),
      sf "Time period" (.repeated "Number of time periods" 16) (.set "Time indication"), flagsOf [spareOf 5, ("TAISI", 1), ("TAIPI", 1), ("GADI", 1)] (.set "LAII"),
      sf "Geographical area descriptions and what follows" .rest (.set "GADI"), sf "Number of PLMNs" (.octets 1) (.all [(.not (.set "GADI")), (.set "TAIPI")]),
      sf "Tracking areas of PLMNs" (.group (some "Number of PLMNs") "tracking areas of a PLMN") (.all [(.not (.set "GADI")), (.set "TAIPI")]),
      sf "Number of SNPNs" (.octets 1) (.all [(.not (.set "GADI")), (.set "TAISI")]),
      sf "Tracking areas of SNPNs" (.group (some "Number of SNPNs") "tracking areas of an SNPN") (.all [(.not (.set "GADI")), (.set "TAISI")]),
      flagsOf [spareOf 7, ("TACI", 1)] (.all [(.not (.set "GADI")), (.set "LVII")]),
      sf "Number of TACs of validity" (.octets 1) (.all [(.not (.set "GADI")), (.set "TACI")]),
      sf "TAC of validity" (.repeated "Number of TACs of validity" 3) (.all [(.not (.set "GADI")), (.set "TACI")])]⟩,
    ⟨"9.11.3.51", "GIN info", [
      flagsOf [spareOf 5, ("LVII", 1), ("LAII", 1), ("Time indication", 1)], flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)],
      flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)], flagsOf [spareOf 4, ("NID assignment mode", 4)],
      sf "NID value" (.octets 5), sf "Number of time periods" (.octets 1) (.set "Time indication"),
      sf "Time period" (.repeated "Number of time periods" 16) (.set "Time indication"), flagsOf [spareOf 5, ("TAISI", 1), ("TAIPI", 1), ("GADI", 1)] (.set "LAII"),
      sf "Geographical area descriptions and what follows" .rest (.set "GADI"), sf "Number of PLMNs" (.octets 1) (.all [(.not (.set "GADI")), (.set "TAIPI")]),
      sf "Tracking areas of PLMNs" (.group (some "Number of PLMNs") "tracking areas of a PLMN") (.all [(.not (.set "GADI")), (.set "TAIPI")]),
      sf "Number of SNPNs" (.octets 1) (.all [(.not (.set "GADI")), (.set "TAISI")]),
      sf "Tracking areas of SNPNs" (.group (some "Number of SNPNs") "tracking areas of an SNPN") (.all [(.not (.set "GADI")), (.set "TAISI")]),
      flagsOf [spareOf 7, ("TACI", 1)] (.all [(.not (.set "GADI")), (.set "LVII")]),
      sf "Number of TACs of validity" (.octets 1) (.all [(.not (.set "GADI")), (.set "TACI")]),
      sf "TAC of validity" (.repeated "Number of TACs of validity" 3) (.all [(.not (.set "GADI")), (.set "TACI")])]⟩,
    ⟨"9.11.3.51", "tracking areas of a PLMN", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      sf "Number of TACs" (.octets 1), sf "TAC" (.repeated "Number of TACs" 3)]⟩,
    ⟨"9.11.3.51", "tracking areas of an SNPN", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      flagsOf [spareOf 4, ("NID assignment mode", 4)], sf "NID value" (.octets 5), sf "Number of TACs" (.octets 1), sf "TAC" (.repeated "Number of TACs" 3)]⟩,
    ⟨"9.11.3.51A", "9.11.3.51A", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.52", "9.11.3.52", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.53", "9.11.3.53", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.53A", "9.11.3.53A", [
      flagsOf [spareOf 5, ("REG", 1), ("ACK or UHP", 1), ("UPU data type", 1)], sf "UPU-MAC" (.octets 16), sf "CounterUPU" (.octets 2) (.is "UPU data type" 0),
      sf "UE parameters update data set" (.entries none 1 2 "UPU data set") (.is "UPU data type" 0)]⟩,
    ⟨"9.11.3.53A", "UPU data set", [
      flagsOf [spareOf 4, ("Type of the data set", 4)], sf "Length of the data set" (.octets 2), sf "Secured packet" .rest (.is "Type of the data set" 1),
      sf "Default configured NSSAI" (.entries none 0 1 "S-NSSAI value") (.is "Type of the data set" 2),
      flagsOf [spareOf 5, ("DREIEPS", 1), ("AOL", 1), ("DREI", 1)] (.is "Type of the data set" 3),
      flagsOf [("Routing indicator digit 2", 4), ("Routing indicator digit 1", 4)] (.is "Type of the data set" 4),
      flagsOf [("Routing indicator digit 4", 4), ("Routing indicator digit 3", 4)] (.is "Type of the data set" 4),
      flagsOf [spareOf 5, ("Protected REG", 1), ("Protected ACK", 1), ("Protected UPU data type", 1)] (.is "Type of the data set" 5),
      sf "Data set of reserved type" .rest (.not (.among "Type of the data set" [1, 2, 3, 4, 5]))]⟩,
    mmDNNWithItsLengthFigure,
    mmTAIFigure,
    mmSNSSAIValueFigure]
  lengths := [
    ("9.11.3.38", 0, 8320), ("9.11.3.39", 1, 65535), ("9.11.3.40", 1, 1), ("9.11.3.41", 1, 1), ("9.11.3.42", 2, 32), ("9.11.3.43", 2, 512), ("9.11.3.44", 2, 32),
    ("9.11.3.46", 2, 40), ("9.11.3.47", 1, 1), ("9.11.3.49", 4, 112), ("9.11.3.50", 1, 1), ("9.11.3.50A", 1, 1), ("9.11.3.51", 17, 65535), ("9.11.3.53A", 17, 65535)]

/-- The elements of 24.501 9.11.3.54 to 9.11.3.86. -/
def mmFourthTable : MmTable where
  figures := [
    ⟨"9.11.3.54", "9.11.3.54", [
      flagsOf [("5G-EA0", 1), ("128-5G-EA1", 1), ("128-5G-EA2", 1), ("128-5G-EA3", 1), ("5G-EA4", 1), ("5G-EA5", 1), ("5G-EA6", 1), ("5G-EA7", 1)],
      flagsOf [("5G-IA0", 1), ("128-5G-IA1", 1), ("128-5G-IA2", 1), ("128-5G-IA3", 1), ("5G-IA4", 1), ("5G-IA5", 1), ("5G-IA6", 1), ("5G-IA7", 1)],
      flagsOf [("EEA0", 1), ("128-EEA1", 1), ("128-EEA2", 1), ("128-EEA3", 1), ("EEA4", 1), ("EEA5", 1), ("EEA6", 1), ("EEA7", 1)] .more,
      flagsOf [("EIA0", 1), ("128-EIA1", 1), ("128-EIA2", 1), ("128-EIA3", 1), ("EIA4", 1), ("EIA5", 1), ("EIA6", 1), ("EIA7", 1)] (.present "EEA0"),
      sf "spare" .zeros .more]⟩,
    ⟨"9.11.3.55", "9.11.3.55", [
      flagsOf [spareOf 7, ("UE usage setting", 1)]]⟩,
    ⟨"9.11.3.56", "9.11.3.56", [
      flagsOf [spareOf 6, ("N1 mode reg", 1), ("S1 mode reg", 1)]]⟩,
    ⟨"9.11.3.57", "9.11.3.57", [
      flagsOf [("PSI(7)", 1), ("PSI(6)", 1), ("PSI(5)", 1), ("PSI(4)", 1), ("PSI(3)", 1), ("PSI(2)", 1), ("PSI(1)", 1), spareOf 1],
      flagsOf [("PSI(15)", 1), ("PSI(14)", 1), ("PSI(13)", 1), ("PSI(12)", 1), ("PSI(11)", 1), ("PSI(10)", 1), ("PSI(9)", 1), ("PSI(8)", 1)],
      sf "spare" .zeros .more]⟩,
    ⟨"9.11.3.68", "9.11.3.68", [
      sf "UE radio capability ID" .rest]⟩,
    ⟨"9.11.3.69", "9.11.3.69", [
      flagsOf [ieiHalf, spareOf 1, ("Deletion request", 3)]]⟩,
    ⟨"9.11.3.70", "9.11.3.70", [
      flagsOf [("Truncated AMF Set ID value", 4), ("Truncated AMF Pointer value", 4)]]⟩,
    ⟨"9.11.3.71", "9.11.3.71", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.72", "9.11.3.72", [
      flagsOf [ieiHalf, spareOf 3, ("N5GCREG", 1)]]⟩,
    ⟨"9.11.3.73", "9.11.3.73", [
      flagsOf [spareOf 4, ("NB-N1 mode DRX value", 4)]]⟩,
    ⟨"9.11.3.74", "9.11.3.74", [
      flagsOf [ieiHalf, spareOf 3, ("SCMR", 1)]]⟩,
    ⟨"9.11.3.75", "9.11.3.75", [
      sf "Partial extended rejected NSSAI list" (.group none "partial extended rejected NSSAI list")]⟩,
    ⟨"9.11.3.75", "partial extended rejected NSSAI list", [
      flagsOf [spareOf 1, ("Type of rejected list", 3), ("Number of rejected S-NSSAIs", 4)], sf "Back-off timer value" (.octets 1) (.is "Type of rejected list" 1),
      sf "First rejected S-NSSAI" (.group (some "one") "extended rejected S-NSSAI") (.atMost "Number of rejected S-NSSAIs" 7),
      sf "Other rejected S-NSSAIs" (.group (some "Number of rejected S-NSSAIs") "extended rejected S-NSSAI") (.atMost "Number of rejected S-NSSAIs" 7),
      sf "More than 8 entries" .rest (.atLeast "Number of rejected S-NSSAIs" 8)]⟩,
    ⟨"9.11.3.75", "extended rejected S-NSSAI", [
      flagsOf [("Length of the rejected S-NSSAI", 4), ("Cause of the rejection", 4)], sf "SST" (.octets 1),
      sf "SD" (.octets 3) (.among "Length of the rejected S-NSSAI" [4, 5, 8]),
      sf "Mapped HPLMN SST" (.octets 1) (.among "Length of the rejected S-NSSAI" [2, 5, 8]),
      sf "Mapped HPLMN SD" (.octets 3) (.is "Length of the rejected S-NSSAI" 8)]⟩,
    ⟨"9.11.3.76", "9.11.3.76", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.77", "9.11.3.77", [
      flagsOf [spareOf 4, ("Paging restriction type", 4)],
      flagsOf [("PSI(7)", 1), ("PSI(6)", 1), ("PSI(5)", 1), ("PSI(4)", 1), ("PSI(3)", 1), ("PSI(2)", 1), ("PSI(1)", 1), spareOf 1] (.among "Paging restriction type" [3, 4]),
      flagsOf [("PSI(15)", 1), ("PSI(14)", 1), ("PSI(13)", 1), ("PSI(12)", 1), ("PSI(11)", 1), ("PSI(10)", 1), ("PSI(9)", 1), ("PSI(8)", 1)] (.among "Paging restriction type" [3, 4]),
      sf "spare" .zeros (.all [(.among "Paging restriction type" [3, 4]), .more]),
      sf "Contents of another type" .rest (.all [(.not (.among "Paging restriction type" [3, 4])), .more])]⟩,
    ⟨"9.11.3.79", "9.11.3.79", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.80", "9.11.3.80", [
      flagsOf [("Type of information", 3), ("Paging subgroup ID or probability", 5)]]⟩,
    ⟨"9.11.3.81", "9.11.3.81", [
      flagsOf [spareOf 6, ("PRD", 2)]]⟩,
    ⟨"9.11.3.82", "9.11.3.82", [
      sf "NSSRG values for S-NSSAI" (.group none "NSSRG values for S-NSSAI")]⟩,
    ⟨"9.11.3.82", "NSSRG values for S-NSSAI", [
      sf "NSSRG values for S-NSSAI contents" (.within 1 "NSSRG entry")]⟩,
    ⟨"9.11.3.82", "NSSRG entry", [
      sf "Length of S-NSSAI contents" (.octets 1), sf "SST" (.octets 1), sf "SD" (.octets 3) (.among "Length of S-NSSAI contents" [4, 5, 8]),
      sf "Mapped HPLMN SST" (.octets 1) (.among "Length of S-NSSAI contents" [2, 5, 8]), sf "Mapped HPLMN SD" (.octets 3) (.is "Length of S-NSSAI contents" 8),
      sf "NSSRG value" (.group none "NSSRG value")]⟩,
    ⟨"9.11.3.82", "NSSRG value", [
      sf "NSSRG value for the S-NSSAI" (.octets 1)]⟩,
    ⟨"9.11.3.83", "9.11.3.83", [
      sf "PLMN ID" (.group none "PLMN ID")]⟩,
    ⟨"9.11.3.83", "PLMN ID", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)]]⟩,
    ⟨"9.11.3.84", "9.11.3.84", [
      sf "Minimum registration wait time" (.octets 1), sf "Maximum registration wait time" (.octets 1)]⟩,
    ⟨"9.11.3.85", "9.11.3.85", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)]]⟩,
    ⟨"9.11.3.86", "9.11.3.86", [
      sf "Extended CAG entry" (.group none "extended CAG entry")]⟩,
    ⟨"9.11.3.86", "extended CAG entry", [
      sf "Extended CAG entry contents" (.within 2 "extended CAG entry contents")]⟩,
    ⟨"9.11.3.86", "extended CAG entry contents", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      flagsOf [spareOf 4, ("CAILI", 1), ("LCI", 1), spareOf 1, ("CAGonly", 1)], sf "CAG-ID without additional information list" (.within 2 "CAG-ID") (.set "LCI"),
      sf "CAG-ID without a length" (.group none "CAG-ID") (.not (.set "LCI")),
      sf "CAG-ID with additional information list" (.within 2 "CAG-ID with additional information") (.set "CAILI"), sf "Superfluous octets" .rest .more]⟩,
    ⟨"9.11.3.86", "CAG-ID with additional information", [
      sf "CAG-ID with additional information contents" (.within 2 "CAG-ID with additional information contents")]⟩,
    ⟨"9.11.3.86", "CAG-ID with additional information contents", [
      sf "CAG-ID with additional information" (.octets 4), flagsOf [spareOf 1, ("SVII", 6), ("TVII", 1)], sf "Number of time periods" (.octets 1) (.set "TVII"),
      sf "Time period" (.repeated "Number of time periods" 16) (.set "TVII"), sf "Superfluous octets" .rest .more]⟩,
    mmCAGIDFigure]
  lengths := [
    ("9.11.3.54", 2, 8), ("9.11.3.55", 1, 1), ("9.11.3.56", 1, 1), ("9.11.3.57", 2, 32), ("9.11.3.68", 1, 255), ("9.11.3.69", 1, 1), ("9.11.3.70", 1, 1),
    ("9.11.3.72", 1, 1), ("9.11.3.73", 1, 1), ("9.11.3.74", 1, 1), ("9.11.3.75", 3, 88), ("9.11.3.77", 1, 33), ("9.11.3.80", 1, 1), ("9.11.3.81", 1, 1),
    ("9.11.3.82", 4, 4096), ("9.11.3.83", 0, 255), ("9.11.3.84", 2, 2), ("9.11.3.85", 3, 3), ("9.11.3.86", 0, 65535)]

/-- The elements of 24.501 9.11.3.87 to 9.11.3.112. -/
def mmFifthTable : MmTable where
  figures := [
    ⟨"9.11.3.87", "9.11.3.87", [
      sf "NSAG" (.group none "NSAG")]⟩,
    ⟨"9.11.3.87", "NSAG", [
      sf "NSAG contents" (.within 2 "NSAG contents")]⟩,
    ⟨"9.11.3.87", "NSAG contents", [
      sf "NSAG identifier" (.octets 1), sf "S-NSSAI list of NSAG" (.within 1 "S-NSSAI of an NSAG"), sf "NSAG priority" (.octets 1),
      sf "Tracking area list of the NSAG" (.within 1 "partial TAI list") .more]⟩,
    ⟨"9.11.3.87", "S-NSSAI of an NSAG", [
      sf "Length of the S-NSSAI" (.octets 1), sf "SST" (.octets 1), sf "SD" (.octets 3) (.is "Length of the S-NSSAI" 4)]⟩,
    ⟨"9.11.3.88", "9.11.3.88", [
      sf "ProSe relay transaction identity value" (.octets 1)]⟩,
    ⟨"9.11.3.89", "9.11.3.89", [
      sf "Relay service code" (.octets 3), sf "Nonce 1" (.octets 16), flagsOf [spareOf 7, ("UIT", 1)], sf "UE ID" .rest]⟩,
    ⟨"9.11.3.90", "9.11.3.90", [
      sf "Key KNR ProSe" (.octets 32), sf "Nonce 2" (.octets 16), sf "CP-PRUK ID" .rest]⟩,
    ⟨"9.11.3.91", "9.11.3.91", [
      flagsOf [ieiHalf, spareOf 2, ("MCSI", 1), ("MPSI", 1)]]⟩,
    ⟨"9.11.3.92", "9.11.3.92", [
      sf "SNPN identity of the list" (.group none "SNPN of a list")]⟩,
    ⟨"9.11.3.92", "SNPN of a list", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      sf "NID" (.octets 6)]⟩,
    ⟨"9.11.3.93", "9.11.3.93", [
      sf "N3IWF identifier type" (.octets 1), sf "IPv4 address" (.octets 4) (.among "N3IWF identifier type" [1, 3]),
      sf "IPv6 address" (.octets 16) (.among "N3IWF identifier type" [2, 3]), sf "N3IWF FQDN" .rest (.is "N3IWF identifier type" 4),
      sf "Identifier of reserved type" .rest (.not (.among "N3IWF identifier type" [1, 2, 3, 4]))]⟩,
    ⟨"9.11.3.94", "9.11.3.94", [
      flagsOf [spareOf 6, ("SSID ind", 1), ("TNGF ID ind", 1)], sf "TNGF ID" (.counted 1) (.set "TNGF ID ind"), sf "SSID" (.counted 1) (.set "SSID ind")]⟩,
    ⟨"9.11.3.95", "9.11.3.95", [
      flagsOf [spareOf 7, ("RecReq", 1)]]⟩,
    ⟨"9.11.3.96", "9.11.3.96", [
      sf "Extended LADN" (.group none "extended LADN")]⟩,
    ⟨"9.11.3.96", "extended LADN", [
      sf "Length of DNN value" (.octets 1), sf "DNN value" (.takes "Length of DNN value"), sf "Length of S-NSSAI contents" (.octets 1), sf "SST" (.octets 1),
      sf "SD" (.octets 3) (.among "Length of S-NSSAI contents" [4, 5, 8]), sf "Mapped HPLMN SST" (.octets 1) (.among "Length of S-NSSAI contents" [2, 5, 8]),
      sf "Mapped HPLMN SD" (.octets 3) (.is "Length of S-NSSAI contents" 8), sf "Tracking area identity list" (.within 1 "partial TAI list")]⟩,
    ⟨"9.11.3.97", "9.11.3.97", [
      sf "Alternative NSSAI entry" (.group none "alternative NSSAI entry")]⟩,
    ⟨"9.11.3.97", "alternative NSSAI entry", [
      sf "S-NSSAI to be replaced" (.within 1 "S-NSSAI without its length"), sf "Alternative S-NSSAI" (.within 1 "S-NSSAI without its length")]⟩,
    ⟨"9.11.3.97", "S-NSSAI without its length", [
      sf "S-NSSAI contents" .rest]⟩,
    ⟨"9.11.3.98", "9.11.3.98", [
      sf "Type 6 IE" (.group none "type 6 IE")]⟩,
    ⟨"9.11.3.98", "type 6 IE", [
      sf "IEI of the type 6 IE" (.octets 1), sf "Type 6 IE contents" (.counted 2)]⟩,
    ⟨"9.11.3.99", "9.11.3.99", [
      flagsOf [spareOf 7, ("NAPS", 1)]]⟩,
    ⟨"9.11.3.100", "9.11.3.100", [
      sf "Location validity of an S-NSSAI" (.group none "location validity of an S-NSSAI")]⟩,
    ⟨"9.11.3.100", "location validity of an S-NSSAI", [
      sf "Location validity contents" (.within 2 "location validity contents")]⟩,
    ⟨"9.11.3.100", "location validity contents", [
      sf "Length of S-NSSAI contents" (.octets 1), sf "SST" (.octets 1), sf "SD" (.octets 3) (.among "Length of S-NSSAI contents" [4, 5, 8]),
      sf "Mapped HPLMN SST" (.octets 1) (.among "Length of S-NSSAI contents" [2, 5, 8]), sf "Mapped HPLMN SD" (.octets 3) (.is "Length of S-NSSAI contents" 8),
      sf "Number of NR CGIs" (.octets 2), sf "NR CGI" (.group (some "Number of NR CGIs") "NR CGI")]⟩,
    ⟨"9.11.3.100", "NR CGI", [
      ⟨"octets", .bits 5 [("NR Cell ID", 36), spareOf 4], .yes⟩, flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)],
      flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)]]⟩,
    ⟨"9.11.3.101", "9.11.3.101", [
      sf "Time validity of an S-NSSAI" (.group none "time validity of an S-NSSAI")]⟩,
    ⟨"9.11.3.101", "time validity of an S-NSSAI", [
      sf "Time validity contents" (.within 1 "time validity contents")]⟩,
    ⟨"9.11.3.101", "time validity contents", [
      sf "Length of S-NSSAI contents" (.octets 1), sf "SST" (.octets 1), sf "SD" (.octets 3) (.among "Length of S-NSSAI contents" [4, 5, 8]),
      sf "Mapped HPLMN SST" (.octets 1) (.among "Length of S-NSSAI contents" [2, 5, 8]), sf "Mapped HPLMN SD" (.octets 3) (.is "Length of S-NSSAI contents" 8),
      sf "Time windows" (.within 1 "time window")]⟩,
    ⟨"9.11.3.101", "time window", [
      sf "Time window contents" (.within 1 "time window contents")]⟩,
    ⟨"9.11.3.101", "time window contents", [
      sf "Start time" (.octets 8), sf "Stop time" (.octets 8), flagsOf [spareOf 4, ("Recurrence pattern", 4)] .more, sf "Recurrence end time" (.octets 8) .more]⟩,
    ⟨"9.11.3.102", "9.11.3.102", [
      flagsOf [spareOf 7, ("NSONR", 1)]]⟩,
    ⟨"9.11.3.103", "9.11.3.103", [
      sf "Partial NSSAI entry" (.group none "partial NSSAI entry")]⟩,
    ⟨"9.11.3.103", "partial NSSAI entry", [
      sf "Length of S-NSSAI contents" (.octets 1), sf "SST" (.octets 1), sf "SD" (.octets 3) (.among "Length of S-NSSAI contents" [4, 5, 8]),
      sf "Mapped HPLMN SST" (.octets 1) (.among "Length of S-NSSAI contents" [2, 5, 8]), sf "Mapped HPLMN SD" (.octets 3) (.is "Length of S-NSSAI contents" 8),
      sf "Partial tracking area identity list" (.within 1 "partial TAI list")]⟩,
    ⟨"9.11.3.104", "9.11.3.104", [
      flagsOf [spareOf 7, ("AUN3REG", 1)]]⟩,
    ⟨"9.11.3.105", "9.11.3.105", [
      flagsOf [spareOf 5, ("HPASE", 1), ("MBSRAI", 2)], sf "spare" .zeros .more]⟩,
    ⟨"9.11.3.106", "9.11.3.106", [
      flagsOf [ieiHalf, spareOf 3, ("PRU", 1)]]⟩,
    ⟨"9.11.3.107", "9.11.3.107", [
      flagsOf [spareOf 6, ("ASKT", 2)], sf "Key content" (.counted 1)]⟩,
    ⟨"9.11.3.108", "9.11.3.108", [
      sf "On-demand S-NSSAI information" (.group none "on-demand S-NSSAI information")]⟩,
    ⟨"9.11.3.108", "on-demand S-NSSAI information", [
      sf "On-demand contents" (.within 1 "on-demand contents")]⟩,
    ⟨"9.11.3.108", "on-demand contents", [
      sf "Length of S-NSSAI contents" (.octets 1), sf "SST" (.octets 1), sf "SD" (.octets 3) (.among "Length of S-NSSAI contents" [4, 5, 8]),
      sf "Mapped HPLMN SST" (.octets 1) (.among "Length of S-NSSAI contents" [2, 5, 8]), sf "Mapped HPLMN SD" (.octets 3) (.is "Length of S-NSSAI contents" 8),
      sf "Slice deregistration inactivity timer" (.octets 3) .more]⟩,
    ⟨"9.11.3.109", "9.11.3.109", [
      flagsOf [spareOf 7, ("Sat-NR", 1)]]⟩,
    ⟨"9.11.3.110", "9.11.3.110", [
      sf "Contents coded elsewhere" .rest]⟩,
    ⟨"9.11.3.111", "9.11.3.111", [
      flagsOf [("Type of information", 3), ("LP-WUSPS paging subgroup ID or probability", 5)] .more, sf "Unknown octets" .rest .more]⟩,
    ⟨"9.11.3.112", "9.11.3.112", [
      flagsOf [ieiHalf, spareOf 3, ("LWS", 1)]]⟩,
    mmPartialTAIListFigure,
    mmTAIFigure]
  lengths := [
    ("9.11.3.87", 6, 3140), ("9.11.3.88", 1, 1), ("9.11.3.89", 20, 65535), ("9.11.3.90", 48, 65535), ("9.11.3.91", 1, 1), ("9.11.3.92", 9, 135),
    ("9.11.3.93", 5, 255), ("9.11.3.94", 1, 255), ("9.11.3.95", 1, 1), ("9.11.3.96", 0, 1784), ("9.11.3.97", 0, 144), ("9.11.3.98", 3, 65535), ("9.11.3.99", 1, 1),
    ("9.11.3.100", 14, 38608), ("9.11.3.101", 21, 255), ("9.11.3.102", 1, 1), ("9.11.3.103", 0, 805), ("9.11.3.104", 1, 1), ("9.11.3.105", 1, 255),
    ("9.11.3.106", 1, 1), ("9.11.3.107", 34, 255), ("9.11.3.108", 3, 208), ("9.11.3.109", 1, 1), ("9.11.3.111", 0, 255), ("9.11.3.112", 1, 1)]

/-- The elements of UE policy delivery (24.501 D.6). -/
def mmPolicyTable : MmTable where
  figures := [
    ⟨"D.6.2", "D.6.2", [
      sf "UE policy section management sublist" (.group none "UE policy section management sublist")]⟩,
    ⟨"D.6.2", "UE policy section management sublist", [
      sf "Sublist contents" (.within 2 "sublist contents")]⟩,
    ⟨"D.6.2", "sublist contents", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      sf "Instruction" (.group none "instruction")]⟩,
    ⟨"D.6.2", "instruction", [
      sf "Instruction contents" (.within 2 "instruction contents")]⟩,
    ⟨"D.6.2", "instruction contents", [
      sf "UPSC" (.octets 2), sf "UE policy part" (.group none "UE policy part")]⟩,
    ⟨"D.6.2", "UE policy part", [
      sf "UE policy part contents" (.within 2 "UE policy part contents")]⟩,
    ⟨"D.6.2", "UE policy part contents", [
      flagsOf [spareOf 4, ("UE policy part type", 4)], sf "UE policy part value" .rest]⟩,
    ⟨"D.6.3", "D.6.3", [
      sf "UE policy section management subresult" (.group none "UE policy section management subresult")]⟩,
    ⟨"D.6.3", "UE policy section management subresult", [
      sf "Number of results" (.octets 1), flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)],
      flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)], sf "Result" (.group (some "Number of results") "result")]⟩,
    ⟨"D.6.3", "result", [
      sf "UPSC" (.octets 2), sf "Failed instruction order" (.octets 2), sf "Cause" (.octets 1)]⟩,
    ⟨"D.6.4", "D.6.4", [
      sf "UPSI sublist" (.group none "UPSI sublist")]⟩,
    ⟨"D.6.4", "UPSI sublist", [
      sf "UPSI sublist contents" (.within 2 "UPSI sublist contents")]⟩,
    ⟨"D.6.4", "UPSI sublist contents", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)],
      sf "UPSC of the sublist" (.group none "UPSC of a sublist")]⟩,
    ⟨"D.6.4", "UPSC of a sublist", [
      sf "UPSC" (.octets 2)]⟩,
    ⟨"D.6.5", "D.6.5", [
      flagsOf [spareOf 3, ("E802CSTAG", 1), ("SupportRURE", 1), ("SVPSU", 1), ("EPSURSP", 1), ("SupportANDSP", 1)], sf "spare" .zeros .more]⟩,
    ⟨"D.6.6", "D.6.6", [
      sf "OS Id" (.group none "OS Id")]⟩,
    ⟨"D.6.6", "OS Id", [
      sf "OS Id value" (.octets 16)]⟩,
    ⟨"D.6.7", "D.6.7", [
      flagsOf [spareOf 7, ("NSSUI", 1)], sf "spare" .zeros .more]⟩,
    ⟨"D.6.8", "D.6.8", [
      flagsOf [spareOf 6, ("Replacement type", 2)], sf "Tuple" (.group none "tuple")]⟩,
    ⟨"D.6.8", "tuple", [
      sf "Tuple contents" (.within 2 "tuple contents")]⟩,
    ⟨"D.6.8", "tuple contents", [
      sf "Tuple ID" (.octets 1), sf "Number of network descriptor entries" (.octets 1),
      sf "Network descriptor entry" (.group (some "Number of network descriptor entries") "network descriptor entry"),
      sf "UPSC of the tuple" (.group none "UPSC of a sublist")]⟩,
    ⟨"D.6.8", "network descriptor entry", [
      sf "Network descriptor entry type" (.octets 1), sf "Number of PLMN IDs" (.octets 1) (.is "Network descriptor entry type" 1),
      sf "PLMN ID of the entry" (.group (some "Number of PLMN IDs") "PLMN ID of a descriptor") (.is "Network descriptor entry type" 1),
      sf "Number of MCCs" (.octets 1) (.is "Network descriptor entry type" 2),
      sf "MCC pairs" (.sizedBy "Number of MCCs" mccPairSizes) (.is "Network descriptor entry type" 2),
      flagsOf [("Odd MCC digit 2", 4), ("Odd MCC digit 1", 4)] (.all [(.is "Network descriptor entry type" 2), (.among "Number of MCCs" oddNumbers)]),
      flagsOf [spareOf 4, ("Odd MCC digit 3", 4)] (.all [(.is "Network descriptor entry type" 2), (.among "Number of MCCs" oddNumbers)])]⟩,
    ⟨"D.6.8", "PLMN ID of a descriptor", [
      flagsOf [("MCC digit 2", 4), ("MCC digit 1", 4)], flagsOf [("MNC digit 3", 4), ("MCC digit 3", 4)], flagsOf [("MNC digit 2", 4), ("MNC digit 1", 4)]]⟩]
  lengths := [
    ("D.6.2", 9, 65531), ("D.6.3", 9, 65531), ("D.6.4", 0, 65529), ("D.6.5", 1, 3), ("D.6.6", 16, 240), ("D.6.7", 1, 3), ("D.6.8", 1, 65530)]

def mmTables : List MmTable := [mmCommonTable, mmFirstTable, mmSecondTable, mmThirdTable, mmFourthTable, mmFifthTable, mmPolicyTable]

/-- The elements inside an element: the parameters of a service-level-AA container, the optional IEs of the entries of a payload container, and the type 6 IEs of a container of them,
which only the REGISTRATION ACCEPT has and whose IEIs are those of 24.501 8.2.7.54. -/
def parameterClauses : List (Nat × String) := [(0x10, "9.11.2.11"), (0x20, "9.11.2.12"), (0x30, "9.11.2.14"), (0x50, "9.11.2.18")]
def optionalIeClauses : List (Nat × String) := [(0x12, "9.11.3.41"), (0x24, "9.11.2.1"), (0x58, "9.11.3.2"), (0x37, "9.11.2.5"), (0x59, "9.11.3.41"), (0x80, "9.11.3.47"), (0x22, "9.11.2.8"),
  (0x25, "9.11.2.1B"), (0xf0, "9.11.3.46A"), (0xa0, "9.11.3.31A")]
def typeSixClauses : List (Nat × String) := [(1, "9.11.3.96"), (2, "9.11.3.100"), (3, "9.11.3.103"), (4, "9.11.3.103")]
def mmInside (x : SmSeen) : List SmSeen :=
  let ofFigure (t : MmTable) (fig type : String) (values : List String) (clauses : List (Nat × String)) := (t.instances x).filterMap fun i =>
    if i.figure != fig then none else (clauses.lookup (smValueIn i.got type)).bind fun c =>
      (i.got.find? fun g => values.contains g.name).map fun g => { x with clause := c, content := if g.data.isEmpty && g.value < 16 && g.name == "Value on four bits" then [g.value.toUInt8] else g.data }
  if x.clause == "9.11.2.10" then
    ofFigure mmCommonTable "service-level-AA parameter" "Type of service-level-AA parameter" ["Value of type 4 parameter"] parameterClauses ++
    ((mmCommonTable.instances x).filter (·.figure == "service-level-AA parameter")).flatMap fun i =>
      let t := smValueIn i.got "Type of service-level-AA parameter"
      if t / 16 == 10 then [{ x with clause := "9.11.2.17", content := [(t % 16).toUInt8] }]
      else if t == 0x40 then [{ x with clause := "9.11.2.15", content := smDataIn i.got "Value of type 4 parameter" }, { x with clause := "9.11.2.13", content := smDataIn i.got "Payload that follows its type" }]
      else []
  else if x.clause == "9.11.3.39 multiple payloads" then ofFigure mmThirdTable "optional IE" "Type of optional IE" ["Value on four bits", "Value of optional IE"] optionalIeClauses
  else if x.clause == "9.11.3.98" then (typeSixIes x.content.length x.content).filterMap fun (i, o) => (typeSixClauses.lookup i).map fun c => { x with clause := c, content := o }
  else []
/-- Each element with those inside it. -/
def mmWithInside (x : SmSeen) : List SmSeen := x :: mmInside x
def mmSightings (es : List Event) : List (Nat × SmSeen) := (mmEvents es).flatMap fun (n, e) => match e with | .wrote x => (mmWithInside x).map (n, ·) | _ => []
/-- The elements of a table that the nodes write. -/
def mmWrittenOf (t : MmTable) (es : List Event) : List (Nat × MmWritten t) := (mmSightings es).filterMap fun (n, x) => if t.has x.clause then some (n, ⟨x⟩) else none
/-- The element and the figures inside it, read with the table that has it. -/
def mmInstances (x : SmSeen) : List SmInstance := ((mmTables.find? (·.has x.clause)).map (·.instances x)).getD []
/-- The rows of the table for each figure read in each element written, whatever the element in which the figure is. -/
def mmCheckedBy (rows : List SmValueRow) (es : List Event) : List (Nat × SmChecked rows) :=
  (mmSightings es).flatMap fun (n, x) => (mmInstances x).flatMap fun i => (rows.filter (·.figure == i.figure)).map fun r => (n, ⟨x, i, r⟩)
/-- What is said of a fact, where the elements written last say one thing about it. When two figures of the same kind in them say the contrary, such as two partial lists of two types,
what is said cannot be tied to one of them and is not judged. -/
def mmMeantBy (table : List SmMeaning) (es : List Event) : List (Nat × MmMeant table) := (mmEvents es).flatMap fun (n, e) => match e with
  | .meant last c f b =>
    let l := (last.flatMap mmWithInside).flatMap fun x =>
      let rows := table.filter fun m => m.clause == c && m.fact == f
      if rows.isEmpty then [] else (mmInstances x).flatMap fun i => rows.filter fun m => m.figure == i.figure && m.when.holds x (i.got ++ i.inherited) false
    if l.any (·.so) && l.any (!·.so) then [] else l.map fun m => (n, ⟨m, b⟩)
  | _ => []

end FiveG.Nas
