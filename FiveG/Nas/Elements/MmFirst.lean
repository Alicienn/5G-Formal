import FiveG.Nas.Elements.MmFigures

/-! The elements of 24.501 9.11.3.1 to 9.11.3.18: how a node writes them, what their values mean, as what a receiver takes a value that is not used, and what a node does with them,
as tables read by one rule each. The figures and the lengths are in `MmFigures.lean`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

def mmFirstFigureClauses : List String := [
  "9.11.3.1", "9.11.3.2", "9.11.3.2A", "9.11.3.3", "9.11.3.4", "9.11.3.5", "9.11.3.6", "9.11.3.7", "9.11.3.8", "9.11.3.9", "9.11.3.9A", "9.11.3.10", "9.11.3.12",
  "9.11.3.12A", "9.11.3.13", "9.11.3.18"]
/-- An element of 24.501 9.11.3.1 to 9.11.3.18 follows its figure to its last octet: each field in its place, a field that a flag, a type or a length announces there
and no other, each list as long as its number or its length says, and each entry as long as its own length says. -/
abbrev mmFirstFollowTheirFigure : Rule (MmWritten mmFirstTable) where
  sources := [⟨"24.501", "9.11.3.1"⟩, ⟨"24.501", "9.11.3.2"⟩, ⟨"24.501", "9.11.3.2A"⟩, ⟨"24.501", "9.11.3.3"⟩, ⟨"24.501", "9.11.3.4"⟩, ⟨"24.501", "9.11.3.5"⟩, ⟨"24.501", "9.11.3.6"⟩, ⟨"24.501", "9.11.3.7"⟩, ⟨"24.501", "9.11.3.8"⟩, ⟨"24.501", "9.11.3.9"⟩, ⟨"24.501", "9.11.3.9A"⟩, ⟨"24.501", "9.11.3.10"⟩, ⟨"24.501", "9.11.3.12"⟩, ⟨"24.501", "9.11.3.12A"⟩, ⟨"24.501", "9.11.3.13"⟩, ⟨"24.501", "9.11.3.18"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := mmFirstFigureClauses.contains x.seen.clause = true
  demands x := x.follows = true
  respected := ⟨{ byUe := false, clause := "9.11.3.12", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.12", content := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstFollowTheirFigure.watch : Watch mmFirstFollowTheirFigure where read := mmWrittenOf mmFirstTable

/-- The value part of an element of 24.501 9.11.3.1 to 9.11.3.18 is no shorter and no longer than its clause allows, without the IEI and the length octets. -/
abbrev mmFirstLengthsAreInRange : Rule (MmWritten mmFirstTable) where
  sources := [⟨"24.501", "9.11.3.1"⟩, ⟨"24.501", "9.11.3.2"⟩, ⟨"24.501", "9.11.3.2A"⟩, ⟨"24.501", "9.11.3.3"⟩, ⟨"24.501", "9.11.3.4"⟩, ⟨"24.501", "9.11.3.5"⟩, ⟨"24.501", "9.11.3.6"⟩, ⟨"24.501", "9.11.3.7"⟩, ⟨"24.501", "9.11.3.8"⟩, ⟨"24.501", "9.11.3.9"⟩, ⟨"24.501", "9.11.3.9A"⟩, ⟨"24.501", "9.11.3.10"⟩, ⟨"24.501", "9.11.3.12"⟩, ⟨"24.501", "9.11.3.12A"⟩, ⟨"24.501", "9.11.3.13"⟩, ⟨"24.501", "9.11.3.18"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.bounds.isSome = true
  demands x := ∀ b ∈ x.bounds, b.1 ≤ x.seen.content.length ∧ x.seen.content.length ≤ b.2
  respected := ⟨{ byUe := false, clause := "9.11.3.12", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.12", content := [1, 0] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstLengthsAreInRange.watch : Watch mmFirstLengthsAreInRange where read := mmWrittenOf mmFirstTable

/-- Every spare bit and every spare octet of an element of 24.501 9.11.3.1 to 9.11.3.18 that follows its figure is 0, in the element and in each entry inside it. -/
abbrev mmFirstSpareBitsAreZero : Rule (MmWritten mmFirstTable) where
  sources := [⟨"24.501", "9.11.3.1"⟩, ⟨"24.501", "9.11.3.2A"⟩, ⟨"24.501", "9.11.3.3"⟩, ⟨"24.501", "9.11.3.4"⟩, ⟨"24.501", "9.11.3.5"⟩, ⟨"24.501", "9.11.3.6"⟩, ⟨"24.501", "9.11.3.9"⟩, ⟨"24.501", "9.11.3.9A"⟩, ⟨"24.501", "9.11.3.12"⟩, ⟨"24.501", "9.11.3.12A"⟩, ⟨"24.501", "9.11.3.13"⟩, ⟨"24.501", "9.11.3.18"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.follows = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := ⟨{ byUe := false, clause := "9.11.3.12", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.12", content := [5] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstSpareBitsAreZero.watch : Watch mmFirstSpareBitsAreZero where read := mmWrittenOf mmFirstTable

def mmFirstRows : List SmValueRow := [
  { clause := "9.11.3.1", figure := "9.11.3.1", given := (.known (fact "supporting only multi-hop relay of 24.554")), holds := (.all [(.set "5G ProSe-MCI"), (.setCount ["5G ProSe-l2relay", "5G ProSe-l3relay", "5G ProSe-l2rmt", "5G ProSe-l3rmt", "5G ProSe-l3U2U relay", "5G ProSe-l3end", "5G ProSe-L2IMrelay", "5G ProSe-L3IMrelay"] 1 8)]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.among "Type of identity" [2, 4]), holds := (.all [(.set "bit 8"), (.is "SUPI format or bits 5 to 7" 7), (.is "bit 4" 0)]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.is "Type of identity" 1), holds := (.all [(.is "bit 8" 0), (.is "bit 4" 0)]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.among "Type of identity" [0, 7]), holds := (.all [(.is "bit 8" 0), (.is "SUPI format or bits 5 to 7" 0), (.is "bit 4" 0)]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.is "Type of identity" 6), holds := (.all [(.is "bit 8" 0), (.is "SUPI format or bits 5 to 7" 0)]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.among "Type of identity" [3, 5]), holds := (.all [(.any [(.is "bit 8" 0), (.atMost "SUPI format or bits 5 to 7" 1)]), (.eachAtMost "Identity digit p" 9), (.eachAmong "Identity digit p+1" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.all [(.among "Type of identity" [3, 5]), (.set "bit 4")]), holds := (.eachAtMost "Identity digit p+1" 9) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.all [(.among "Type of identity" [3, 5]), (.is "bit 4" 0)]), holds := (.has "Identity digit p+1" 15) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.present "Routing indicator digit 1"), holds := (.all [(.atMost "Routing indicator digit 1" 9), (.among "Routing indicator digit 2" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15]), (.among "Routing indicator digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15]), (.among "Routing indicator digit 4" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15]), (SmTest.implies (.is "Routing indicator digit 2" 15) (.is "Routing indicator digit 3" 15)), (SmTest.implies (.is "Routing indicator digit 3" 15) (.is "Routing indicator digit 4" 15))]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.all [(.present "Routing indicator digit 1"), fromUe, (.known (fact "without a routing indicator in the USIM and in the ME"))]), holds := (.all [(.is "Routing indicator digit 1" 0), (.is "Routing indicator digit 2" 15), (.is "Routing indicator digit 3" 15), (.is "Routing indicator digit 4" 15)]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.present "Protection scheme Id"), holds := (.not (.among "Protection scheme Id" [3, 4, 5, 6, 7, 8, 9, 10, 11])) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.present "Protection scheme Id"), holds := (.all [(SmTest.implies (.is "Protection scheme Id" 0) (.is "Home network public key identifier" 0)), (.not (.is "Home network public key identifier" 255))]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.all [(.present "Protection scheme Id"), (.is "Protection scheme Id" 0)]), holds := (.all [(.eachAtMost "MSIN digit n" 9), (.eachAmong "MSIN digit n+1" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.4", figure := "9.11.3.4", given := (.all [(.present "Protection scheme Id"), (.is "Protection scheme Id" 0), (.known (fact "writing an MSIN with an odd number of digits"))]), holds := (.has "MSIN digit n+1" 15) },
  { clause := "9.11.3.5", figure := "9.11.3.5", given := (.all [fromNetwork, (.present "RestrictEC")]), holds := (.all [(.not (.is "RestrictEC" 3)), (SmTest.implies (.known (fact "in NB-N1 mode")) (.atMost "RestrictEC" 1))]) },
  { clause := "9.11.3.6", figure := "9.11.3.6", holds := (.not (.is "5GS registration result value" 7)) },
  { clause := "9.11.3.8", figure := "9.11.3.8", given := (.all [(.present "MCC digit 1"), (.not (.known (fact "storing an MCC or MNC with a digit out of range")))]), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.8", figure := "9.11.3.8", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.8", figure := "9.11.3.8", given := (.known (fact "writing a deleted TAI")), holds := (.is "TAC" 16777214) },
  { clause := "9.11.3.9", figure := "partial TAI list", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.9", figure := "partial TAI list", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.9", figure := "TAI", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.9", figure := "TAI", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.9", figure := "partial TAI list", holds := (.not (.is "Type of list" 3)) },
  { clause := "9.11.3.9", figure := "partial TAI list", given := (.known (fact "sending the list for an SNPN")), holds := (.not (.is "Type of list" 2)) },
  { clause := "9.11.3.9A", figure := "9.11.3.9A", holds := (.all [(.atMost "EPS-PNB-CIoT" 2), (.atMost "5GS-PNB-CIoT" 2)]) }]

/-- A node writes the elements of 24.501 9.11.3.1 to 9.11.3.18 with the values that their clauses demand. 9.11.3.1: for a UE that supports only multi-hop relay, the
multi-hop bit with the bits that go with it; 9.11.3.4: decimal digits in MCC and MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two
digits, 1111 before a 5G-GUTI or a 5G-S-TMSI, and bit 4 zero, bits 8 and 4 of the first octet zero in a SUCI, bits 4 to 8 of the first octet zero for no identity and
for an EUI-64, bits 5 to 8 of the first octet zero for a MAC address, decimal digits in an IMEI or IMEISV, apart from the end mark, no end mark when the number of
digits is odd, an end mark 1111 when the number of digits is even, a routing indicator of one to four decimal digits, the places left filled with 1111, routing digit 1
zero and the other three 1111 when no routing indicator is configured, no reserved protection scheme, a public key identifier 0 with the null scheme, and never 255,
with the null scheme, the MSIN in decimal digits, 1111 at the end of an MSIN with an odd number of digits; 9.11.3.5: no reserved enhanced coverage restriction: never 3,
and in NB-N1 mode not 2 either; 9.11.3.6: no reserved registration result 7; 9.11.3.8: decimal digits in MCC and MNC, the third MNC digit 1111 when there are two, third
digit 1111 for an MNC of two digits, a deleted TAI marked by a TAC of ones with its last bit zero; 9.11.3.9: decimal digits in MCC and MNC, the third MNC digit 1111
when there are two, third digit 1111 for an MNC of two digits, no reserved type of partial list, no list of TAIs of several PLMNs in an SNPN; 9.11.3.9A: no reserved
preferred CIoT behaviour. -/
abbrev mmFirstValuesAsDemanded : Rule (SmChecked mmFirstRows) where
  sources := [⟨"24.501", "9.11.3.1"⟩, ⟨"24.501", "9.11.3.4"⟩, ⟨"24.501", "9.11.3.5"⟩, ⟨"24.501", "9.11.3.6"⟩, ⟨"24.501", "9.11.3.8"⟩, ⟨"24.501", "9.11.3.9"⟩, ⟨"24.501", "9.11.3.9A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ mmFirstRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.3.6", content := [] }, ⟨"9.11.3.6", [⟨"5GS registration result value", 1, []⟩], []⟩,
    { clause := "9.11.3.6", figure := "9.11.3.6", holds := (.not (.is "5GS registration result value" 7)) }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.6", content := [] }, ⟨"9.11.3.6", [⟨"5GS registration result value", 7, []⟩], []⟩,
    { clause := "9.11.3.6", figure := "9.11.3.6", holds := (.not (.is "5GS registration result value" 7)) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstValuesAsDemanded.watch : Watch mmFirstValuesAsDemanded where read := mmCheckedBy mmFirstRows

def mmFirstShouldRows : List SmValueRow := [
  { clause := "9.11.3.1", figure := "9.11.3.1", given := (.set "5G ProSe-MCI"), holds := (.setCount ["5G ProSe-l2relay", "5G ProSe-l3relay", "5G ProSe-l2rmt", "5G ProSe-l3rmt", "5G ProSe-l3U2U relay", "5G ProSe-l3end", "5G ProSe-L2IMrelay", "5G ProSe-L3IMrelay"] 1 8) }]

/-- A node should write in the elements of 24.501 9.11.3.1 to 9.11.3.18 what their clauses recommend. 9.11.3.1: with multi-hop relay communication, at least one of the
eight relay, remote and end UE bits that go with it. -/
abbrev mmFirstValuesShouldBeSo : Rule (SmChecked mmFirstShouldRows) where
  sources := [⟨"24.501", "9.11.3.1"⟩]
  strength := .should
  actors := ["UE", "network"]
  applies x := x.row ∈ mmFirstShouldRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := true, clause := "9.11.3.1", content := [] }, ⟨"9.11.3.1", [⟨"5G ProSe-MCI", 1, []⟩, ⟨"5G ProSe-l3rmt", 1, []⟩], []⟩,
    { clause := "9.11.3.1", figure := "9.11.3.1", given := (.set "5G ProSe-MCI"), holds := (.setCount ["5G ProSe-l2relay", "5G ProSe-l3relay", "5G ProSe-l2rmt", "5G ProSe-l3rmt", "5G ProSe-l3U2U relay", "5G ProSe-l3end", "5G ProSe-L2IMrelay", "5G ProSe-L3IMrelay"] 1 8) }⟩
  broken := ⟨{ byUe := true, clause := "9.11.3.1", content := [] }, ⟨"9.11.3.1", [⟨"5G ProSe-MCI", 1, []⟩], []⟩,
    { clause := "9.11.3.1", figure := "9.11.3.1", given := (.set "5G ProSe-MCI"), holds := (.setCount ["5G ProSe-l2relay", "5G ProSe-l3relay", "5G ProSe-l2rmt", "5G ProSe-l3rmt", "5G ProSe-l3U2U relay", "5G ProSe-l3end", "5G ProSe-L2IMrelay", "5G ProSe-L3IMrelay"] 1 8) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstValuesShouldBeSo.watch : Watch mmFirstValuesShouldBeSo where read := mmCheckedBy mmFirstShouldRows

def mmFirstMeanings1 : List SmMeaning :=
  smFlags "9.11.3.1" "9.11.3.1" [("SGC", "the UE supports service gap control"),
    ("5G-IPHC-CP CIoT", "the UE supports IP header compression for control plane CIoT 5GS optimization"), ("N3 data", "the UE lacks N3 data transfer"),
    ("5G-CP CIoT", "the UE supports control plane CIoT 5GS optimization"), ("RestrictEC", "the UE supports the restriction of enhanced coverage"),
    ("LPP", "the UE supports LPP in N1 mode"), ("HO attach", "the UE supports ATTACH REQUEST with PDN CONNECTIVITY REQUEST to hand a PDU session over to S1 mode"),
    ("S1 mode", "the UE supports S1 mode")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("RACS", "the UE supports RACS"), ("NSSAA", "the UE supports slice-specific authentication and authorization"),
    ("5G-LCS", "the UE supports LCS notification mechanisms"), ("V2XCNPC5", "the UE supports V2X over NR-PC5"), ("V2XCEPC5", "the UE supports V2X over E-UTRA-PC5"),
    ("V2X-Uu", "the UE supports V2X over Uu"), ("5G-UP CIoT", "the UE supports user plane CIoT 5GS optimization"),
    ("5GSRVCC", "the UE supports 5G-SRVCC from NG-RAN to UTRAN")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("5G ProSe-l2relay", "the UE supports acting as a layer-2 UE-to-network relay"),
    ("5G ProSe-dc", "the UE supports 5G ProSe direct communication"), ("5G ProSe-dd", "the UE supports 5G ProSe direct discovery"),
    ("ER-NSSAI", "the UE supports the extended rejected NSSAI"),
    ("5G-EHC-CP CIoT", "the UE supports Ethernet header compression for control plane CIoT 5GS optimization"),
    ("multipleUP", "the UE supports multiple user-plane resources in NB-N1 mode"), ("WUSA", "the UE supports receiving WUS assistance information"),
    ("CAG", "the UE supports CAG")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("PR", "the UE supports paging restriction"), ("RPR", "the UE supports rejecting a paging request"),
    ("PIV", "the UE supports the paging indication for voice services"), ("NCR", "the UE supports the release of the N1 NAS signalling connection"),
    ("NR-PSSI", "the UE supports NR paging subgrouping"), ("5G ProSe-l3rmt", "the UE supports acting as a layer-3 UE-to-network remote UE"),
    ("5G ProSe-l2rmt", "the UE supports acting as a layer-2 UE-to-network remote UE"),
    ("5G ProSe-l3relay", "the UE supports acting as a layer-3 UE-to-network relay")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("MPSIU", "the UE supports an MPS indicator update"), ("UAS", "the UE supports UAS services"), ("NSAG", "the UE supports NSAG"),
    ("Ex-CAG", "the UE supports the extended CAG information list"), ("SSNPNSI", "the UE supports SOR-SNPN-SI"),
    ("EventNotification", "the UE supports event notification to upper layers"), ("MINT", "the UE supports MINT"), ("NSSRG", "the UE supports NSSRG")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("SBTS", "the UE supports slice-based TNGF selection"), ("NSR", "the UE supports network slice replacement"),
    ("LADN-DS", "the UE supports LADN per DNN and S-NSSAI"), ("RANtiming", "the UE supports reconnection on a change of the RAN timing synchronization status"),
    ("ECI", "the UE supports enhanced CAG information"), ("ESI", "the UE supports equivalent SNPNs"),
    ("RCMAN", "the UE supports REGISTRATION COMPLETE in answer to NSAG information"),
    ("RCMAP", "the UE supports REGISTRATION COMPLETE in answer to negotiated PEIPS assistance information")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("5G ProSe-l2end", "the UE supports acting as a layer-2 end UE"),
    ("5G ProSe-l3U2U relay", "the UE supports acting as a layer-3 UE-to-UE relay"), ("5G ProSe-l2U2U relay", "the UE supports acting as a layer-2 UE-to-UE relay"),
    ("RSLPS", "the UE supports being a sidelink positioning server UE"), ("SBNS", "the UE supports slice-based N3IWF selection"),
    ("UN-PER", "the UE supports the unavailability period"), ("A2XNPC5", "the UE supports A2X over NR-PC5"), ("A2XEPC5", "the UE supports A2X over E-UTRA-PC5")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("A2X-Uu", "the UE supports A2X over Uu"), ("SLVI", "the UE supports S-NSSAI location validity information"),
    ("TempNS", "the UE supports S-NSSAI time validity information"), ("SUPL", "the UE supports user plane positioning by SUPL"),
    ("LCS-UPP", "the UE supports user plane positioning by LCS-UPP"), ("PNS", "the UE supports the partial network slice"),
    ("RSLP", "the UE supports ranging and sidelink positioning"), ("5G ProSe-l3end", "the UE supports acting as a layer-3 end UE")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("LP-WUSPSAI-SI", "the UE supports LP-WUSPS assistance information"),
    ("ATUC", "the UE supports access technology utilization control"), ("RSLPPU", "the UE supports ranging and sidelink positioning with a 5G ProSe capable UE"),
    ("RSLPVU", "the UE supports ranging and sidelink positioning with a V2X capable UE"), ("NSUC", "the UE supports network slice usage control"),
    ("RSLPL", "the UE supports ranging and sidelink positioning for a located UE"),
    ("NVL-SATNR", "the UE supports the network-verified UE location over satellite NG-RAN"), ("MCSIU", "the UE supports an MCS indicator update")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("LWD", "the UE supports LP-WUS disabling"), ("EF5L", "the UE supports the ExtendedFacility IE for 5G LCS"),
    ("MINT-EPS", "the UE supports MINT-EPS"), ("5G ProSe-L2IMrelay", "the UE supports acting as a layer-2 intermediate UE-to-network relay"),
    ("5G ProSe-L3IMrelay", "the UE supports acting as a layer-3 intermediate UE-to-network relay"),
    ("MLCSUP", "the UE supports several LCS secured user plane connections"), ("5G ProSe-MCI", "the UE supports multi-hop relay communication"),
    ("OPHPAE", "the UE supports the operator policy that exempts high priority access from service area restrictions")] ++
  smFlags "9.11.3.1" "9.11.3.1" [("LCSCDL", "the UE supports location service continuity between 5GS and EPS for deferred location"),
    ("NonSATLSP", "the UE supports receiving 5GMM cause 78 from NG-RAN for lower PLMN selection")] ++
  smValues "9.11.3.2" "9.11.3.2" "Cause value" [(3, "the 5GMM cause is Illegal UE"), (5, "the 5GMM cause is PEI not accepted"),
    (6, "the 5GMM cause is Illegal ME"), (7, "the 5GMM cause is 5GS services not allowed"), (9, "the 5GMM cause is UE identity not derived by the network"),
    (10, "the 5GMM cause is implicitly de-registered"), (11, "the 5GMM cause is PLMN not allowed"), (12, "the 5GMM cause is tracking area not allowed"),
    (13, "the 5GMM cause is roaming not allowed in this tracking area"), (15, "the 5GMM cause is no suitable cells in tracking area"),
    (20, "the 5GMM cause is MAC failure"), (21, "the 5GMM cause is synch failure"), (22, "the 5GMM cause is congestion"),
    (23, "the 5GMM cause is UE security capabilities mismatch"), (24, "the 5GMM cause is security mode rejected, unspecified"),
    (26, "the 5GMM cause is non-5G authentication unacceptable"), (27, "the 5GMM cause is N1 mode not allowed"), (28, "the 5GMM cause is restricted service area"),
    (31, "the 5GMM cause is redirection to EPC required"), (36, "the 5GMM cause is IAB-node operation not authorized"),
    (43, "the 5GMM cause is LADN not available"), (62, "the 5GMM cause is no network slices available"),
    (65, "the 5GMM cause is maximum number of PDU sessions reached"), (67, "the 5GMM cause is insufficient resources for specific slice and DNN"),
    (69, "the 5GMM cause is insufficient resources for specific slice"), (71, "the 5GMM cause is ngKSI already in use"),
    (72, "the 5GMM cause is non-3GPP access to 5GCN not allowed"), (73, "the 5GMM cause is serving network not authorized"),
    (74, "the 5GMM cause is temporarily not authorized for this SNPN"), (75, "the 5GMM cause is permanently not authorized for this SNPN"),
    (76, "the 5GMM cause is not authorized for this CAG, or for CAG cells only"), (77, "the 5GMM cause is wireline access area not allowed"),
    (78, "the 5GMM cause is PLMN not allowed to operate at the present UE location"), (79, "the 5GMM cause is UAS services not allowed"),
    (80, "the 5GMM cause is disaster roaming for the determined PLMN not allowed"), (81, "the 5GMM cause is selected N3IWF not compatible with the allowed NSSAI"),
    (82, "the 5GMM cause is selected TNGF not compatible with the allowed NSSAI"), (90, "the 5GMM cause is payload was not forwarded"),
    (91, "the 5GMM cause is DNN not supported or not subscribed in the slice"), (92, "the 5GMM cause is insufficient user-plane resources for the PDU session"),
    (93, "the 5GMM cause is onboarding services terminated"), (94, "the 5GMM cause is user plane positioning not authorized"),
    (95, "the 5GMM cause is semantically incorrect message"), (96, "the 5GMM cause is invalid mandatory information"),
    (97, "the 5GMM cause is message type non-existent or not implemented"), (98, "the 5GMM cause is message type not compatible with the protocol state"),
    (99, "the 5GMM cause is information element non-existent or not implemented"), (100, "the 5GMM cause is conditional IE error"),
    (101, "the 5GMM cause is message not compatible with the protocol state"), (111, "the 5GMM cause is protocol error, unspecified")] ++
  smValues "9.11.3.2A" "9.11.3.2A" "DRX value" [(0, "no DRX value is specified"), (1, "the DRX cycle parameter T is 32"), (2, "the DRX cycle parameter T is 64"),
    (3, "the DRX cycle parameter T is 128"), (4, "the DRX cycle parameter T is 256")] ++
  smValues "9.11.3.3" "9.11.3.3" "Type of identity" [(1, "the identity requested is a SUCI"), (2, "the identity requested is a 5G-GUTI"),
    (3, "the identity requested is an IMEI"), (4, "the identity requested is a 5G-S-TMSI"), (5, "the identity requested is an IMEISV"),
    (6, "the identity requested is a MAC address"), (7, "the identity requested is an EUI-64")]
def mmFirstMeanings2 : List SmMeaning :=
  smValues "9.11.3.4" "9.11.3.4" "Type of identity" [(0, "no identity is given"), (1, "the identity given is a SUCI"), (2, "the identity given is a 5G-GUTI"),
    (3, "the identity given is an IMEI"), (4, "the identity given is a 5G-S-TMSI"), (5, "the identity given is an IMEISV"),
    (6, "the identity given is a MAC address"), (7, "the identity given is an EUI-64")] ++
  smFlags "9.11.3.4" "9.11.3.4" [("bit 4", "the number of identity digits is odd")] (.among "Type of identity" [3, 5]) ++
  smFlags "9.11.3.4" "9.11.3.4" [("bit 4", "the MAC address cannot serve to identify the equipment")] (.is "Type of identity" 6) ++
  smValues "9.11.3.4" "9.11.3.4" "SUPI format or bits 5 to 7" [(0, "the SUPI format is IMSI"), (1, "the SUPI format is network specific identifier"),
    (2, "the SUPI format is GCI"), (3, "the SUPI format is GLI")] (.is "Type of identity" 1) ++
  smValues "9.11.3.4" "9.11.3.4" "Protection scheme Id" [(0, "the protection scheme is the null scheme"), (1, "the protection scheme is ECIES profile A"),
    (2, "the protection scheme is ECIES profile B")] ++
  smIf "9.11.3.4" "9.11.3.4" (.all [(.present "Protection scheme Id"), (.atLeast "Protection scheme Id" 12)]) "the protection scheme is one of the operator" ++
  smIf "9.11.3.4" "9.11.3.4" (.all [(.present "Protection scheme Id"), (.not (.is "Protection scheme Id" 0))]) "the scheme output is given in hexadecimal digits" ++
  smIf "9.11.3.4" "9.11.3.4" (.among "Type of identity" [2, 4]) "AMF Set ID, AMF Pointer and 5G-TMSI are in binary, highest bit first" ++
  smIf "9.11.3.4" "9.11.3.4" (.is "Type of identity" 2) "AMF Region ID, AMF Set ID, AMF Pointer and 5G-TMSI are those of the 5G-GUTI of 23.003" ++
  smIf "9.11.3.4" "9.11.3.4" (.present "MCC digit 1") "the MCC is coded as E.212 annex A says" ++
  smIf "9.11.3.4" "9.11.3.4" (.among "Type of identity" [3, 5]) "the format of the IMEI or IMEISV is that of 23.003" ++
  smIf "9.11.3.4" "9.11.3.4" (.is "Type of identity" 1) "the fields of the SUCI are those of 23.003" ++
  smIf "9.11.3.4" "9.11.3.4" (.present "Home network public key identifier") "the public key identifier is coded as 23.003 says" ++
  smIf "9.11.3.4" "9.11.3.4" (.all [(.is "Type of identity" 1), (.is "SUPI format or bits 5 to 7" 1)]) "the SUCI NAI is a UTF-8 NAI built as 28.7.3 of 23.003 says"
def mmFirstMeanings3 : List SmMeaning :=
  smIf "9.11.3.4" "9.11.3.4" (.all [(.is "Type of identity" 1), (.is "SUPI format or bits 5 to 7" 2)]) "the SUCI NAI is a UTF-8 NAI built as 28.15.5 of 23.003 says" ++
  smIf "9.11.3.4" "9.11.3.4" (.all [(.is "Type of identity" 1), (.is "SUPI format or bits 5 to 7" 3)]) "the SUCI NAI is a UTF-8 NAI built as 28.16.5 of 23.003 says" ++
  smIf "9.11.3.4" "9.11.3.4" (.is "Type of identity" 6) "the MAC address is that of IEEE 802 clause 8, highest bit first" ++
  smIf "9.11.3.4" "9.11.3.4" (.is "Type of identity" 7) "the identifier is an EUI-64, highest bit first" ++
  smFlags "9.11.3.5" "9.11.3.5" [("MPSI", "access identity 1 is valid"), ("IWK N26", "the network supports interworking without N26"),
    ("IMS-VoPS-N3GPP", "the network supports IMS voice over PS session over non-3GPP access"),
    ("IMS-VoPS-3GPP", "the network supports IMS voice over PS session over 3GPP access")] ++
  smValues "9.11.3.5" "9.11.3.5" "EMC" [(0, "emergency services are not supported over 3GPP access"),
    (1, "emergency services are supported over 3GPP access in NR connected to 5GCN only"),
    (2, "emergency services are supported over 3GPP access in E-UTRA connected to 5GCN only"),
    (3, "emergency services are supported over 3GPP access in NR and in E-UTRA connected to 5GCN")] ++
  smValues "9.11.3.5" "9.11.3.5" "EMF" [(0, "emergency services fallback is not supported over 3GPP access"),
    (1, "emergency services fallback is supported over 3GPP access in NR connected to 5GCN only"),
    (2, "emergency services fallback is supported over 3GPP access in E-UTRA connected to 5GCN only"),
    (3, "emergency services fallback is supported over 3GPP access in NR and in E-UTRA connected to 5GCN")] ++
  smFlags "9.11.3.5" "9.11.3.5" [("5G-UP CIoT", "the network supports user plane CIoT 5GS optimization"),
    ("5G-IPHC-CP CIoT", "the network supports IP header compression for control plane CIoT 5GS optimization"), ("N3 data", "the network lacks N3 data transfer"),
    ("5G-CP CIoT", "the network supports control plane CIoT 5GS optimization"), ("MCSI", "access identity 2 is valid"),
    ("EMCN3", "the network supports emergency services over non-3GPP access")] ++
  smValues "9.11.3.5" "9.11.3.5" "RestrictEC" [(0, "neither CE mode A nor CE mode B is restricted"), (1, "CE modes A and B are both restricted"),
    (2, "CE mode B alone is restricted")] (.known (fact "in WB-N1 mode")) ++
  smValues "9.11.3.5" "9.11.3.5" "RestrictEC" [(0, "the use of enhanced coverage is not restricted"),
    (1, "the use of enhanced coverage is restricted")] (.known (fact "in NB-N1 mode")) ++
  smFlags "9.11.3.5" "9.11.3.5" [("UN-PER", "the network supports the unavailability period"), ("PR", "the network supports paging restriction"),
    ("RPR", "the network supports rejecting a paging request"), ("PIV", "the network supports the paging indication for voice services"),
    ("NCR", "the network supports the release of the N1 NAS signalling connection"),
    ("5G-EHC-CP CIoT", "the network supports Ethernet header compression for control plane CIoT 5GS optimization"), ("ATS-IND", "the network supports ATSSS"),
    ("5G-LCS", "location services through the 5GC are supported")] ++
  smFlags "9.11.3.5" "9.11.3.5" [("EF5L", "the network supports the ExtendedFacility IE for 5G LCS"),
    ("MLCSUP", "the network supports several LCS secured user plane connections"), ("RSLP", "the network supports ranging and sidelink positioning"),
    ("SUPL", "the network supports user plane positioning by SUPL"), ("LCS-UPP", "the network supports user plane positioning by LCS-UPP"),
    ("NAPS", "the network supports non-3GPP access path switching")] ++
  smValues "9.11.3.6" "9.11.3.6" "5GS registration result value" [(1, "the registration result is for 3GPP access"),
    (2, "the registration result is for non-3GPP access"), (3, "the registration result is for both accesses")] ++
  smFlags "9.11.3.6" "9.11.3.6" [("SMS allowed", "SMS over NAS is allowed"),
    ("NSSAA Performed", "a slice-specific authentication and authorization is to be performed"),
    ("Emergency registered", "the UE is registered for emergency services"),
    ("Disaster roaming registration result value", "the request for disaster roaming is accepted as a registration that is not for disaster roaming")]
def mmFirstMeanings4 : List SmMeaning :=
  smFlags "9.11.3.7" "9.11.3.7" [("FOR", "a follow-on request is pending")] ++
  smValues "9.11.3.7" "9.11.3.7" "5GS registration type value" [(1, "the registration is an initial registration"),
    (2, "the registration is a mobility registration updating"), (3, "the registration is a periodic registration updating"),
    (4, "the registration is an emergency registration"), (5, "the registration is an SNPN onboarding registration"),
    (6, "the registration is a disaster roaming mobility registration updating"), (7, "the registration is a disaster roaming initial registration")] ++
  smWhole "9.11.3.8" "9.11.3.8" "the MCC is coded as E.212 annex A says" ++
  smWhole "9.11.3.8" "9.11.3.8" "the TAC is in binary, highest bit first" ++
  smValues "9.11.3.9" "partial TAI list" "Type of list" [(0, "the list holds TACs of one PLMN or SNPN that do not follow each other"),
    (1, "the list holds TACs of one PLMN or SNPN that follow each other"), (2, "the list holds TAIs of different PLMNs")] ++
  smIf "9.11.3.9" "partial TAI list" (.is "Type of list" 1) "each other TAC of the list is the one before plus 1" ++
  smWhole "9.11.3.9" "partial TAI list" "the number of elements is the value of its field plus 1" ++
  smWhole "9.11.3.9" "partial TAI list" "the MCC is coded as E.212 annex A says" ++
  smFlags "9.11.3.9A" "9.11.3.9A" [("SMS requested", "the UE supports SMS over NAS"), ("NG-RAN-RCU", "the UE needs a radio capability update")] ++
  smValues "9.11.3.9A" "9.11.3.9A" "5GS-PNB-CIoT" [(0, "the UE says nothing of its preferred 5GS CIoT behaviour"),
    (1, "the UE prefers control plane CIoT 5GS optimization"), (2, "the UE prefers user plane CIoT 5GS optimization")] ++
  smValues "9.11.3.9A" "9.11.3.9A" "EPS-PNB-CIoT" [(0, "the UE says nothing of its preferred EPS CIoT behaviour"),
    (1, "the UE prefers control plane CIoT EPS optimization"), (2, "the UE prefers user plane CIoT EPS optimization")] ++
  smWhole "9.11.3.10" "9.11.3.10" "the contents give the security features defined for 5GS, as in 33.501" ++
  smFlags "9.11.3.12" "9.11.3.12" [("RINMR", "the initial NAS message is to be sent again"), ("HDP", "a KAMF derivation is required")] ++
  smFlags "9.11.3.12A" "9.11.3.12A" [("CipherKey", "the UE asks for the keys of ciphered broadcast assistance data")]
def mmFirstMeanings5 : List SmMeaning :=
  smFlags "9.11.3.13" "9.11.3.13" [("PSI(1)", "the UE allows the user plane of PDU session 1 to come back over 3GPP access"),
    ("PSI(2)", "the UE allows the user plane of PDU session 2 to come back over 3GPP access"),
    ("PSI(3)", "the UE allows the user plane of PDU session 3 to come back over 3GPP access"),
    ("PSI(4)", "the UE allows the user plane of PDU session 4 to come back over 3GPP access"),
    ("PSI(5)", "the UE allows the user plane of PDU session 5 to come back over 3GPP access"),
    ("PSI(6)", "the UE allows the user plane of PDU session 6 to come back over 3GPP access"),
    ("PSI(7)", "the UE allows the user plane of PDU session 7 to come back over 3GPP access"),
    ("PSI(8)", "the UE allows the user plane of PDU session 8 to come back over 3GPP access"),
    ("PSI(9)", "the UE allows the user plane of PDU session 9 to come back over 3GPP access"),
    ("PSI(10)", "the UE allows the user plane of PDU session 10 to come back over 3GPP access"),
    ("PSI(11)", "the UE allows the user plane of PDU session 11 to come back over 3GPP access"),
    ("PSI(12)", "the UE allows the user plane of PDU session 12 to come back over 3GPP access"),
    ("PSI(13)", "the UE allows the user plane of PDU session 13 to come back over 3GPP access"),
    ("PSI(14)", "the UE allows the user plane of PDU session 14 to come back over 3GPP access"),
    ("PSI(15)", "the UE allows the user plane of PDU session 15 to come back over 3GPP access")] ++
  smWhole "9.11.3.14" "9.11.3.14" "it is coded as 10.5.3.2.2 of 24.008" ++
  smWhole "9.11.3.15" "9.11.3.15" "it is coded as 10.5.3.1.1 of 24.008" ++
  smWhole "9.11.3.16" "9.11.3.16" "it is coded as 10.5.3.1 of 24.008" ++
  smWhole "9.11.3.17" "9.11.3.17" "it is coded as 9.9.3.4 of 24.301" ++
  smFlags "9.11.3.18" "9.11.3.18" [("RED", "a registration is requested"), ("ACK", "an acknowledgement is requested")]
def mmFirstMeanings : List SmMeaning := mmFirstMeanings1 ++ mmFirstMeanings2 ++ mmFirstMeanings3 ++ mmFirstMeanings4 ++ mmFirstMeanings5

/-- What the values of an element of 24.501 9.11.3.1 to 9.11.3.18 stand for is so when a node writes it: a flag says what it names, a value what its table gives it, an
identifier what follows it, and a field that another specification codes is coded as that one says. A value that says the contrary makes the fact not so. -/
abbrev mmFirstMeanWhatTheTextSays : Rule (MmMeant mmFirstMeanings) where
  sources := [⟨"24.501", "9.11.3.1"⟩, ⟨"24.501", "9.11.3.2"⟩, ⟨"24.501", "9.11.3.2A"⟩, ⟨"24.501", "9.11.3.3"⟩, ⟨"24.501", "9.11.3.4"⟩, ⟨"24.501", "9.11.3.5"⟩, ⟨"24.501", "9.11.3.6"⟩, ⟨"24.501", "9.11.3.7"⟩, ⟨"24.501", "9.11.3.8"⟩, ⟨"24.501", "9.11.3.9"⟩, ⟨"24.501", "9.11.3.9A"⟩, ⟨"24.501", "9.11.3.10"⟩, ⟨"24.501", "9.11.3.12"⟩, ⟨"24.501", "9.11.3.12A"⟩, ⟨"24.501", "9.11.3.13"⟩, ⟨"24.501", "9.11.3.14"⟩, ⟨"24.501", "9.11.3.15"⟩, ⟨"24.501", "9.11.3.16"⟩, ⟨"24.501", "9.11.3.17"⟩, ⟨"24.501", "9.11.3.18"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.meaning ∈ mmFirstMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"9.11.3.10", "9.11.3.10", .yes, "the contents give the security features defined for 5GS, as in 33.501", true⟩, true⟩
  broken := ⟨⟨"9.11.3.10", "9.11.3.10", .yes, "the contents give the security features defined for 5GS, as in 33.501", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstMeanWhatTheTextSays.watch : Watch mmFirstMeanWhatTheTextSays where read := mmMeantBy mmFirstMeanings

def mmFirstUnusedValues : List SmUnusedValue := [
  ⟨"9.11.3.2", "Cause value", [0, 1, 2, 4, 8, 14, 16, 17, 18, 19, 25, 29, 30, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 68, 70, 83, 84, 85, 86, 87, 88, 89, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255], 111, none⟩,
  ⟨"9.11.3.2A", "DRX value", [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], 0, none⟩,
  ⟨"9.11.3.3", "Type of identity", [0], 1, some true⟩,
  ⟨"9.11.3.4", "SUPI format or bits 5 to 7", [4, 5, 6, 7], 0, none⟩,
  ⟨"9.11.3.6", "5GS registration result value", [0, 4, 5, 6], 1, some true⟩,
  ⟨"9.11.3.7", "5GS registration type value", [0], 1, some false⟩,
  ⟨"9.11.3.9", "Number of elements", [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], 15, some true⟩]

/-- A receiver takes a value that the text leaves unused in an element of 24.501 9.11.3.1 to 9.11.3.18 as the text says. 9.11.3.2: Cause value, an unused value taken by
any receiver as 111; 9.11.3.2A: DRX value, an unused value taken by any receiver as 0; 9.11.3.3: Type of identity, an unused value taken by the UE as 1; 9.11.3.4: SUPI
format or bits 5 to 7, an unused value taken by any receiver as 0; 9.11.3.6: 5GS registration result value, an unused value taken by the UE as 1; 9.11.3.7: 5GS
registration type value, an unused value taken by the network as 1; 9.11.3.9: Number of elements, an unused value taken by the UE as 15. -/
abbrev mmFirstUnusedValuesAreTakenAsTold : Rule (MmTaken mmFirstUnusedValues) where
  sources := [⟨"24.501", "9.11.3.2"⟩, ⟨"24.501", "9.11.3.2A"⟩, ⟨"24.501", "9.11.3.3"⟩, ⟨"24.501", "9.11.3.4"⟩, ⟨"24.501", "9.11.3.6"⟩, ⟨"24.501", "9.11.3.7"⟩, ⟨"24.501", "9.11.3.9"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.unused.isSome = true
  demands x := x.unused.map (·.taken) = some x.taken
  respected := ⟨true, "9.11.3.2", "Cause value", 0, 111⟩
  broken := ⟨true, "9.11.3.2", "Cause value", 0, 112⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstUnusedValuesAreTakenAsTold.watch : Watch mmFirstUnusedValuesAreTakenAsTold where read := mmTakenBy mmFirstUnusedValues

def mmFirstNodesDeedRows : List SmDeedRow := [
  ("keeps the MCC and MNC of the TAI that it writes as deleted", "deletion of a TAI", true)]

/-- A node does with the elements of 24.501 9.11.3.1 to 9.11.3.18 what their clauses say. 9.11.3.8: keeps the MCC and MNC of the TAI that it writes as deleted (deletion
of a TAI). -/
abbrev mmFirstNodesTreatThemAsTold : Rule (SmTreated (smDeedsOf mmFirstNodesDeedRows)) where
  sources := [⟨"24.501", "9.11.3.8"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (x.wanted mmFirstNodesDeedRows).isSome = true
  demands x := x.wanted mmFirstNodesDeedRows = some x.done
  respected := ⟨true, "keeps the MCC and MNC of the TAI that it writes as deleted", "deletion of a TAI", true⟩
  broken := ⟨true, "keeps the MCC and MNC of the TAI that it writes as deleted", "deletion of a TAI", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstNodesTreatThemAsTold.watch : Watch mmFirstNodesTreatThemAsTold where read := mmTreatedBy none (smDeedsOf mmFirstNodesDeedRows)

def mmFirstNetworkMayDeedRows : List SmDeedRow := [
  ("writes only two digits of the MNC in a TAI sent over the radio", "PCS 1900 in North America", true)]

/-- The network may do with the elements of 24.501 9.11.3.1 to 9.11.3.18 what their clauses say. 9.11.3.8: writes only two digits of the MNC in a TAI sent over the
radio (PCS 1900 in North America). -/
abbrev mmFirstNetworkMayTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmFirstNetworkMayDeedRows)) where
  sources := [⟨"24.501", "9.11.3.8"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.byUe = false ∧ (x.wanted mmFirstNetworkMayDeedRows).isSome = true
  demands x := x.wanted mmFirstNetworkMayDeedRows = some x.done
  respected := ⟨false, "writes only two digits of the MNC in a TAI sent over the radio", "PCS 1900 in North America", true⟩
  broken := ⟨false, "writes only two digits of the MNC in a TAI sent over the radio", "PCS 1900 in North America", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstNetworkMayTreatsThemAsTold.watch : Watch mmFirstNetworkMayTreatsThemAsTold where read := mmTreatedBy (some false) (smDeedsOf mmFirstNetworkMayDeedRows)

def mmFirstNetworkDeedRows : List SmDeedRow := [
  ("ignores the RSLPVU and RSLPPU bits", "both bits 0 in a 5GMM capability", true),
  ("treats the TAI as deleted", "MCC received with a digit above 9", true),
  ("treats the TAI as deleted", "MNC received with a digit out of range", true),
  ("treats the TAI as deleted", "three-digit MNC received by a network that uses only two", true),
  ("puts in the list a PLMN that is not in the list of equivalent PLMNs", "list of TAIs of different PLMNs", false)]

/-- The network does with the elements of 24.501 9.11.3.1 to 9.11.3.18 what their clauses say. 9.11.3.1: ignores the RSLPVU and RSLPPU bits (both bits 0 in a 5GMM
capability); 9.11.3.8: treats the TAI as deleted (MCC received with a digit above 9), treats the TAI as deleted (MNC received with a digit out of range), treats the TAI
as deleted (three-digit MNC received by a network that uses only two); 9.11.3.9: never puts in the list a PLMN that is not in the list of equivalent PLMNs (list of TAIs
of different PLMNs). -/
abbrev mmFirstNetworkTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmFirstNetworkDeedRows)) where
  sources := [⟨"24.501", "9.11.3.1"⟩, ⟨"24.501", "9.11.3.8"⟩, ⟨"24.501", "9.11.3.9"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.byUe = false ∧ (x.wanted mmFirstNetworkDeedRows).isSome = true
  demands x := x.wanted mmFirstNetworkDeedRows = some x.done
  respected := ⟨false, "ignores the RSLPVU and RSLPPU bits", "both bits 0 in a 5GMM capability", true⟩
  broken := ⟨false, "ignores the RSLPVU and RSLPPU bits", "both bits 0 in a 5GMM capability", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstNetworkTreatsThemAsTold.watch : Watch mmFirstNetworkTreatsThemAsTold where read := mmTreatedBy (some false) (smDeedsOf mmFirstNetworkDeedRows)

def mmFirstUeDeedRows : List SmDeedRow := [
  ("takes octets 4, 5 and 6 of the 5GS network feature support as all zero", "contents of one octet received", true),
  ("takes octets 5 and 6 of the 5GS network feature support as all zero", "contents of two octets received", true),
  ("takes octets 6 of the 5GS network feature support as all zero", "contents of three octets received", true),
  ("uses bits 1 and 3 to 7 of octet 3 of the 5GS network feature support", "registration procedure over non-3GPP access", false),
  ("uses bit 2 of octet 3 and bit 1 of octet 4 of the 5GS network feature support", "registration procedure over 3GPP access", false),
  ("ignores the bits of the 5GS registration result other than the emergency registered bit", "received in a CONFIGURATION UPDATE COMMAND", true),
  ("transmits the stored digits in full hexadecimal", "stored MNC with digit 1 or 2 above 9, or digit 3 neither decimal nor F", true),
  ("recognises the TAI as deleted", "TAC of all zeros on a USIM just inserted", true),
  ("accepts the TAI", "MNC of two digits where regulation mandates three", true),
  ("stores the complete tracking area identity list", "16 TAIs at most in it", true),
  ("stores the first 16 TAIs of the list", "more than 16 TAIs in it", true),
  ("uses what follows the first 16 TAIs of the list", "more than 16 TAIs in it", false),
  ("uses the length and the contents of the ABBA as the network sent them", "two octets of zeros received", true),
  ("uses the length and the contents of the ABBA as the network sent them", "longer contents, or other than zeros, received", true)]

/-- A UE does with the elements of 24.501 9.11.3.1 to 9.11.3.18 what their clauses say. 9.11.3.5: takes octets 4, 5 and 6 of the 5GS network feature support as all zero
(contents of one octet received), takes octets 5 and 6 of the 5GS network feature support as all zero (contents of two octets received), takes octets 6 of the 5GS
network feature support as all zero (contents of three octets received), never uses bits 1 and 3 to 7 of octet 3 of the 5GS network feature support (registration
procedure over non-3GPP access), never uses bit 2 of octet 3 and bit 1 of octet 4 of the 5GS network feature support (registration procedure over 3GPP access);
9.11.3.6: ignores the bits of the 5GS registration result other than the emergency registered bit (received in a CONFIGURATION UPDATE COMMAND); 9.11.3.8: transmits the
stored digits in full hexadecimal (stored MNC with digit 1 or 2 above 9, or digit 3 neither decimal nor F), recognises the TAI as deleted (TAC of all zeros on a USIM
just inserted), accepts the TAI (MNC of two digits where regulation mandates three); 9.11.3.9: stores the complete tracking area identity list (16 TAIs at most in it),
stores the first 16 TAIs of the list (more than 16 TAIs in it), never uses what follows the first 16 TAIs of the list (more than 16 TAIs in it); 9.11.3.10: uses the
length and the contents of the ABBA as the network sent them (two octets of zeros received), uses the length and the contents of the ABBA as the network sent them
(longer contents, or other than zeros, received). -/
abbrev mmFirstUeTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmFirstUeDeedRows)) where
  sources := [⟨"24.501", "9.11.3.5"⟩, ⟨"24.501", "9.11.3.6"⟩, ⟨"24.501", "9.11.3.8"⟩, ⟨"24.501", "9.11.3.9"⟩, ⟨"24.501", "9.11.3.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmFirstUeDeedRows).isSome = true
  demands x := x.wanted mmFirstUeDeedRows = some x.done
  respected := ⟨true, "takes octets 4, 5 and 6 of the 5GS network feature support as all zero", "contents of one octet received", true⟩
  broken := ⟨true, "takes octets 4, 5 and 6 of the 5GS network feature support as all zero", "contents of one octet received", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstUeTreatsThemAsTold.watch : Watch mmFirstUeTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmFirstUeDeedRows)

def mmFirstUeShouldDeedRows : List SmDeedRow := [
  ("transmits the stored digits in full hexadecimal", "stored MCC with a digit above 9", true)]

/-- A UE should do with the elements of 24.501 9.11.3.1 to 9.11.3.18 what their clauses say. 9.11.3.8: transmits the stored digits in full hexadecimal (stored MCC with
a digit above 9). -/
abbrev mmFirstUeShouldTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmFirstUeShouldDeedRows)) where
  sources := [⟨"24.501", "9.11.3.8"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmFirstUeShouldDeedRows).isSome = true
  demands x := x.wanted mmFirstUeShouldDeedRows = some x.done
  respected := ⟨true, "transmits the stored digits in full hexadecimal", "stored MCC with a digit above 9", true⟩
  broken := ⟨true, "transmits the stored digits in full hexadecimal", "stored MCC with a digit above 9", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFirstUeShouldTreatsThemAsTold.watch : Watch mmFirstUeShouldTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmFirstUeShouldDeedRows)

end FiveG.Nas
