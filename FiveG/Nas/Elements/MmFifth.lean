import FiveG.Nas.Elements.MmFigures

/-! The elements of 24.501 9.11.3.87 to 9.11.3.112: how a node writes them, what their values mean, as what a receiver takes a value that is not used, and what a node does with them,
as tables read by one rule each. The figures and the lengths are in `MmFigures.lean`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

def mmFifthFigureClauses : List String := [
  "9.11.3.87", "9.11.3.88", "9.11.3.89", "9.11.3.90", "9.11.3.91", "9.11.3.92", "9.11.3.93", "9.11.3.94", "9.11.3.95", "9.11.3.96", "9.11.3.97", "9.11.3.98",
  "9.11.3.99", "9.11.3.100", "9.11.3.101", "9.11.3.102", "9.11.3.103", "9.11.3.104", "9.11.3.105", "9.11.3.106", "9.11.3.107", "9.11.3.108", "9.11.3.109",
  "9.11.3.111", "9.11.3.112"]
/-- An element of 24.501 9.11.3.87 to 9.11.3.112 follows its figure to its last octet: each field in its place, a field that a flag, a type or a length announces there
and no other, each list as long as its number or its length says, and each entry as long as its own length says. -/
abbrev mmFifthFollowTheirFigure : Rule (MmWritten mmFifthTable) where
  sources := [⟨"24.501", "9.11.3.87"⟩, ⟨"24.501", "9.11.3.88"⟩, ⟨"24.501", "9.11.3.89"⟩, ⟨"24.501", "9.11.3.90"⟩, ⟨"24.501", "9.11.3.91"⟩, ⟨"24.501", "9.11.3.92"⟩, ⟨"24.501", "9.11.3.93"⟩, ⟨"24.501", "9.11.3.94"⟩, ⟨"24.501", "9.11.3.95"⟩, ⟨"24.501", "9.11.3.96"⟩, ⟨"24.501", "9.11.3.97"⟩, ⟨"24.501", "9.11.3.98"⟩, ⟨"24.501", "9.11.3.99"⟩, ⟨"24.501", "9.11.3.100"⟩, ⟨"24.501", "9.11.3.101"⟩, ⟨"24.501", "9.11.3.102"⟩, ⟨"24.501", "9.11.3.103"⟩, ⟨"24.501", "9.11.3.104"⟩, ⟨"24.501", "9.11.3.105"⟩, ⟨"24.501", "9.11.3.106"⟩, ⟨"24.501", "9.11.3.107"⟩, ⟨"24.501", "9.11.3.108"⟩, ⟨"24.501", "9.11.3.109"⟩, ⟨"24.501", "9.11.3.111"⟩, ⟨"24.501", "9.11.3.112"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := mmFifthFigureClauses.contains x.seen.clause = true
  demands x := x.follows = true
  respected := ⟨{ byUe := false, clause := "9.11.3.99", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.99", content := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthFollowTheirFigure.watch : Watch mmFifthFollowTheirFigure where read := mmWrittenOf mmFifthTable

/-- The value part of an element of 24.501 9.11.3.87 to 9.11.3.112 is no shorter and no longer than its clause allows, without the IEI and the length octets. -/
abbrev mmFifthLengthsAreInRange : Rule (MmWritten mmFifthTable) where
  sources := [⟨"24.501", "9.11.3.87"⟩, ⟨"24.501", "9.11.3.88"⟩, ⟨"24.501", "9.11.3.89"⟩, ⟨"24.501", "9.11.3.90"⟩, ⟨"24.501", "9.11.3.91"⟩, ⟨"24.501", "9.11.3.92"⟩, ⟨"24.501", "9.11.3.93"⟩, ⟨"24.501", "9.11.3.94"⟩, ⟨"24.501", "9.11.3.95"⟩, ⟨"24.501", "9.11.3.96"⟩, ⟨"24.501", "9.11.3.97"⟩, ⟨"24.501", "9.11.3.98"⟩, ⟨"24.501", "9.11.3.99"⟩, ⟨"24.501", "9.11.3.100"⟩, ⟨"24.501", "9.11.3.101"⟩, ⟨"24.501", "9.11.3.102"⟩, ⟨"24.501", "9.11.3.103"⟩, ⟨"24.501", "9.11.3.104"⟩, ⟨"24.501", "9.11.3.105"⟩, ⟨"24.501", "9.11.3.106"⟩, ⟨"24.501", "9.11.3.107"⟩, ⟨"24.501", "9.11.3.108"⟩, ⟨"24.501", "9.11.3.109"⟩, ⟨"24.501", "9.11.3.111"⟩, ⟨"24.501", "9.11.3.112"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.bounds.isSome = true
  demands x := ∀ b ∈ x.bounds, b.1 ≤ x.seen.content.length ∧ x.seen.content.length ≤ b.2
  respected := ⟨{ byUe := false, clause := "9.11.3.99", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.99", content := [1, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthLengthsAreInRange.watch : Watch mmFifthLengthsAreInRange where read := mmWrittenOf mmFifthTable

/-- Every spare bit and every spare octet of an element of 24.501 9.11.3.87 to 9.11.3.112 that follows its figure is 0, in the element and in each entry inside it. -/
abbrev mmFifthSpareBitsAreZero : Rule (MmWritten mmFifthTable) where
  sources := [⟨"24.501", "9.11.3.89"⟩, ⟨"24.501", "9.11.3.91"⟩, ⟨"24.501", "9.11.3.94"⟩, ⟨"24.501", "9.11.3.95"⟩, ⟨"24.501", "9.11.3.99"⟩, ⟨"24.501", "9.11.3.100"⟩, ⟨"24.501", "9.11.3.101"⟩, ⟨"24.501", "9.11.3.102"⟩, ⟨"24.501", "9.11.3.104"⟩, ⟨"24.501", "9.11.3.105"⟩, ⟨"24.501", "9.11.3.106"⟩, ⟨"24.501", "9.11.3.107"⟩, ⟨"24.501", "9.11.3.109"⟩, ⟨"24.501", "9.11.3.112"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.follows = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := ⟨{ byUe := false, clause := "9.11.3.99", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.99", content := [3] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthSpareBitsAreZero.watch : Watch mmFifthSpareBitsAreZero where read := mmWrittenOf mmFifthTable

def mmFifthRows : List SmValueRow := [
  { clause := "9.11.3.87", figure := "9.11.3.87", holds := (.count "NSAG identifier" 1 32) },
  { clause := "9.11.3.87", figure := "9.11.3.87", holds := (.count "Tracking area list of the NSAG" 0 4) },
  { clause := "9.11.3.87", figure := "NSAG contents", holds := (.atLeast "S-NSSAI list of NSAG" 1) },
  { clause := "9.11.3.87", figure := "S-NSSAI of an NSAG", holds := (.among "Length of the S-NSSAI" [1, 4]) },
  { clause := "9.11.3.88", figure := "9.11.3.88", holds := (.not (.is "ProSe relay transaction identity value" 255)) },
  { clause := "9.11.3.92", figure := "SNPN of a list", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.92", figure := "SNPN of a list", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.93", figure := "9.11.3.93", holds := (.among "N3IWF identifier type" [1, 2, 3, 4]) },
  { clause := "9.11.3.94", figure := "9.11.3.94", given := (.present "SSID"), holds := (.atMost "SSID" 32) },
  { clause := "9.11.3.96", figure := "9.11.3.96", holds := (.count "Length of DNN value" 0 8) },
  { clause := "9.11.3.97", figure := "9.11.3.97", holds := (.count "S-NSSAI to be replaced" 0 8) },
  { clause := "9.11.3.97", figure := "alternative NSSAI entry", holds := (.all [(.among "S-NSSAI to be replaced" [1, 2, 4, 5, 8]), (.among "Alternative S-NSSAI" [1, 2, 4, 5, 8])]) },
  { clause := "9.11.3.100", figure := "9.11.3.100", holds := (.count "Location validity contents" 1 16) },
  { clause := "9.11.3.100", figure := "location validity contents", holds := (.all [(.atLeast "Number of NR CGIs" 1), (.atMost "Number of NR CGIs" 300)]) },
  { clause := "9.11.3.100", figure := "NR CGI", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.100", figure := "NR CGI", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.101", figure := "9.11.3.101", holds := (.count "Time validity contents" 1 16) },
  { clause := "9.11.3.101", figure := "time validity contents", holds := (.atLeast "Time windows" 1) },
  { clause := "9.11.3.101", figure := "time window contents", holds := (.atMost "Recurrence pattern" 9) },
  { clause := "9.11.3.103", figure := "9.11.3.103", holds := (.count "Length of S-NSSAI contents" 0 7) },
  { clause := "9.11.3.103", figure := "9.11.3.103", given := (.known (fact "without S-NSSAIs for a part of the registration area only")), holds := (.is "length of the value part" 0) },
  { clause := "9.11.3.108", figure := "9.11.3.108", holds := (.count "On-demand contents" 1 16) },
  { clause := "9.11.3.111", figure := "9.11.3.111", given := (.present "Type of information"), holds := (.atMost "Type of information" 1) },
  { clause := "9.11.3.111", figure := "9.11.3.111", given := (.all [(.present "Type of information"), (.is "Type of information" 0)]), holds := (.not (.is "LP-WUSPS paging subgroup ID or probability" 31)) }]

/-- A node writes the elements of 24.501 9.11.3.87 to 9.11.3.112 with the values that their clauses demand. 9.11.3.87: from 1 to 32 NSAG entries, 4 entries with a TAI
list at most, one S-NSSAI at least in the list of an NSAG, an S-NSSAI without mapped SST or SD; 9.11.3.88: no reserved identity 255; 9.11.3.92: decimal digits in MCC
and MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits; 9.11.3.93: no reserved N3IWF identifier type; 9.11.3.94: an SSID of 32
octets at most; 9.11.3.96: 8 LADNs at most; 9.11.3.97: 8 entries at most, two S-NSSAIs of a length that 9.11.2.8 defines; 9.11.3.100: from 1 to 16 S-NSSAIs, from 1 to
300 NR CGIs for an S-NSSAI, decimal digits in MCC and MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits; 9.11.3.101: from 1 to
16 S-NSSAIs, one time window at least for an S-NSSAI, no reserved recurrence pattern; 9.11.3.103: 7 S-NSSAIs at most, a length of 0 when no S-NSSAI goes with a part of
the registration area only; 9.11.3.108: from 1 to 16 on-demand S-NSSAIs; 9.11.3.111: no reserved type of information, no reserved LP-WUSPS paging subgroup ID 31. -/
abbrev mmFifthValuesAsDemanded : Rule (SmChecked mmFifthRows) where
  sources := [⟨"24.501", "9.11.3.87"⟩, ⟨"24.501", "9.11.3.88"⟩, ⟨"24.501", "9.11.3.92"⟩, ⟨"24.501", "9.11.3.93"⟩, ⟨"24.501", "9.11.3.94"⟩, ⟨"24.501", "9.11.3.96"⟩, ⟨"24.501", "9.11.3.97"⟩, ⟨"24.501", "9.11.3.100"⟩, ⟨"24.501", "9.11.3.101"⟩, ⟨"24.501", "9.11.3.103"⟩, ⟨"24.501", "9.11.3.108"⟩, ⟨"24.501", "9.11.3.111"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ mmFifthRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.3.88", content := [] }, ⟨"9.11.3.88", [⟨"ProSe relay transaction identity value", 1, []⟩], []⟩,
    { clause := "9.11.3.88", figure := "9.11.3.88", holds := (.not (.is "ProSe relay transaction identity value" 255)) }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.88", content := [] }, ⟨"9.11.3.88", [⟨"ProSe relay transaction identity value", 255, []⟩], []⟩,
    { clause := "9.11.3.88", figure := "9.11.3.88", holds := (.not (.is "ProSe relay transaction identity value" 255)) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthValuesAsDemanded.watch : Watch mmFifthValuesAsDemanded where read := mmCheckedBy mmFifthRows

def mmFifthMeanings1 : List SmMeaning :=
  smWhole "9.11.3.87" "NSAG contents" "the lower the NSAG priority, the higher the priority of the NSAG, from 0 to 255" ++
  smWhole "9.11.3.87" "S-NSSAI of an NSAG" "each S-NSSAI is the length and value part of an element of 9.11.2.8" ++
  smIf "9.11.3.87" "NSAG contents" (.present "Tracking area list of the NSAG") "the TAI list is the length and value part of an element of 9.11.3.9" ++
  smIf "9.11.3.88" "9.11.3.88" (.is "ProSe relay transaction identity value" 0) "no ProSe relay transaction identity is assigned" ++
  smIf "9.11.3.88" "9.11.3.88" (.all [(.atLeast "ProSe relay transaction identity value" 1),
    (.atMost "ProSe relay transaction identity value" 254)]) "the value identifies an authentication and key agreement procedure for a 5G ProSe relay" ++
  smValues "9.11.3.89" "9.11.3.89" "UIT" [(0, "the UE ID is a SUCI, coded as a 5GS mobile identity from its length octets on"),
    (1, "the UE ID is a CP-PRUK ID of 33.503")] ++
  smWhole "9.11.3.89" "9.11.3.89" "the relay service code and Nonce_1 are those of 24.554" ++
  smWhole "9.11.3.90" "9.11.3.90" "the key and the CP-PRUK ID are those of 33.503, and Nonce_2 that of 24.554" ++
  smFlags "9.11.3.91" "9.11.3.91" [("MPSI", "access identity 1 is valid"), ("MCSI", "access identity 2 is valid")] ++
  smWhole "9.11.3.92" "SNPN of a list" "the NID is coded as octets 3 to 8 of the NID element of 24.502 9.2.7" ++
  smWhole "9.11.3.92" "SNPN of a list" "the MCC is coded as E.212 annex A says" ++
  smValues "9.11.3.93" "9.11.3.93" "N3IWF identifier type" [(1, "the N3IWF is given by an IPv4 address"), (2, "the N3IWF is given by an IPv6 address"),
    (3, "the N3IWF is given by an IPv4 address then an IPv6 address"), (4, "the N3IWF is given by an FQDN, encoded as 23.003 says")] ++
  smFlags "9.11.3.94" "9.11.3.94" [("TNGF ID ind", "a TNGF ID is included"), ("SSID ind", "an SSID is included")] ++
  smFlags "9.11.3.95" "9.11.3.95" [("RecReq", "the UE is asked to reconnect when it learns that the RAN timing synchronization status changed")]
def mmFifthMeanings2 : List SmMeaning :=
  smWhole "9.11.3.96" "extended LADN" "the DNN is the value part of an element of 9.11.2.1B, the S-NSSAI the length and value part of one of 9.11.2.8, the tracking areas those of one of 9.11.3.9" ++
  smWhole "9.11.3.97" "alternative NSSAI entry" "each of the two S-NSSAIs is the length and value part of an element of 9.11.2.8" ++
  smWhole "9.11.3.98" "type 6 IE" "each type 6 IE is coded with its IEI, its length on two octets and its value, as its clause of 9.11 says, and its IEI may take any value" ++
  smFlags "9.11.3.99" "9.11.3.99" [("NAPS", "non-3GPP access path switching is supported")] ++
  smWhole "9.11.3.100" "NR CGI" "the MCC is coded as E.212 annex A says" ++
  smWhole "9.11.3.100" "location validity contents" "the S-NSSAI is the length and value part of an element of 9.11.2.8" ++
  smWhole "9.11.3.100" "NR CGI" "the NR Cell ID is the one of 38.413 9.3.1.7, its highest bit first" ++
  smWhole "9.11.3.101" "time validity contents" "the S-NSSAI is the length and value part of an element of 9.11.2.8" ++
  smWhole "9.11.3.101" "time window contents" "the times are 64-bit NTP timestamps of RFC 5905 that count seconds from the start of 1970 in UTC" ++
  smValues "9.11.3.101" "time window contents" "Recurrence pattern" [(0, "the window comes back every day"), (1, "the window comes back every weekday"),
    (2, "the window comes back every week"), (3, "the window comes back every 2 weeks"), (4, "the window comes back every month on the same date"),
    (5, "the window comes back every month on the same weekday"), (6, "the window comes back every quarter on the same date"),
    (7, "the window comes back every quarter on the same weekday"), (8, "the window comes back every 6 months on the same date"),
    (9, "the window comes back every 6 months on the same weekday")] (.present "Recurrence pattern") ++
  smIf "9.11.3.101" "time window contents" (.all [(.present "Recurrence pattern"), (.not (.present "Recurrence end time"))]) "the window comes back without end" ++
  smFlags "9.11.3.102" "9.11.3.102" [("NSONR", "path switching while the old non-3GPP resources stay in use is requested")] ++
  smWhole "9.11.3.103" "partial NSSAI entry" "the S-NSSAI is the length and value part of an element of 9.11.2.8, and the tracking areas those of one of 9.11.3.9" ++
  smFlags "9.11.3.104" "9.11.3.104" [("AUN3REG", "the registration of an AUN3 device is requested")]
def mmFifthMeanings3 : List SmMeaning :=
  smValues "9.11.3.105" "9.11.3.105" "MBSRAI" [(0, "nothing is said of the operation as MBSR"), (1, "the UE may not operate as MBSR and may operate as a UE"),
    (2, "the UE may operate as MBSR")] ++
  smValues "9.11.3.105" "9.11.3.105" "HPASE" [(0, "high priority access escapes service area restrictions, or the network has no such operator policy"),
    (1, "high priority access does not escape service area restrictions")] ++
  smFlags "9.11.3.106" "9.11.3.106" [("PRU", "the payload container is related to a PRU")] ++
  smValues "9.11.3.107" "9.11.3.107" "ASKT" [(0, "the key is the master session key of 33.501"), (1, "the key is the KWAGF key of 33.501")] ++
  smWhole "9.11.3.108" "on-demand contents" "the S-NSSAI is the length and value part of an element of 9.11.2.8" ++
  smIf "9.11.3.108" "on-demand contents" (.present "Slice deregistration inactivity timer") "the slice deregistration inactivity timer is coded as the value part of a time duration of 24.301 9.9.3.68" ++
  smValues "9.11.3.109" "9.11.3.109" "Sat-NR" [(0, "satellite NG-RAN is allowed in the PLMN"), (1, "satellite NG-RAN is not allowed in the PLMN")] ++
  smWhole "9.11.3.110" "9.11.3.110" "it is coded as 9.9.3.3A of 24.301" ++
  smValues "9.11.3.111" "9.11.3.111" "Type of information" [(0, "the information is an LP-WUSPS paging subgroup ID that the AMF assigned"),
    (1, "the information is a UE paging probability")] (.present "Type of information") ++
  smValues "9.11.3.111" "9.11.3.111" "LP-WUSPS paging subgroup ID or probability" [(0, "the LP-WUSPS paging subgroup is 0"),
    (1, "the LP-WUSPS paging subgroup is 1"), (2, "the LP-WUSPS paging subgroup is 2"), (3, "the LP-WUSPS paging subgroup is 3"),
    (4, "the LP-WUSPS paging subgroup is 4"), (5, "the LP-WUSPS paging subgroup is 5"), (6, "the LP-WUSPS paging subgroup is 6"),
    (7, "the LP-WUSPS paging subgroup is 7"), (8, "the LP-WUSPS paging subgroup is 8"), (9, "the LP-WUSPS paging subgroup is 9"),
    (10, "the LP-WUSPS paging subgroup is 10"), (11, "the LP-WUSPS paging subgroup is 11"), (12, "the LP-WUSPS paging subgroup is 12"),
    (13, "the LP-WUSPS paging subgroup is 13"), (14, "the LP-WUSPS paging subgroup is 14"), (15, "the LP-WUSPS paging subgroup is 15"),
    (16, "the LP-WUSPS paging subgroup is 16"), (17, "the LP-WUSPS paging subgroup is 17"), (18, "the LP-WUSPS paging subgroup is 18"),
    (19, "the LP-WUSPS paging subgroup is 19"), (20, "the LP-WUSPS paging subgroup is 20"), (21, "the LP-WUSPS paging subgroup is 21"),
    (22, "the LP-WUSPS paging subgroup is 22"), (23, "the LP-WUSPS paging subgroup is 23"), (24, "the LP-WUSPS paging subgroup is 24"),
    (25, "the LP-WUSPS paging subgroup is 25"), (26, "the LP-WUSPS paging subgroup is 26"), (27, "the LP-WUSPS paging subgroup is 27"),
    (28, "the LP-WUSPS paging subgroup is 28"), (29, "the LP-WUSPS paging subgroup is 29"),
    (30, "the LP-WUSPS paging subgroup is 30")] (.all [(.present "Type of information"), (.is "Type of information" 0)]) ++
  smValues "9.11.3.111" "9.11.3.111" "LP-WUSPS paging subgroup ID or probability" [(0, "the UE computes a paging probability of 0 %"),
    (1, "the UE computes a paging probability above 0 % and up to 5 %"), (2, "the UE computes a paging probability above 5 % and up to 10 %"),
    (3, "the UE computes a paging probability above 10 % and up to 15 %"), (4, "the UE computes a paging probability above 15 % and up to 20 %"),
    (5, "the UE computes a paging probability above 20 % and up to 25 %"), (6, "the UE computes a paging probability above 25 % and up to 30 %"),
    (7, "the UE computes a paging probability above 30 % and up to 35 %"), (8, "the UE computes a paging probability above 35 % and up to 40 %"),
    (9, "the UE computes a paging probability above 40 % and up to 45 %"), (10, "the UE computes a paging probability above 45 % and up to 50 %"),
    (11, "the UE computes a paging probability above 50 % and up to 55 %"), (12, "the UE computes a paging probability above 55 % and up to 60 %"),
    (13, "the UE computes a paging probability above 60 % and up to 65 %"), (14, "the UE computes a paging probability above 65 % and up to 70 %"),
    (15, "the UE computes a paging probability above 70 % and up to 75 %"), (16, "the UE computes a paging probability above 75 % and up to 80 %"),
    (17, "the UE computes a paging probability above 80 % and up to 85 %"), (18, "the UE computes a paging probability above 85 % and up to 90 %"),
    (19, "the UE computes a paging probability above 90 % and up to 95 %"),
    (20, "the UE computes a paging probability above 95 % and up to 100 %")] (.is "Type of information" 1) ++
  smValues "9.11.3.112" "9.11.3.112" "LWS" [(0, "LP-WUS is enabled"), (1, "LP-WUS is disabled")]
def mmFifthMeanings : List SmMeaning := mmFifthMeanings1 ++ mmFifthMeanings2 ++ mmFifthMeanings3

/-- What the values of an element of 24.501 9.11.3.87 to 9.11.3.112 stand for is so when a node writes it: a flag says what it names, a value what its table gives it,
an identifier what follows it, and a field that another specification codes is coded as that one says. A value that says the contrary makes the fact not so. -/
abbrev mmFifthMeanWhatTheTextSays : Rule (MmMeant mmFifthMeanings) where
  sources := [⟨"24.501", "9.11.3.87"⟩, ⟨"24.501", "9.11.3.88"⟩, ⟨"24.501", "9.11.3.89"⟩, ⟨"24.501", "9.11.3.90"⟩, ⟨"24.501", "9.11.3.91"⟩, ⟨"24.501", "9.11.3.92"⟩, ⟨"24.501", "9.11.3.93"⟩, ⟨"24.501", "9.11.3.94"⟩, ⟨"24.501", "9.11.3.95"⟩, ⟨"24.501", "9.11.3.96"⟩, ⟨"24.501", "9.11.3.97"⟩, ⟨"24.501", "9.11.3.98"⟩, ⟨"24.501", "9.11.3.99"⟩, ⟨"24.501", "9.11.3.100"⟩, ⟨"24.501", "9.11.3.101"⟩, ⟨"24.501", "9.11.3.102"⟩, ⟨"24.501", "9.11.3.103"⟩, ⟨"24.501", "9.11.3.104"⟩, ⟨"24.501", "9.11.3.105"⟩, ⟨"24.501", "9.11.3.106"⟩, ⟨"24.501", "9.11.3.107"⟩, ⟨"24.501", "9.11.3.108"⟩, ⟨"24.501", "9.11.3.109"⟩, ⟨"24.501", "9.11.3.110"⟩, ⟨"24.501", "9.11.3.111"⟩, ⟨"24.501", "9.11.3.112"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.meaning ∈ mmFifthMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"9.11.3.89", "9.11.3.89", .yes, "the relay service code and Nonce_1 are those of 24.554", true⟩, true⟩
  broken := ⟨⟨"9.11.3.89", "9.11.3.89", .yes, "the relay service code and Nonce_1 are those of 24.554", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthMeanWhatTheTextSays.watch : Watch mmFifthMeanWhatTheTextSays where read := mmMeantBy mmFifthMeanings

def mmFifthUnusedValues : List SmUnusedValue := [
  ⟨"9.11.3.107", "ASKT", [2, 3], 0, some true⟩]

/-- A receiver takes a value that the text leaves unused in an element of 24.501 9.11.3.87 to 9.11.3.112 as the text says. 9.11.3.107: ASKT, an unused value taken by
the UE as 0. -/
abbrev mmFifthUnusedValuesAreTakenAsTold : Rule (MmTaken mmFifthUnusedValues) where
  sources := [⟨"24.501", "9.11.3.107"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.unused.isSome = true
  demands x := x.unused.map (·.taken) = some x.taken
  respected := ⟨true, "9.11.3.107", "ASKT", 2, 0⟩
  broken := ⟨true, "9.11.3.107", "ASKT", 2, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthUnusedValuesAreTakenAsTold.watch : Watch mmFifthUnusedValuesAreTakenAsTold where read := mmTakenBy mmFifthUnusedValues

def mmFifthNodesDeedRows : List SmDeedRow := [
  ("takes the UE paging probability of an LP-WUSPS assistance information as above 95 % and up to 100 %", "value above 10100", true)]

/-- A node does with the elements of 24.501 9.11.3.87 to 9.11.3.112 what their clauses say. 9.11.3.111: takes the UE paging probability of an LP-WUSPS assistance
information as above 95 % and up to 100 % (value above 10100). -/
abbrev mmFifthNodesTreatThemAsTold : Rule (SmTreated (smDeedsOf mmFifthNodesDeedRows)) where
  sources := [⟨"24.501", "9.11.3.111"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (x.wanted mmFifthNodesDeedRows).isSome = true
  demands x := x.wanted mmFifthNodesDeedRows = some x.done
  respected := ⟨true, "takes the UE paging probability of an LP-WUSPS assistance information as above 95 % and up to 100 %", "value above 10100", true⟩
  broken := ⟨true, "takes the UE paging probability of an LP-WUSPS assistance information as above 95 % and up to 100 %", "value above 10100", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthNodesTreatThemAsTold.watch : Watch mmFifthNodesTreatThemAsTold where read := mmTreatedBy none (smDeedsOf mmFifthNodesDeedRows)

def mmFifthNetworkDeedRows : List SmDeedRow := [
  ("gives in an NSAG an S-NSSAI that is not in the configured NSSAI", "NSAG information sent", false),
  ("gives an extended LADN for an S-NSSAI that is in neither the allowed nor the partially allowed NSSAI", "extended LADN information sent", false),
  ("gives an alternative for an S-NSSAI that is in neither the allowed nor the partially allowed NSSAI", "alternative NSSAI sent", false),
  ("gives more than 15 tracking area identities with an S-NSSAI of a partial NSSAI", "", false)]

/-- The network does with the elements of 24.501 9.11.3.87 to 9.11.3.112 what their clauses say. 9.11.3.87: never gives in an NSAG an S-NSSAI that is not in the
configured NSSAI (NSAG information sent); 9.11.3.96: never gives an extended LADN for an S-NSSAI that is in neither the allowed nor the partially allowed NSSAI
(extended LADN information sent); 9.11.3.97: never gives an alternative for an S-NSSAI that is in neither the allowed nor the partially allowed NSSAI (alternative NSSAI
sent); 9.11.3.103: never gives more than 15 tracking area identities with an S-NSSAI of a partial NSSAI. -/
abbrev mmFifthNetworkTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmFifthNetworkDeedRows)) where
  sources := [⟨"24.501", "9.11.3.87"⟩, ⟨"24.501", "9.11.3.96"⟩, ⟨"24.501", "9.11.3.97"⟩, ⟨"24.501", "9.11.3.103"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.byUe = false ∧ (x.wanted mmFifthNetworkDeedRows).isSome = true
  demands x := x.wanted mmFifthNetworkDeedRows = some x.done
  respected := ⟨false, "gives in an NSAG an S-NSSAI that is not in the configured NSSAI", "NSAG information sent", false⟩
  broken := ⟨false, "gives in an NSAG an S-NSSAI that is not in the configured NSSAI", "NSAG information sent", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthNetworkTreatsThemAsTold.watch : Watch mmFifthNetworkTreatsThemAsTold where read := mmTreatedBy (some false) (smDeedsOf mmFifthNetworkDeedRows)

def mmFifthUeDeedRows : List SmDeedRow := [
  ("stores the complete extended LADN information", "8 at most in it", true),
  ("stores the first 8 of the extended LADN information", "more than 8 in it", true),
  ("uses what follows the first 8 of the extended LADN information", "more than 8 in it", false),
  ("deletes the stored partially allowed or partially rejected NSSAI of the current registration area", "partial NSSAI of length 0", true)]

/-- A UE does with the elements of 24.501 9.11.3.87 to 9.11.3.112 what their clauses say. 9.11.3.96: stores the complete extended LADN information (8 at most in it),
stores the first 8 of the extended LADN information (more than 8 in it), never uses what follows the first 8 of the extended LADN information (more than 8 in it);
9.11.3.103: deletes the stored partially allowed or partially rejected NSSAI of the current registration area (partial NSSAI of length 0). -/
abbrev mmFifthUeTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmFifthUeDeedRows)) where
  sources := [⟨"24.501", "9.11.3.96"⟩, ⟨"24.501", "9.11.3.103"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmFifthUeDeedRows).isSome = true
  demands x := x.wanted mmFifthUeDeedRows = some x.done
  respected := ⟨true, "stores the complete extended LADN information", "8 at most in it", true⟩
  broken := ⟨true, "stores the complete extended LADN information", "8 at most in it", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFifthUeTreatsThemAsTold.watch : Watch mmFifthUeTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmFifthUeDeedRows)

end FiveG.Nas
