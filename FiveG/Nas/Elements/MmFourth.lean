import FiveG.Nas.Elements.MmFigures

/-! The elements of 24.501 9.11.3.54 to 9.11.3.86: how a node writes them, what their values mean, as what a receiver takes a value that is not used, and what a node does with them,
as tables read by one rule each. The figures and the lengths are in `MmFigures.lean`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

def mmFourthFigureClauses : List String := [
  "9.11.3.54", "9.11.3.55", "9.11.3.56", "9.11.3.57", "9.11.3.68", "9.11.3.69", "9.11.3.70", "9.11.3.72", "9.11.3.73", "9.11.3.74", "9.11.3.75", "9.11.3.77",
  "9.11.3.80", "9.11.3.81", "9.11.3.82", "9.11.3.83", "9.11.3.84", "9.11.3.85", "9.11.3.86"]
/-- An element of 24.501 9.11.3.54 to 9.11.3.86 follows its figure to its last octet: each field in its place, a field that a flag, a type or a length announces there
and no other, each list as long as its number or its length says, and each entry as long as its own length says. -/
abbrev mmFourthFollowTheirFigure : Rule (MmWritten mmFourthTable) where
  sources := [⟨"24.501", "9.11.3.54"⟩, ⟨"24.501", "9.11.3.55"⟩, ⟨"24.501", "9.11.3.56"⟩, ⟨"24.501", "9.11.3.57"⟩, ⟨"24.501", "9.11.3.68"⟩, ⟨"24.501", "9.11.3.69"⟩, ⟨"24.501", "9.11.3.70"⟩, ⟨"24.501", "9.11.3.72"⟩, ⟨"24.501", "9.11.3.73"⟩, ⟨"24.501", "9.11.3.74"⟩, ⟨"24.501", "9.11.3.75"⟩, ⟨"24.501", "9.11.3.77"⟩, ⟨"24.501", "9.11.3.80"⟩, ⟨"24.501", "9.11.3.81"⟩, ⟨"24.501", "9.11.3.82"⟩, ⟨"24.501", "9.11.3.83"⟩, ⟨"24.501", "9.11.3.84"⟩, ⟨"24.501", "9.11.3.85"⟩, ⟨"24.501", "9.11.3.86"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := mmFourthFigureClauses.contains x.seen.clause = true
  demands x := x.follows = true
  respected := ⟨{ byUe := false, clause := "9.11.3.55", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.55", content := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthFollowTheirFigure.watch : Watch mmFourthFollowTheirFigure where read := mmWrittenOf mmFourthTable

/-- The value part of an element of 24.501 9.11.3.54 to 9.11.3.86 is no shorter and no longer than its clause allows, without the IEI and the length octets. -/
abbrev mmFourthLengthsAreInRange : Rule (MmWritten mmFourthTable) where
  sources := [⟨"24.501", "9.11.3.54"⟩, ⟨"24.501", "9.11.3.55"⟩, ⟨"24.501", "9.11.3.56"⟩, ⟨"24.501", "9.11.3.57"⟩, ⟨"24.501", "9.11.3.68"⟩, ⟨"24.501", "9.11.3.69"⟩, ⟨"24.501", "9.11.3.70"⟩, ⟨"24.501", "9.11.3.72"⟩, ⟨"24.501", "9.11.3.73"⟩, ⟨"24.501", "9.11.3.74"⟩, ⟨"24.501", "9.11.3.75"⟩, ⟨"24.501", "9.11.3.77"⟩, ⟨"24.501", "9.11.3.80"⟩, ⟨"24.501", "9.11.3.81"⟩, ⟨"24.501", "9.11.3.82"⟩, ⟨"24.501", "9.11.3.83"⟩, ⟨"24.501", "9.11.3.84"⟩, ⟨"24.501", "9.11.3.85"⟩, ⟨"24.501", "9.11.3.86"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.bounds.isSome = true
  demands x := ∀ b ∈ x.bounds, b.1 ≤ x.seen.content.length ∧ x.seen.content.length ≤ b.2
  respected := ⟨{ byUe := false, clause := "9.11.3.55", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.55", content := [1, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthLengthsAreInRange.watch : Watch mmFourthLengthsAreInRange where read := mmWrittenOf mmFourthTable

/-- Every spare bit and every spare octet of an element of 24.501 9.11.3.55 to 9.11.3.86 that follows its figure is 0, in the element and in each entry inside it. -/
abbrev mmFourthSpareBitsAreZero : Rule (MmWritten mmFourthTable) where
  sources := [⟨"24.501", "9.11.3.55"⟩, ⟨"24.501", "9.11.3.56"⟩, ⟨"24.501", "9.11.3.57"⟩, ⟨"24.501", "9.11.3.69"⟩, ⟨"24.501", "9.11.3.72"⟩, ⟨"24.501", "9.11.3.73"⟩, ⟨"24.501", "9.11.3.74"⟩, ⟨"24.501", "9.11.3.75"⟩, ⟨"24.501", "9.11.3.77"⟩, ⟨"24.501", "9.11.3.81"⟩, ⟨"24.501", "9.11.3.86"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.seen.clause ≠ "9.11.3.54" ∧ x.follows = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := ⟨{ byUe := false, clause := "9.11.3.55", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.55", content := [3] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthSpareBitsAreZero.watch : Watch mmFourthSpareBitsAreZero where read := mmWrittenOf mmFourthTable

def mmFourthRows : List SmValueRow := [
  { clause := "9.11.3.54", figure := "9.11.3.54", holds := (SmTest.implies (.present "EEA0") (.present "EIA0")) },
  { clause := "9.11.3.54", figure := "9.11.3.54", given := fromUe, holds := (.not (.present "spare")) },
  { clause := "9.11.3.70", figure := "9.11.3.70", holds := (.all [(.atLeast "Truncated AMF Set ID value" 1), (.atLeast "Truncated AMF Pointer value" 1)]) },
  { clause := "9.11.3.75", figure := "partial extended rejected NSSAI list", holds := (.all [(.atMost "Type of rejected list" 1), (SmTest.implies (.is "Type of rejected list" 1) (.eachAmong "Cause of the rejection" [3]))]) },
  { clause := "9.11.3.75", figure := "extended rejected S-NSSAI", holds := (.all [(.among "Length of the rejected S-NSSAI" [1, 2, 4, 5, 8]), (.atMost "Cause of the rejection" 3)]) },
  { clause := "9.11.3.75", figure := "extended rejected S-NSSAI", given := (.is "Cause of the rejection" 2), holds := (.not (.present "Mapped HPLMN SST")) },
  { clause := "9.11.3.75", figure := "extended rejected S-NSSAI", given := (.all [(.present "Mapped HPLMN SD"), (.known (fact "giving an SST that has no valid SD together with a mapped HPLMN SST and SD"))]), holds := (.is "SD" 16777215) },
  { clause := "9.11.3.75", figure := "9.11.3.75", holds := (.count "SST" 1 8) },
  { clause := "9.11.3.77", figure := "9.11.3.77", holds := (.among "Paging restriction type" [1, 2, 3, 4]) },
  { clause := "9.11.3.77", figure := "9.11.3.77", given := (.among "Paging restriction type" [1, 2]), holds := (.is "length of the value part" 1) },
  { clause := "9.11.3.80", figure := "9.11.3.80", holds := (.atMost "Type of information" 1) },
  { clause := "9.11.3.81", figure := "9.11.3.81", holds := (.not (.is "PRD" 3)) },
  { clause := "9.11.3.82", figure := "NSSRG entry", holds := (.count "NSSRG value for the S-NSSAI" 1 16) },
  { clause := "9.11.3.83", figure := "PLMN ID", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.83", figure := "PLMN ID", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.85", figure := "9.11.3.85", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.85", figure := "9.11.3.85", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.86", figure := "extended CAG entry contents", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.86", figure := "extended CAG entry contents", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.86", figure := "9.11.3.86", given := (.known (fact "without subscription data for the CAG information list")), holds := (.is "length of the value part" 0) },
  { clause := "9.11.3.86", figure := "extended CAG entry contents", given := (.known (fact "serving a UE without enhanced CAG information")), holds := (.all [(.is "LCI" 0), (.is "CAILI" 0)]) },
  { clause := "9.11.3.86", figure := "extended CAG entry contents", given := (.is "LCI" 0), holds := (.is "CAILI" 0) }]

/-- A node writes the elements of 24.501 9.11.3.54 to 9.11.3.86 with the values that their clauses demand. 9.11.3.54: octets 5 and 6 together: with one, the other,
octets 7 to 10 never sent by the UE; 9.11.3.70: neither of the two sizes reserved, that is 0; 9.11.3.75: no reserved type of list, and the type with a back-off timer
only for S-NSSAIs rejected because the maximum number of UEs is reached, the length of an SST, an SD and what they map to, and no reserved cause, no mapped SST or SD
with the cause of a failed or revoked slice-specific authentication and authorization, for an SST without a valid SD sent with a mapped SST and SD, the SD value that
says that there is none, 8 rejected S-NSSAIs at most over all the partial lists; 9.11.3.77: no reserved paging restriction type, one octet alone when no PDU session is
specified; 9.11.3.80: no reserved type of information; 9.11.3.81: no reserved paging restriction decision; 9.11.3.82: from 1 to 16 NSSRG values for an S-NSSAI;
9.11.3.83: decimal digits in MCC and MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits; 9.11.3.85: decimal digits in MCC and
MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits; 9.11.3.86: decimal digits in MCC and MNC, the third MNC digit 1111 when
there are two, third digit 1111 for an MNC of two digits, an empty list when there is no subscription data for it, LCI and CAILI zero for a UE that does not support
enhanced CAG information, CAILI zero with LCI zero. -/
abbrev mmFourthValuesAsDemanded : Rule (SmChecked mmFourthRows) where
  sources := [⟨"24.501", "9.11.3.54"⟩, ⟨"24.501", "9.11.3.70"⟩, ⟨"24.501", "9.11.3.75"⟩, ⟨"24.501", "9.11.3.77"⟩, ⟨"24.501", "9.11.3.80"⟩, ⟨"24.501", "9.11.3.81"⟩, ⟨"24.501", "9.11.3.82"⟩, ⟨"24.501", "9.11.3.83"⟩, ⟨"24.501", "9.11.3.85"⟩, ⟨"24.501", "9.11.3.86"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ mmFourthRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.3.81", content := [] }, ⟨"9.11.3.81", [⟨"PRD", 1, []⟩], []⟩,
    { clause := "9.11.3.81", figure := "9.11.3.81", holds := (.not (.is "PRD" 3)) }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.81", content := [] }, ⟨"9.11.3.81", [⟨"PRD", 3, []⟩], []⟩,
    { clause := "9.11.3.81", figure := "9.11.3.81", holds := (.not (.is "PRD" 3)) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthValuesAsDemanded.watch : Watch mmFourthValuesAsDemanded where read := mmCheckedBy mmFourthRows

def mmFourthMayRows : List SmValueRow := [
  { clause := "9.11.3.75", figure := "extended rejected S-NSSAI", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }]

/-- A node may write in the elements of 24.501 9.11.3.54 to 9.11.3.86 what their clauses allow. 9.11.3.75: a mapped SD with a mapped SST. -/
abbrev mmFourthValuesMayBeSo : Rule (SmChecked mmFourthMayRows) where
  sources := [⟨"24.501", "9.11.3.75"⟩]
  strength := .may
  actors := ["UE", "network"]
  applies x := x.row ∈ mmFourthMayRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.3.75", content := [] }, ⟨"extended rejected S-NSSAI", [⟨"Mapped HPLMN SST", 1, []⟩, ⟨"Mapped HPLMN SD", 1, []⟩], []⟩,
    { clause := "9.11.3.75", figure := "extended rejected S-NSSAI", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.75", content := [] }, ⟨"extended rejected S-NSSAI", [⟨"Mapped HPLMN SST", 1, []⟩], []⟩,
    { clause := "9.11.3.75", figure := "extended rejected S-NSSAI", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthValuesMayBeSo.watch : Watch mmFourthValuesMayBeSo where read := mmCheckedBy mmFourthMayRows

def mmFourthMeanings1 : List SmMeaning :=
  smFlags "9.11.3.54" "9.11.3.54" [("5G-EA0", "the encryption algorithm 5G-EA0 is supported"), ("128-5G-EA1", "the encryption algorithm 128-5G-EA1 is supported"),
    ("128-5G-EA2", "the encryption algorithm 128-5G-EA2 is supported"), ("128-5G-EA3", "the encryption algorithm 128-5G-EA3 is supported"),
    ("5G-EA4", "the encryption algorithm 5G-EA4 is supported"), ("5G-EA5", "the encryption algorithm 5G-EA5 is supported"),
    ("5G-EA6", "the encryption algorithm 5G-EA6 is supported"), ("5G-EA7", "the encryption algorithm 5G-EA7 is supported")] ++
  smFlags "9.11.3.54" "9.11.3.54" [("5G-IA0", "the integrity algorithm 5G-IA0 is supported"), ("128-5G-IA1", "the integrity algorithm 128-5G-IA1 is supported"),
    ("128-5G-IA2", "the integrity algorithm 128-5G-IA2 is supported"), ("128-5G-IA3", "the integrity algorithm 128-5G-IA3 is supported"),
    ("5G-IA4", "the integrity algorithm 5G-IA4 is supported"), ("5G-IA5", "the integrity algorithm 5G-IA5 is supported"),
    ("5G-IA6", "the integrity algorithm 5G-IA6 is supported"), ("5G-IA7", "the integrity algorithm 5G-IA7 is supported")] ++
  smFlags "9.11.3.54" "9.11.3.54" [("EEA0", "the E-UTRA encryption algorithm EEA0 is supported"),
    ("128-EEA1", "the E-UTRA encryption algorithm 128-EEA1 is supported"), ("128-EEA2", "the E-UTRA encryption algorithm 128-EEA2 is supported"),
    ("128-EEA3", "the E-UTRA encryption algorithm 128-EEA3 is supported"), ("EEA4", "the E-UTRA encryption algorithm EEA4 is supported"),
    ("EEA5", "the E-UTRA encryption algorithm EEA5 is supported"), ("EEA6", "the E-UTRA encryption algorithm EEA6 is supported"),
    ("EEA7", "the E-UTRA encryption algorithm EEA7 is supported")] (.present "EEA0") ++
  smFlags "9.11.3.54" "9.11.3.54" [("EIA0", "the E-UTRA integrity algorithm EIA0 is supported"),
    ("128-EIA1", "the E-UTRA integrity algorithm 128-EIA1 is supported"), ("128-EIA2", "the E-UTRA integrity algorithm 128-EIA2 is supported"),
    ("128-EIA3", "the E-UTRA integrity algorithm 128-EIA3 is supported"), ("EIA4", "the E-UTRA integrity algorithm EIA4 is supported"),
    ("EIA5", "the E-UTRA integrity algorithm EIA5 is supported"), ("EIA6", "the E-UTRA integrity algorithm EIA6 is supported"),
    ("EIA7", "the E-UTRA integrity algorithm EIA7 is supported")] (.present "EIA0") ++
  smValues "9.11.3.55" "9.11.3.55" "UE usage setting" [(0, "the UE is voice centric"), (1, "the UE is data centric")] ++
  smFlags "9.11.3.56" "9.11.3.56" [("S1 mode reg", "the UE is in EMM-REGISTERED"), ("N1 mode reg", "the UE is in 5GMM-REGISTERED")] ++
  smFlags "9.11.3.57" "9.11.3.57" [("PSI(1)", "PDU session 1 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(2)", "PDU session 2 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(3)", "PDU session 3 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(4)", "PDU session 4 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(5)", "PDU session 5 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(6)", "PDU session 6 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(7)", "PDU session 7 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(8)", "PDU session 8 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(9)", "PDU session 9 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(10)", "PDU session 10 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(11)", "PDU session 11 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(12)", "PDU session 12 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(13)", "PDU session 13 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(14)", "PDU session 14 has uplink data pending and no user plane, or an active multicast MBS session"),
    ("PSI(15)", "PDU session 15 has uplink data pending and no user plane, or an active multicast MBS session")] ++
  smWhole "9.11.3.68" "9.11.3.68" "the digits of the UE radio capability ID of 23.003 are coded on 4 bits each, the first one in the low half of the first octet" ++
  smIf "9.11.3.68" "9.11.3.68" (.known (fact "giving a UE radio capability ID with an odd number of digits")) "the high half of the last octet is 1111" ++
  smValues "9.11.3.69" "9.11.3.69" "Deletion request" [(0, "no deletion of UE radio capability IDs is asked for"),
    (1, "the deletion of the UE radio capability IDs that the network assigned is asked for")] ++
  smValues "9.11.3.70" "9.11.3.70" "Truncated AMF Pointer value" [(1, "the truncated 5G-S-TMSI keeps the 1 lowest bits of the AMF Pointer"),
    (2, "the truncated 5G-S-TMSI keeps the 2 lowest bits of the AMF Pointer"), (3, "the truncated 5G-S-TMSI keeps the 3 lowest bits of the AMF Pointer"),
    (4, "the truncated 5G-S-TMSI keeps the 4 lowest bits of the AMF Pointer"), (5, "the truncated 5G-S-TMSI keeps the 5 lowest bits of the AMF Pointer"),
    (6, "the truncated 5G-S-TMSI keeps the 6 lowest bits of the AMF Pointer")] ++
  smValues "9.11.3.70" "9.11.3.70" "Truncated AMF Set ID value" [(1, "the truncated 5G-S-TMSI keeps the 1 lowest bits of the AMF Set ID"),
    (2, "the truncated 5G-S-TMSI keeps the 2 lowest bits of the AMF Set ID"), (3, "the truncated 5G-S-TMSI keeps the 3 lowest bits of the AMF Set ID"),
    (4, "the truncated 5G-S-TMSI keeps the 4 lowest bits of the AMF Set ID"), (5, "the truncated 5G-S-TMSI keeps the 5 lowest bits of the AMF Set ID"),
    (6, "the truncated 5G-S-TMSI keeps the 6 lowest bits of the AMF Set ID"), (7, "the truncated 5G-S-TMSI keeps the 7 lowest bits of the AMF Set ID"),
    (8, "the truncated 5G-S-TMSI keeps the 8 lowest bits of the AMF Set ID"), (9, "the truncated 5G-S-TMSI keeps the 9 lowest bits of the AMF Set ID"),
    (10, "the truncated 5G-S-TMSI keeps the 10 lowest bits of the AMF Set ID")] ++
  smWhole "9.11.3.71" "9.11.3.71" "it is coded as 9.9.3.62 of 24.301" ++
  smFlags "9.11.3.72" "9.11.3.72" [("N5GCREG", "the registration of an N5GC device is requested")]
def mmFourthMeanings2 : List SmMeaning :=
  smValues "9.11.3.73" "9.11.3.73" "NB-N1 mode DRX value" [(0, "no DRX value is given for NB-N1 mode"), (1, "the DRX cycle T is 32"),
    (2, "the DRX cycle T is 64"), (3, "the DRX cycle T is 128"), (4, "the DRX cycle T is 256"), (5, "the DRX cycle T is 512"), (7, "the DRX cycle T is 1024")] ++
  smFlags "9.11.3.74" "9.11.3.74" [("SCMR", "the N1 NAS signalling connection does not have to be released")] ++
  smValues "9.11.3.75" "partial extended rejected NSSAI list" "Type of rejected list" [(0, "the S-NSSAIs of the list have no back-off timer"),
    (1, "one back-off timer applies to all the S-NSSAIs of the list")] ++
  smIf "9.11.3.75" "partial extended rejected NSSAI list" (.atMost "Number of rejected S-NSSAIs" 7) "the number of elements is the value of its field plus 1" ++
  smIf "9.11.3.75" "partial extended rejected NSSAI list" (.present "Back-off timer value") "the back-off timer is coded as the value part of a GPRS timer 3 of 24.008 10.5.7.4a" ++
  smValues "9.11.3.75" "extended rejected S-NSSAI" "Cause of the rejection" [(0, "the S-NSSAI is not available in the current PLMN or SNPN"),
    (1, "the S-NSSAI is not available in the current registration area"),
    (2, "the S-NSSAI is not available because its slice-specific authentication and authorization failed or is revoked"),
    (3, "the S-NSSAI is not available because the maximum number of UEs is reached")] ++
  smWhole "9.11.3.75" "extended rejected S-NSSAI" "SST and SD are coded as 23.003 says" ++
  smIf "9.11.3.75" "extended rejected S-NSSAI" (.is "Cause of the rejection" 2) "SST and SD are those of an S-NSSAI of the HPLMN" ++
  smIf "9.11.3.75" "extended rejected S-NSSAI" (.present "Mapped HPLMN SST") "the mapped values are those of an S-NSSAI of the HPLMN" ++
  smWhole "9.11.3.76" "9.11.3.76" "it is coded as 9.9.3.65 of 24.301" ++
  smValues "9.11.3.77" "9.11.3.77" "Paging restriction type" [(1, "all paging is restricted"), (2, "all paging but that for voice is restricted"),
    (3, "all paging but that for the PDU sessions given is restricted"), (4, "all paging but that for voice and for the PDU sessions given is restricted")] ++
  smFlags "9.11.3.77" "9.11.3.77" [("PSI(1)", "paging is not restricted for PDU session 1"), ("PSI(2)", "paging is not restricted for PDU session 2"),
    ("PSI(3)", "paging is not restricted for PDU session 3"), ("PSI(4)", "paging is not restricted for PDU session 4"),
    ("PSI(5)", "paging is not restricted for PDU session 5"), ("PSI(6)", "paging is not restricted for PDU session 6"),
    ("PSI(7)", "paging is not restricted for PDU session 7"), ("PSI(8)", "paging is not restricted for PDU session 8"),
    ("PSI(9)", "paging is not restricted for PDU session 9"), ("PSI(10)", "paging is not restricted for PDU session 10"),
    ("PSI(11)", "paging is not restricted for PDU session 11"), ("PSI(12)", "paging is not restricted for PDU session 12"),
    ("PSI(13)", "paging is not restricted for PDU session 13"), ("PSI(14)", "paging is not restricted for PDU session 14"),
    ("PSI(15)", "paging is not restricted for PDU session 15")] (.among "Paging restriction type" [3, 4]) ++
  smWhole "9.11.3.79" "9.11.3.79" "it is coded as 9.2.7 of 24.502" ++
  smValues "9.11.3.80" "9.11.3.80" "Type of information" [(0, "the information is a paging subgroup ID that the AMF assigned"),
    (1, "the information is a UE paging probability")]
def mmFourthMeanings3 : List SmMeaning :=
  smValues "9.11.3.80" "9.11.3.80" "Paging subgroup ID or probability" [(0, "the paging subgroup is 0"), (1, "the paging subgroup is 1"),
    (2, "the paging subgroup is 2"), (3, "the paging subgroup is 3"), (4, "the paging subgroup is 4"), (5, "the paging subgroup is 5"),
    (6, "the paging subgroup is 6"), (7, "the paging subgroup is 7")] (.is "Type of information" 0) ++
  smValues "9.11.3.80" "9.11.3.80" "Paging subgroup ID or probability" [(0, "the UE computes a paging probability of 0 %"),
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
  smValues "9.11.3.81" "9.11.3.81" "PRD" [(0, "nothing is said of the additional request"), (1, "the paging restriction is accepted"),
    (2, "the paging restriction is rejected")] ++
  smWhole "9.11.3.82" "NSSRG entry" "the S-NSSAI is the length and value part of an element of 9.11.2.8" ++
  smIf "9.11.3.82" "NSSRG entry" (.present "Mapped HPLMN SST") "the NSSRG values go with the mapped HPLMN SST, and with the mapped HPLMN SD if there is one" ++
  smWhole "9.11.3.83" "9.11.3.83" "the PLMN IDs come from the highest priority to the lowest" ++
  smWhole "9.11.3.83" "PLMN ID" "the MCC is coded as E.212 annex A says" ++
  smWhole "9.11.3.84" "9.11.3.84" "the two times are the shortest and the longest registration wait time, coded as octet 2 of a GPRS timer of 24.008 10.5.7.3" ++
  smWhole "9.11.3.85" "9.11.3.85" "the MCC is coded as E.212 annex A says" ++
  smFlags "9.11.3.86" "extended CAG entry contents" [("CAGonly", "the UE may reach 5GS in this PLMN through CAG cells only"),
    ("LCI", "the length of the list of CAG-IDs without additional information is given"), ("CAILI", "a list of CAG-IDs with additional information is given")] ++
  smFlags "9.11.3.86" "CAG-ID with additional information contents" [("TVII", "a time validity information is given")] ++
  smIf "9.11.3.86" "CAG-ID with additional information contents" (.present "Time period") "a time period is coded as a time window of 24.526 table 5.2.1" ++
  smWhole "9.11.3.86" "CAG-ID with additional information contents" "the CAG-ID is coded as the CAG-Identifier of 23.003" ++
  smWhole "9.11.3.86" "extended CAG entry contents" "the MCC is coded as E.212 annex A says"
def mmFourthMeanings4 : List SmMeaning :=
  smIf "9.11.3.86" "CAG-ID with additional information contents" (.set "SVII") "a validity information that this version does not specify is given"
def mmFourthMeanings : List SmMeaning := mmFourthMeanings1 ++ mmFourthMeanings2 ++ mmFourthMeanings3 ++ mmFourthMeanings4

/-- What the values of an element of 24.501 9.11.3.54 to 9.11.3.86 stand for is so when a node writes it: a flag says what it names, a value what its table gives it, an
identifier what follows it, and a field that another specification codes is coded as that one says. A value that says the contrary makes the fact not so. -/
abbrev mmFourthMeanWhatTheTextSays : Rule (MmMeant mmFourthMeanings) where
  sources := [⟨"24.501", "9.11.3.54"⟩, ⟨"24.501", "9.11.3.55"⟩, ⟨"24.501", "9.11.3.56"⟩, ⟨"24.501", "9.11.3.57"⟩, ⟨"24.501", "9.11.3.68"⟩, ⟨"24.501", "9.11.3.69"⟩, ⟨"24.501", "9.11.3.70"⟩, ⟨"24.501", "9.11.3.71"⟩, ⟨"24.501", "9.11.3.72"⟩, ⟨"24.501", "9.11.3.73"⟩, ⟨"24.501", "9.11.3.74"⟩, ⟨"24.501", "9.11.3.75"⟩, ⟨"24.501", "9.11.3.76"⟩, ⟨"24.501", "9.11.3.77"⟩, ⟨"24.501", "9.11.3.79"⟩, ⟨"24.501", "9.11.3.80"⟩, ⟨"24.501", "9.11.3.81"⟩, ⟨"24.501", "9.11.3.82"⟩, ⟨"24.501", "9.11.3.83"⟩, ⟨"24.501", "9.11.3.84"⟩, ⟨"24.501", "9.11.3.85"⟩, ⟨"24.501", "9.11.3.86"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.meaning ∈ mmFourthMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"9.11.3.84", "9.11.3.84", .yes, "the two times are the shortest and the longest registration wait time, coded as octet 2 of a GPRS timer of 24.008 10.5.7.3", true⟩, true⟩
  broken := ⟨⟨"9.11.3.84", "9.11.3.84", .yes, "the two times are the shortest and the longest registration wait time, coded as octet 2 of a GPRS timer of 24.008 10.5.7.3", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthMeanWhatTheTextSays.watch : Watch mmFourthMeanWhatTheTextSays where read := mmMeantBy mmFourthMeanings

def mmFourthUnusedValues : List SmUnusedValue := [
  ⟨"9.11.3.69", "Deletion request", [2, 3, 4, 5, 6, 7], 0, some true⟩,
  ⟨"9.11.3.70", "Truncated AMF Pointer value", [7, 8, 9, 10, 11, 12, 13, 14, 15], 6, none⟩,
  ⟨"9.11.3.70", "Truncated AMF Set ID value", [11, 12, 13, 14, 15], 10, none⟩,
  ⟨"9.11.3.73", "NB-N1 mode DRX value", [6, 8, 9, 10, 11, 12, 13, 14, 15], 0, none⟩,
  ⟨"9.11.3.75", "Number of rejected S-NSSAIs", [8, 9, 10, 11, 12, 13, 14, 15], 7, some true⟩]

/-- A receiver takes a value that the text leaves unused in an element of 24.501 9.11.3.54 to 9.11.3.86 as the text says. 9.11.3.69: Deletion request, an unused value
taken by the UE as 0; 9.11.3.70: Truncated AMF Pointer value, an unused value taken by any receiver as 6, Truncated AMF Set ID value, an unused value taken by any
receiver as 10; 9.11.3.73: NB-N1 mode DRX value, an unused value taken by any receiver as 0; 9.11.3.75: Number of rejected S-NSSAIs, an unused value taken by the UE as
7. -/
abbrev mmFourthUnusedValuesAreTakenAsTold : Rule (MmTaken mmFourthUnusedValues) where
  sources := [⟨"24.501", "9.11.3.69"⟩, ⟨"24.501", "9.11.3.70"⟩, ⟨"24.501", "9.11.3.73"⟩, ⟨"24.501", "9.11.3.75"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.unused.isSome = true
  demands x := x.unused.map (·.taken) = some x.taken
  respected := ⟨true, "9.11.3.69", "Deletion request", 2, 0⟩
  broken := ⟨true, "9.11.3.69", "Deletion request", 2, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthUnusedValuesAreTakenAsTold.watch : Watch mmFourthUnusedValuesAreTakenAsTold where read := mmTakenBy mmFourthUnusedValues

def mmFourthNodesDeedRows : List SmDeedRow := [
  ("takes the paging subgroup ID as 0", "value above 7 in a paging subgroup ID", true),
  ("takes the UE paging probability of a PEIPS assistance information as above 95 % and up to 100 %", "value above 10100", true),
  ("ignores the CAG-ID with additional information field", "SVII bit set", true),
  ("ignores the superfluous octets at the end of the entry of an extended CAG information list", "length above that of its figure", true),
  ("ignores the superfluous octets at the end of the CAG-ID with additional information contents", "length above that of its figure", true)]

/-- A node does with the elements of 24.501 9.11.3.54 to 9.11.3.86 what their clauses say. 9.11.3.80: takes the paging subgroup ID as 0 (value above 7 in a paging
subgroup ID), takes the UE paging probability of a PEIPS assistance information as above 95 % and up to 100 % (value above 10100); 9.11.3.86: ignores the CAG-ID with
additional information field (SVII bit set), ignores the superfluous octets at the end of the entry of an extended CAG information list (length above that of its
figure), ignores the superfluous octets at the end of the CAG-ID with additional information contents (length above that of its figure). -/
abbrev mmFourthNodesTreatThemAsTold : Rule (SmTreated (smDeedsOf mmFourthNodesDeedRows)) where
  sources := [⟨"24.501", "9.11.3.80"⟩, ⟨"24.501", "9.11.3.86"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (x.wanted mmFourthNodesDeedRows).isSome = true
  demands x := x.wanted mmFourthNodesDeedRows = some x.done
  respected := ⟨true, "takes the paging subgroup ID as 0", "value above 7 in a paging subgroup ID", true⟩
  broken := ⟨true, "takes the paging subgroup ID as 0", "value above 7 in a paging subgroup ID", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthNodesTreatThemAsTold.watch : Watch mmFourthNodesTreatThemAsTold where read := mmTreatedBy none (smDeedsOf mmFourthNodesDeedRows)

def mmFourthNetworkDeedRows : List SmDeedRow := [
  ("stores octets 7 to 10 of the UE security capability as they are", "octets 7 to 10 received", true),
  ("gives in the NSSRG information all the S-NSSAIs of the configured NSSAI", "NSSRG information sent", true)]

/-- The network does with the elements of 24.501 9.11.3.54 to 9.11.3.86 what their clauses say. 9.11.3.54: stores octets 7 to 10 of the UE security capability as they
are (octets 7 to 10 received); 9.11.3.82: gives in the NSSRG information all the S-NSSAIs of the configured NSSAI (NSSRG information sent). -/
abbrev mmFourthNetworkTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmFourthNetworkDeedRows)) where
  sources := [⟨"24.501", "9.11.3.54"⟩, ⟨"24.501", "9.11.3.82"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.byUe = false ∧ (x.wanted mmFourthNetworkDeedRows).isSome = true
  demands x := x.wanted mmFourthNetworkDeedRows = some x.done
  respected := ⟨false, "stores octets 7 to 10 of the UE security capability as they are", "octets 7 to 10 received", true⟩
  broken := ⟨false, "stores octets 7 to 10 of the UE security capability as they are", "octets 7 to 10 received", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthNetworkTreatsThemAsTold.watch : Watch mmFourthNetworkTreatsThemAsTold where read := mmTreatedBy (some false) (smDeedsOf mmFourthNetworkDeedRows)

def mmFourthUeDeedRows : List SmDeedRow := [
  ("stores the complete list of extended rejected S-NSSAIs", "8 at most in it", true),
  ("stores the first 8 of the list of extended rejected S-NSSAIs", "more than 8 in it", true),
  ("uses what follows the first 8 of the list of extended rejected S-NSSAIs", "more than 8 in it", false),
  ("keeps the first 16 NSSRG values of the S-NSSAI", "more than 16 for an S-NSSAI", true),
  ("uses what follows the first 16 NSSRG values of the S-NSSAI", "more than 16 for an S-NSSAI", false)]

/-- A UE does with the elements of 24.501 9.11.3.54 to 9.11.3.86 what their clauses say. 9.11.3.75: stores the complete list of extended rejected S-NSSAIs (8 at most in
it), stores the first 8 of the list of extended rejected S-NSSAIs (more than 8 in it), never uses what follows the first 8 of the list of extended rejected S-NSSAIs
(more than 8 in it); 9.11.3.82: keeps the first 16 NSSRG values of the S-NSSAI (more than 16 for an S-NSSAI), never uses what follows the first 16 NSSRG values of the
S-NSSAI (more than 16 for an S-NSSAI). -/
abbrev mmFourthUeTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmFourthUeDeedRows)) where
  sources := [⟨"24.501", "9.11.3.75"⟩, ⟨"24.501", "9.11.3.82"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmFourthUeDeedRows).isSome = true
  demands x := x.wanted mmFourthUeDeedRows = some x.done
  respected := ⟨true, "stores the complete list of extended rejected S-NSSAIs", "8 at most in it", true⟩
  broken := ⟨true, "stores the complete list of extended rejected S-NSSAIs", "8 at most in it", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmFourthUeTreatsThemAsTold.watch : Watch mmFourthUeTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmFourthUeDeedRows)

end FiveG.Nas
