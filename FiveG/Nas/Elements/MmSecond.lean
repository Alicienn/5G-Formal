import FiveG.Nas.Elements.MmFigures

/-! The elements of 24.501 9.11.3.18A to 9.11.3.37A: how a node writes them, what their values mean, as what a receiver takes a value that is not used, and what a node does with them,
as tables read by one rule each. The figures and the lengths are in `MmFigures.lean`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

def mmSecondFigureClauses : List String := [
  "9.11.3.18A", "9.11.3.18B", "9.11.3.18C", "9.11.3.18D", "9.11.3.20", "9.11.3.24", "9.11.3.29", "9.11.3.30", "9.11.3.31", "9.11.3.31A", "9.11.3.31B", "9.11.3.32",
  "9.11.3.33", "9.11.3.34", "9.11.3.36", "9.11.3.37", "9.11.3.37A"]
/-- An element of 24.501 9.11.3.18A to 9.11.3.37A follows its figure to its last octet: each field in its place, a field that a flag, a type or a length announces there
and no other, each list as long as its number or its length says, and each entry as long as its own length says. -/
abbrev mmSecondFollowTheirFigure : Rule (MmWritten mmSecondTable) where
  sources := [⟨"24.501", "9.11.3.18A"⟩, ⟨"24.501", "9.11.3.18B"⟩, ⟨"24.501", "9.11.3.18C"⟩, ⟨"24.501", "9.11.3.18D"⟩, ⟨"24.501", "9.11.3.20"⟩, ⟨"24.501", "9.11.3.24"⟩, ⟨"24.501", "9.11.3.29"⟩, ⟨"24.501", "9.11.3.30"⟩, ⟨"24.501", "9.11.3.31"⟩, ⟨"24.501", "9.11.3.31A"⟩, ⟨"24.501", "9.11.3.31B"⟩, ⟨"24.501", "9.11.3.32"⟩, ⟨"24.501", "9.11.3.33"⟩, ⟨"24.501", "9.11.3.34"⟩, ⟨"24.501", "9.11.3.36"⟩, ⟨"24.501", "9.11.3.37"⟩, ⟨"24.501", "9.11.3.37A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := mmSecondFigureClauses.contains x.seen.clause = true
  demands x := x.follows = true
  respected := ⟨{ byUe := false, clause := "9.11.3.20", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.20", content := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondFollowTheirFigure.watch : Watch mmSecondFollowTheirFigure where read := mmWrittenOf mmSecondTable

/-- The value part of an element of 24.501 9.11.3.18A to 9.11.3.37A is no shorter and no longer than its clause allows, without the IEI and the length octets. -/
abbrev mmSecondLengthsAreInRange : Rule (MmWritten mmSecondTable) where
  sources := [⟨"24.501", "9.11.3.18A"⟩, ⟨"24.501", "9.11.3.18B"⟩, ⟨"24.501", "9.11.3.18C"⟩, ⟨"24.501", "9.11.3.18D"⟩, ⟨"24.501", "9.11.3.20"⟩, ⟨"24.501", "9.11.3.24"⟩, ⟨"24.501", "9.11.3.29"⟩, ⟨"24.501", "9.11.3.30"⟩, ⟨"24.501", "9.11.3.31"⟩, ⟨"24.501", "9.11.3.31A"⟩, ⟨"24.501", "9.11.3.31B"⟩, ⟨"24.501", "9.11.3.32"⟩, ⟨"24.501", "9.11.3.33"⟩, ⟨"24.501", "9.11.3.34"⟩, ⟨"24.501", "9.11.3.36"⟩, ⟨"24.501", "9.11.3.37"⟩, ⟨"24.501", "9.11.3.37A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.bounds.isSome = true
  demands x := ∀ b ∈ x.bounds, b.1 ≤ x.seen.content.length ∧ x.seen.content.length ≤ b.2
  respected := ⟨{ byUe := false, clause := "9.11.3.20", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.20", content := [1, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondLengthsAreInRange.watch : Watch mmSecondLengthsAreInRange where read := mmWrittenOf mmSecondTable

/-- Every spare bit and every spare octet of an element of 24.501 9.11.3.18A to 9.11.3.37A that follows its figure is 0, in the element and in each entry inside it. -/
abbrev mmSecondSpareBitsAreZero : Rule (MmWritten mmSecondTable) where
  sources := [⟨"24.501", "9.11.3.18A"⟩, ⟨"24.501", "9.11.3.18C"⟩, ⟨"24.501", "9.11.3.18D"⟩, ⟨"24.501", "9.11.3.31"⟩, ⟨"24.501", "9.11.3.36"⟩, ⟨"24.501", "9.11.3.37A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.follows = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := ⟨{ byUe := false, clause := "9.11.3.31", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.31", content := [5] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondSpareBitsAreZero.watch : Watch mmSecondSpareBitsAreZero where read := mmWrittenOf mmSecondTable

def mmSecondRows : List SmValueRow := [
  { clause := "9.11.3.18A", figure := "CAG entry", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.18A", figure := "CAG entry", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.18A", figure := "9.11.3.18A", given := (.known (fact "without subscription data for the CAG information list")), holds := (.count "Length of entry contents" 0 0) },
  { clause := "9.11.3.18B", figure := "9.11.3.18B", given := (.is "Data type" 1), holds := (.all [(.is "DDX" 0), (.is "PDU session identity or bits 1 to 3" 0)]) },
  { clause := "9.11.3.18B", figure := "9.11.3.18B", given := (.is "Data type" 2), holds := (.is "PDU session identity or bits 1 to 3" 0) },
  { clause := "9.11.3.18B", figure := "9.11.3.18B", given := (.among "Data type" [0, 2]), holds := (.not (.is "DDX" 3)) },
  { clause := "9.11.3.18B", figure := "9.11.3.18B", given := fromNetwork, holds := (.is "DDX" 0) },
  { clause := "9.11.3.18B", figure := "9.11.3.18B", given := (.all [(.is "Data type" 2), (.known (fact "without routing information from the location services application"))]), holds := (.is "Additional information" 0) },
  { clause := "9.11.3.18C", figure := "ciphering data set", holds := (.atMost "c0 length" 16) },
  { clause := "9.11.3.18C", figure := "9.11.3.18C", holds := (.count "Ciphering set ID" 1 16) },
  { clause := "9.11.3.18C", figure := "ciphering data set", holds := (.setCount ["E-UTRA 1-1", "E-UTRA 1-2", "E-UTRA 1-3", "E-UTRA 1-4", "E-UTRA 1-5", "E-UTRA 1-6", "E-UTRA 1-7", "E-UTRA 1-8", "E-UTRA 2-1", "E-UTRA 2-2", "E-UTRA 2-3", "E-UTRA 2-4", "E-UTRA 2-5", "E-UTRA 2-6", "E-UTRA 2-7", "E-UTRA 2-8", "E-UTRA 2-9", "E-UTRA 2-10", "E-UTRA 2-11", "E-UTRA 2-12", "E-UTRA 2-13", "E-UTRA 2-14", "E-UTRA 2-15", "E-UTRA 2-16", "E-UTRA 2-17", "E-UTRA 2-18", "E-UTRA 2-19", "E-UTRA 2-20", "E-UTRA 2-21", "E-UTRA 2-22", "E-UTRA 2-23", "E-UTRA 2-24", "E-UTRA 2-25", "E-UTRA 3-1", "E-UTRA 4-1", "E-UTRA 5-1", "E-UTRA 1-9", "E-UTRA 1-10", "E-UTRA 2-17a", "E-UTRA 2-18a", "E-UTRA 2-20a", "E-UTRA 2-26", "E-UTRA 2-27", "E-UTRA 1-11", "E-UTRA 1-12", "NR 1-1", "NR 1-2", "NR 1-3", "NR 1-4", "NR 1-5", "NR 1-6", "NR 1-7", "NR 1-8", "NR 2-1", "NR 2-2", "NR 2-3", "NR 2-4", "NR 2-5", "NR 2-6", "NR 2-7", "NR 2-8", "NR 2-9", "NR 2-10", "NR 2-11", "NR 2-12", "NR 2-13", "NR 2-14", "NR 2-15", "NR 2-16", "NR 2-17", "NR 2-18", "NR 2-19", "NR 2-20", "NR 2-21", "NR 2-22", "NR 2-23", "NR 3-1", "NR 4-1", "NR 5-1", "NR 6-1", "NR 6-2", "NR 6-3", "NR 6-4", "NR 6-5", "NR 6-6", "NR 1-9", "NR 1-10", "NR 2-24", "NR 2-25", "NR 2-17a", "NR 2-18a", "NR 2-20a", "NR 2-26", "NR 2-27", "NR 1-11", "NR 1-12", "NR 6-7", "NR 7-1", "NR 7-2", "NR 7-3", "NR 7-4"] 1 99) },
  { clause := "9.11.3.20", figure := "9.11.3.20", holds := (.not (.is "Access type" 0)) },
  { clause := "9.11.3.20", figure := "9.11.3.20", given := fromNetwork, holds := (.is "Switch off" 0) },
  { clause := "9.11.3.20", figure := "9.11.3.20", given := fromUe, holds := (.is "Re-registration required" 0) },
  { clause := "9.11.3.29", figure := "9.11.3.29", holds := (.count "Length of the DNN" 0 8) },
  { clause := "9.11.3.30", figure := "9.11.3.30", holds := (.count "Length of DNN value" 0 8) },
  { clause := "9.11.3.31", figure := "9.11.3.31", given := fromUe, holds := (.is "RAAI" 0) },
  { clause := "9.11.3.31", figure := "9.11.3.31", given := (.all [fromNetwork, (.known (fact "writing a CONFIGURATION UPDATE COMMAND"))]), holds := (.all [(.is "SPRTI" 0), (.is "RAAI" 0)]) },
  { clause := "9.11.3.32", figure := "9.11.3.32", given := fromNetwork, holds := (.not (.is "NAS key set identifier" 7)) },
  { clause := "9.11.3.34", figure := "9.11.3.34", holds := (.all [(.atMost "Type of ciphering algorithm" 7), (.atMost "Type of integrity protection algorithm" 7)]) },
  { clause := "9.11.3.36", figure := "9.11.3.36", given := fromUe, holds := (.is "NSSCI" 0) },
  { clause := "9.11.3.36", figure := "9.11.3.36", given := fromNetwork, holds := (.is "DCNI" 0) },
  { clause := "9.11.3.37", figure := "S-NSSAI value", given := (.all [(.present "Mapped HPLMN SD"), (.known (fact "giving an SST that has no valid SD together with a mapped HPLMN SST and SD"))]), holds := (.is "SD" 16777215) },
  { clause := "9.11.3.37", figure := "S-NSSAI value", given := (.known (fact "giving only an S-NSSAI of the HPLMN or of the subscribed SNPN")), holds := (.not (.present "Mapped HPLMN SST")) },
  { clause := "9.11.3.37", figure := "9.11.3.37", given := (.any [(.known (fact "writing the IE Requested NSSAI")), (.known (fact "writing the IE Allowed NSSAI"))]), holds := (.count "Length of S-NSSAI contents" 1 8) },
  { clause := "9.11.3.37", figure := "9.11.3.37", given := (.any [(.known (fact "writing the IE Configured NSSAI")), (.known (fact "writing the IE Pending NSSAI"))]), holds := (.count "Length of S-NSSAI contents" 1 16) }]

/-- A node writes the elements of 24.501 9.11.3.18A to 9.11.3.37A with the values that their clauses demand. 9.11.3.18A: decimal digits in MCC and MNC, the third MNC
digit 1111 when there are two, third digit 1111 for an MNC of two digits, an empty list when there is no subscription data for it; 9.11.3.18B: bits 1 to 5 of the first
octet zero with SMS, bits 1 to 3 of the first octet zero with a location services message container, no reserved DDX value 3, DDX used from the UE to the network only,
an additional information of length zero when the location application gives no routing information; 9.11.3.18C: a c0 counter of 16 octets at most, from 1 to 16
ciphering data sets, at least one E-UTRA or NR positioning SIB type for each data set; 9.11.3.20: no reserved access type 0, switch off bit zero from the network,
re-registration bit zero from the UE; 9.11.3.29: 8 LADN DNN values at most; 9.11.3.30: 8 LADNs at most; 9.11.3.31: RAAI zero from the UE, SPRTI and RAAI zero in a
CONFIGURATION UPDATE COMMAND; 9.11.3.32: no key set identifier 7 from the network; 9.11.3.34: no reserved algorithm value; 9.11.3.36: NSSCI zero from the UE, DCNI zero
from the network; 9.11.3.37: for an SST without a valid SD sent with a mapped SST and SD, the SD value that says that there is none, no mapped SST or SD when only an
S-NSSAI of the HPLMN or of the subscribed SNPN is given, 8 S-NSSAIs at most in a requested or an allowed NSSAI, 16 S-NSSAIs at most in a configured or a pending NSSAI. -/
abbrev mmSecondValuesAsDemanded : Rule (SmChecked mmSecondRows) where
  sources := [⟨"24.501", "9.11.3.18A"⟩, ⟨"24.501", "9.11.3.18B"⟩, ⟨"24.501", "9.11.3.18C"⟩, ⟨"24.501", "9.11.3.20"⟩, ⟨"24.501", "9.11.3.29"⟩, ⟨"24.501", "9.11.3.30"⟩, ⟨"24.501", "9.11.3.31"⟩, ⟨"24.501", "9.11.3.32"⟩, ⟨"24.501", "9.11.3.34"⟩, ⟨"24.501", "9.11.3.36"⟩, ⟨"24.501", "9.11.3.37"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ mmSecondRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := true, clause := "9.11.3.20", content := [] }, ⟨"9.11.3.20", [⟨"Access type", 1, []⟩], []⟩,
    { clause := "9.11.3.20", figure := "9.11.3.20", holds := (.not (.is "Access type" 0)) }⟩
  broken := ⟨{ byUe := true, clause := "9.11.3.20", content := [] }, ⟨"9.11.3.20", [⟨"Access type", 0, []⟩], []⟩,
    { clause := "9.11.3.20", figure := "9.11.3.20", holds := (.not (.is "Access type" 0)) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondValuesAsDemanded.watch : Watch mmSecondValuesAsDemanded where read := mmCheckedBy mmSecondRows

def mmSecondMayRows : List SmValueRow := [
  { clause := "9.11.3.37", figure := "S-NSSAI value", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }]

/-- A node may write in the elements of 24.501 9.11.3.18A to 9.11.3.37A what their clauses allow. 9.11.3.37: a mapped SD with a mapped SST. -/
abbrev mmSecondValuesMayBeSo : Rule (SmChecked mmSecondMayRows) where
  sources := [⟨"24.501", "9.11.3.37"⟩]
  strength := .may
  actors := ["UE", "network"]
  applies x := x.row ∈ mmSecondMayRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.3.37", content := [] }, ⟨"S-NSSAI value", [⟨"Mapped HPLMN SST", 1, []⟩, ⟨"Mapped HPLMN SD", 1, []⟩], []⟩,
    { clause := "9.11.3.37", figure := "S-NSSAI value", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.37", content := [] }, ⟨"S-NSSAI value", [⟨"Mapped HPLMN SST", 1, []⟩], []⟩,
    { clause := "9.11.3.37", figure := "S-NSSAI value", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondValuesMayBeSo.watch : Watch mmSecondValuesMayBeSo where read := mmCheckedBy mmSecondMayRows

def mmSecondMeanings1 : List SmMeaning :=
  smFlags "9.11.3.18A" "CAG entry" [("CAGonly", "the UE may reach 5GS in this PLMN through CAG cells only")] ++
  smIf "9.11.3.18A" "CAG entry" (.count "CAG-ID" 0 0) "no CAG-ID is allowed for this PLMN" ++
  [⟨"9.11.3.18A", "CAG entry", .not (.count "CAG-ID" 0 0), "no CAG-ID is allowed for this PLMN", false⟩] ++
  smWhole "9.11.3.18A" "CAG-ID" "the CAG-ID is coded as the CAG-Identifier of 23.003" ++
  smWhole "9.11.3.18A" "CAG entry" "the MCC is coded as E.212 annex A says" ++
  smValues "9.11.3.18B" "9.11.3.18B" "Data type" [(0, "the data is control plane user data"), (1, "the data is an SMS message"),
    (2, "the data is a location services message")] ++
  smValues "9.11.3.18B" "9.11.3.18B" "PDU session identity or bits 1 to 3" [(0, "no PDU session identity is assigned"), (1, "the PDU session identity is 1"),
    (2, "the PDU session identity is 2"), (3, "the PDU session identity is 3"), (4, "the PDU session identity is 4"), (5, "the PDU session identity is 5"),
    (6, "the PDU session identity is 6"), (7, "the PDU session identity is 7")] (.is "Data type" 0) ++
  smValues "9.11.3.18B" "9.11.3.18B" "DDX" [(0, "nothing is said of the data expected after this uplink data"),
    (1, "no more data is expected in either direction after this uplink data"),
    (2, "one downlink transmission and no more uplink is expected after this uplink data")] (.all [fromUe, (.among "Data type" [0, 2])]) ++
  smFlags "9.11.3.18C" "ciphering data set" [("E-UTRA 1-1", "the data set applies to E-UTRA positioning SIB type 1-1"),
    ("E-UTRA 1-2", "the data set applies to E-UTRA positioning SIB type 1-2"), ("E-UTRA 1-3", "the data set applies to E-UTRA positioning SIB type 1-3"),
    ("E-UTRA 1-4", "the data set applies to E-UTRA positioning SIB type 1-4"), ("E-UTRA 1-5", "the data set applies to E-UTRA positioning SIB type 1-5"),
    ("E-UTRA 1-6", "the data set applies to E-UTRA positioning SIB type 1-6"), ("E-UTRA 1-7", "the data set applies to E-UTRA positioning SIB type 1-7"),
    ("E-UTRA 1-8", "the data set applies to E-UTRA positioning SIB type 1-8"), ("E-UTRA 2-1", "the data set applies to E-UTRA positioning SIB type 2-1"),
    ("E-UTRA 2-2", "the data set applies to E-UTRA positioning SIB type 2-2"), ("E-UTRA 2-3", "the data set applies to E-UTRA positioning SIB type 2-3"),
    ("E-UTRA 2-4", "the data set applies to E-UTRA positioning SIB type 2-4"), ("E-UTRA 2-5", "the data set applies to E-UTRA positioning SIB type 2-5"),
    ("E-UTRA 2-6", "the data set applies to E-UTRA positioning SIB type 2-6"), ("E-UTRA 2-7", "the data set applies to E-UTRA positioning SIB type 2-7"),
    ("E-UTRA 2-8", "the data set applies to E-UTRA positioning SIB type 2-8"), ("E-UTRA 2-9", "the data set applies to E-UTRA positioning SIB type 2-9"),
    ("E-UTRA 2-10", "the data set applies to E-UTRA positioning SIB type 2-10"), ("E-UTRA 2-11", "the data set applies to E-UTRA positioning SIB type 2-11"),
    ("E-UTRA 2-12", "the data set applies to E-UTRA positioning SIB type 2-12"), ("E-UTRA 2-13", "the data set applies to E-UTRA positioning SIB type 2-13"),
    ("E-UTRA 2-14", "the data set applies to E-UTRA positioning SIB type 2-14"), ("E-UTRA 2-15", "the data set applies to E-UTRA positioning SIB type 2-15"),
    ("E-UTRA 2-16", "the data set applies to E-UTRA positioning SIB type 2-16"), ("E-UTRA 2-17", "the data set applies to E-UTRA positioning SIB type 2-17"),
    ("E-UTRA 2-18", "the data set applies to E-UTRA positioning SIB type 2-18"), ("E-UTRA 2-19", "the data set applies to E-UTRA positioning SIB type 2-19"),
    ("E-UTRA 2-20", "the data set applies to E-UTRA positioning SIB type 2-20"), ("E-UTRA 2-21", "the data set applies to E-UTRA positioning SIB type 2-21"),
    ("E-UTRA 2-22", "the data set applies to E-UTRA positioning SIB type 2-22"), ("E-UTRA 2-23", "the data set applies to E-UTRA positioning SIB type 2-23"),
    ("E-UTRA 2-24", "the data set applies to E-UTRA positioning SIB type 2-24"), ("E-UTRA 2-25", "the data set applies to E-UTRA positioning SIB type 2-25"),
    ("E-UTRA 3-1", "the data set applies to E-UTRA positioning SIB type 3-1"), ("E-UTRA 4-1", "the data set applies to E-UTRA positioning SIB type 4-1"),
    ("E-UTRA 5-1", "the data set applies to E-UTRA positioning SIB type 5-1"), ("E-UTRA 1-9", "the data set applies to E-UTRA positioning SIB type 1-9"),
    ("E-UTRA 1-10", "the data set applies to E-UTRA positioning SIB type 1-10"), ("E-UTRA 2-17a", "the data set applies to E-UTRA positioning SIB type 2-17a"),
    ("E-UTRA 2-18a", "the data set applies to E-UTRA positioning SIB type 2-18a"), ("E-UTRA 2-20a", "the data set applies to E-UTRA positioning SIB type 2-20a"),
    ("E-UTRA 2-26", "the data set applies to E-UTRA positioning SIB type 2-26"), ("E-UTRA 2-27", "the data set applies to E-UTRA positioning SIB type 2-27"),
    ("E-UTRA 1-11", "the data set applies to E-UTRA positioning SIB type 1-11"), ("E-UTRA 1-12", "the data set applies to E-UTRA positioning SIB type 1-12")] ++
  smFlags "9.11.3.18C" "ciphering data set" [("NR 1-1", "the data set applies to NR positioning SIB type 1-1"),
    ("NR 1-2", "the data set applies to NR positioning SIB type 1-2"), ("NR 1-3", "the data set applies to NR positioning SIB type 1-3"),
    ("NR 1-4", "the data set applies to NR positioning SIB type 1-4"), ("NR 1-5", "the data set applies to NR positioning SIB type 1-5"),
    ("NR 1-6", "the data set applies to NR positioning SIB type 1-6"), ("NR 1-7", "the data set applies to NR positioning SIB type 1-7"),
    ("NR 1-8", "the data set applies to NR positioning SIB type 1-8"), ("NR 2-1", "the data set applies to NR positioning SIB type 2-1"),
    ("NR 2-2", "the data set applies to NR positioning SIB type 2-2"), ("NR 2-3", "the data set applies to NR positioning SIB type 2-3"),
    ("NR 2-4", "the data set applies to NR positioning SIB type 2-4"), ("NR 2-5", "the data set applies to NR positioning SIB type 2-5"),
    ("NR 2-6", "the data set applies to NR positioning SIB type 2-6"), ("NR 2-7", "the data set applies to NR positioning SIB type 2-7"),
    ("NR 2-8", "the data set applies to NR positioning SIB type 2-8"), ("NR 2-9", "the data set applies to NR positioning SIB type 2-9"),
    ("NR 2-10", "the data set applies to NR positioning SIB type 2-10"), ("NR 2-11", "the data set applies to NR positioning SIB type 2-11"),
    ("NR 2-12", "the data set applies to NR positioning SIB type 2-12"), ("NR 2-13", "the data set applies to NR positioning SIB type 2-13"),
    ("NR 2-14", "the data set applies to NR positioning SIB type 2-14"), ("NR 2-15", "the data set applies to NR positioning SIB type 2-15"),
    ("NR 2-16", "the data set applies to NR positioning SIB type 2-16"), ("NR 2-17", "the data set applies to NR positioning SIB type 2-17"),
    ("NR 2-18", "the data set applies to NR positioning SIB type 2-18"), ("NR 2-19", "the data set applies to NR positioning SIB type 2-19"),
    ("NR 2-20", "the data set applies to NR positioning SIB type 2-20"), ("NR 2-21", "the data set applies to NR positioning SIB type 2-21"),
    ("NR 2-22", "the data set applies to NR positioning SIB type 2-22"), ("NR 2-23", "the data set applies to NR positioning SIB type 2-23"),
    ("NR 3-1", "the data set applies to NR positioning SIB type 3-1"), ("NR 4-1", "the data set applies to NR positioning SIB type 4-1"),
    ("NR 5-1", "the data set applies to NR positioning SIB type 5-1"), ("NR 6-1", "the data set applies to NR positioning SIB type 6-1"),
    ("NR 6-2", "the data set applies to NR positioning SIB type 6-2"), ("NR 6-3", "the data set applies to NR positioning SIB type 6-3"),
    ("NR 6-4", "the data set applies to NR positioning SIB type 6-4"), ("NR 6-5", "the data set applies to NR positioning SIB type 6-5"),
    ("NR 6-6", "the data set applies to NR positioning SIB type 6-6"), ("NR 1-9", "the data set applies to NR positioning SIB type 1-9"),
    ("NR 1-10", "the data set applies to NR positioning SIB type 1-10"), ("NR 2-24", "the data set applies to NR positioning SIB type 2-24"),
    ("NR 2-25", "the data set applies to NR positioning SIB type 2-25"), ("NR 2-17a", "the data set applies to NR positioning SIB type 2-17a"),
    ("NR 2-18a", "the data set applies to NR positioning SIB type 2-18a"), ("NR 2-20a", "the data set applies to NR positioning SIB type 2-20a"),
    ("NR 2-26", "the data set applies to NR positioning SIB type 2-26"), ("NR 2-27", "the data set applies to NR positioning SIB type 2-27"),
    ("NR 1-11", "the data set applies to NR positioning SIB type 1-11"), ("NR 1-12", "the data set applies to NR positioning SIB type 1-12"),
    ("NR 6-7", "the data set applies to NR positioning SIB type 6-7"), ("NR 7-1", "the data set applies to NR positioning SIB type 7-1"),
    ("NR 7-2", "the data set applies to NR positioning SIB type 7-2"), ("NR 7-3", "the data set applies to NR positioning SIB type 7-3"),
    ("NR 7-4", "the data set applies to NR positioning SIB type 7-4")] ++
  smIf "9.11.3.18C" "ciphering data set" (.is "E-UTRA posSIB length" 0) "no E-UTRA positioning SIB types are given" ++
  [⟨"9.11.3.18C", "ciphering data set", .not (.is "E-UTRA posSIB length" 0), "no E-UTRA positioning SIB types are given", false⟩] ++
  smIf "9.11.3.18C" "ciphering data set" (.is "NR posSIB length" 0) "no NR positioning SIB types are given" ++
  [⟨"9.11.3.18C", "ciphering data set", .not (.is "NR posSIB length" 0), "no NR positioning SIB types are given", false⟩]
def mmSecondMeanings2 : List SmMeaning :=
  smWhole "9.11.3.18C" "ciphering data set" "the validity start time is UTC, coded as octets 2 to 6 of the Time zone and time of 24.008" ++
  smWhole "9.11.3.18C" "ciphering data set" "the validity duration counts minutes from the start time" ++
  smIf "9.11.3.18C" "ciphering data set" (.is "TAIs list" 0) "the data set applies in the whole serving PLMN" ++
  [⟨"9.11.3.18C", "ciphering data set", .not (.is "TAIs list" 0), "the data set applies in the whole serving PLMN", false⟩] ++
  smValues "9.11.3.18D" "9.11.3.18D" "Control plane service type value" [(0, "the request is mobile originating"), (1, "the request is mobile terminating"),
    (2, "the request is for emergency services"), (3, "the request is for an emergency services fallback")] ++
  smWhole "9.11.3.19" "9.11.3.19" "it is coded as 10.5.3.12 of 24.008" ++
  smFlags "9.11.3.20" "9.11.3.20" [("Switch off", "the UE is switching off")] fromUe ++
  smFlags "9.11.3.20" "9.11.3.20" [("Re-registration required", "the UE has to register again")] fromNetwork ++
  smValues "9.11.3.20" "9.11.3.20" "Access type" [(1, "the de-registration is for 3GPP access"), (2, "the de-registration is for non-3GPP access"),
    (3, "the de-registration is for both accesses")] ++
  smWhole "9.11.3.23" "9.11.3.23" "it is coded as 10.5.3.13 of 24.008" ++
  smWhole "9.11.3.23A" "9.11.3.23A" "it is coded as 9.9.2.1 of 24.301" ++
  smWhole "9.11.3.24" "9.11.3.24" "the container holds an EPS NAS message of 24.301" ++
  smWhole "9.11.3.25" "9.11.3.25" "it is coded as 9.9.3.23 of 24.301" ++
  smWhole "9.11.3.26" "9.11.3.26" "it is coded as 9.9.3.37A of 24.301"
def mmSecondMeanings3 : List SmMeaning :=
  smWhole "9.11.3.26A" "9.11.3.26A" "it is coded as 10.5.5.32 of 24.008" ++
  smWhole "9.11.3.28" "9.11.3.28" "it is coded as 10.5.5.10 of 24.008" ++
  smWhole "9.11.3.29" "DNN with its length" "the DNN is the length and value part of a DNN element of 9.11.2.1B" ++
  smWhole "9.11.3.30" "LADN" "the DNN is the value part of a DNN element of 9.11.2.1B" ++
  smWhole "9.11.3.30" "LADN" "the tracking areas are given by the length and value part of an element of 9.11.3.9" ++
  smFlags "9.11.3.31" "9.11.3.31" [("RAAI", "the whole PLMN is allocated as registration area")] fromNetwork ++
  smFlags "9.11.3.31" "9.11.3.31" [("SPRTI", "the strictly periodic registration timer is supported")] ++
  smValues "9.11.3.31A" "9.11.3.31A" "MA PDU session information value" [(0, "nothing is said of the PDU session"),
    (1, "the network may upgrade the PDU session to an MA PDU session")] ++
  smWhole "9.11.3.31B" "mapped S-NSSAI" "the mapped SST is that of an S-NSSAI of the HPLMN, coded as 23.003 says" ++
  smIf "9.11.3.31B" "mapped S-NSSAI" (.present "Mapped HPLMN SD") "the mapped SD is that of an S-NSSAI of the HPLMN, coded as 23.003 says" ++
  smWhole "9.11.3.31C" "9.11.3.31C" "it is coded as 10.5.1.6 of 24.008" ++
  smValues "9.11.3.32" "9.11.3.32" "TSC" [(0, "the key set identifier is that of a native security context"),
    (1, "the key set identifier is that of a mapped security context")] (.not (.is "NAS key set identifier" 7)) ++
  smIf "9.11.3.32" "9.11.3.32" (.is "NAS key set identifier" 7) "no key is available" ++
  [⟨"9.11.3.32", "9.11.3.32", .not (.is "NAS key set identifier" 7), "no key is available", false⟩]
def mmSecondMeanings4 : List SmMeaning :=
  smWhole "9.11.3.33" "9.11.3.33" "the container holds a plain REGISTRATION REQUEST, DEREGISTRATION REQUEST or SERVICE REQUEST, or the non-cleartext IEs of a CONTROL PLANE SERVICE REQUEST" ++
  smValues "9.11.3.34" "9.11.3.34" "Type of ciphering algorithm" [(0, "the ciphering algorithm is 5G-EA0"), (1, "the ciphering algorithm is 128-5G-EA1"),
    (2, "the ciphering algorithm is 128-5G-EA2"), (3, "the ciphering algorithm is 128-5G-EA3"), (4, "the ciphering algorithm is 5G-EA4"),
    (5, "the ciphering algorithm is 5G-EA5"), (6, "the ciphering algorithm is 5G-EA6"), (7, "the ciphering algorithm is 5G-EA7")] ++
  smValues "9.11.3.34" "9.11.3.34" "Type of integrity protection algorithm" [(0, "the integrity protection algorithm is 5G-IA0"),
    (1, "the integrity protection algorithm is 128-5G-IA1"), (2, "the integrity protection algorithm is 128-5G-IA2"),
    (3, "the integrity protection algorithm is 128-5G-IA3"), (4, "the integrity protection algorithm is 5G-IA4"),
    (5, "the integrity protection algorithm is 5G-IA5"), (6, "the integrity protection algorithm is 5G-IA6"), (7, "the integrity protection algorithm is 5G-IA7")] ++
  smWhole "9.11.3.35" "9.11.3.35" "it is coded as 10.5.3.5a of 24.008" ++
  smFlags "9.11.3.36" "9.11.3.36" [("NSSCI", "the network slicing subscription has changed")] fromNetwork ++
  smFlags "9.11.3.36" "9.11.3.36" [("DCNI", "the requested NSSAI comes from the default configured NSSAI")] fromUe ++
  smWhole "9.11.3.36A" "9.11.3.36A" "it is coded as 10.5.5.37 of 24.008" ++
  smWhole "9.11.3.37" "S-NSSAI value" "SST and SD are coded as 23.003 says" ++
  smIf "9.11.3.37" "S-NSSAI value" (.present "Mapped HPLMN SST") "the mapped HPLMN SST is that of an S-NSSAI of the HPLMN to which the SST is mapped" ++
  smIf "9.11.3.37" "S-NSSAI value" (.present "Mapped HPLMN SD") "the mapped HPLMN SD is that of an S-NSSAI of the HPLMN to which the SD is mapped" ++
  smWhole "9.11.3.37" "9.11.3.37" "each S-NSSAI value is the length and value part of an element of 9.11.2.8" ++
  smValues "9.11.3.37A" "9.11.3.37A" "NSSAI inclusion mode" [(0, "the NSSAI inclusion mode is A"), (1, "the NSSAI inclusion mode is B"),
    (2, "the NSSAI inclusion mode is C"), (3, "the NSSAI inclusion mode is D")]
def mmSecondMeanings : List SmMeaning := mmSecondMeanings1 ++ mmSecondMeanings2 ++ mmSecondMeanings3 ++ mmSecondMeanings4

/-- What the values of an element of 24.501 9.11.3.18A to 9.11.3.37A stand for is so when a node writes it: a flag says what it names, a value what its table gives it,
an identifier what follows it, and a field that another specification codes is coded as that one says. A value that says the contrary makes the fact not so. -/
abbrev mmSecondMeanWhatTheTextSays : Rule (MmMeant mmSecondMeanings) where
  sources := [⟨"24.501", "9.11.3.18A"⟩, ⟨"24.501", "9.11.3.18B"⟩, ⟨"24.501", "9.11.3.18C"⟩, ⟨"24.501", "9.11.3.18D"⟩, ⟨"24.501", "9.11.3.19"⟩, ⟨"24.501", "9.11.3.20"⟩, ⟨"24.501", "9.11.3.23"⟩, ⟨"24.501", "9.11.3.23A"⟩, ⟨"24.501", "9.11.3.24"⟩, ⟨"24.501", "9.11.3.25"⟩, ⟨"24.501", "9.11.3.26"⟩, ⟨"24.501", "9.11.3.26A"⟩, ⟨"24.501", "9.11.3.28"⟩, ⟨"24.501", "9.11.3.29"⟩, ⟨"24.501", "9.11.3.30"⟩, ⟨"24.501", "9.11.3.31"⟩, ⟨"24.501", "9.11.3.31A"⟩, ⟨"24.501", "9.11.3.31B"⟩, ⟨"24.501", "9.11.3.31C"⟩, ⟨"24.501", "9.11.3.32"⟩, ⟨"24.501", "9.11.3.33"⟩, ⟨"24.501", "9.11.3.34"⟩, ⟨"24.501", "9.11.3.35"⟩, ⟨"24.501", "9.11.3.36"⟩, ⟨"24.501", "9.11.3.36A"⟩, ⟨"24.501", "9.11.3.37"⟩, ⟨"24.501", "9.11.3.37A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.meaning ∈ mmSecondMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"9.11.3.24", "9.11.3.24", .yes, "the container holds an EPS NAS message of 24.301", true⟩, true⟩
  broken := ⟨⟨"9.11.3.24", "9.11.3.24", .yes, "the container holds an EPS NAS message of 24.301", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondMeanWhatTheTextSays.watch : Watch mmSecondMeanWhatTheTextSays where read := mmMeantBy mmSecondMeanings

def mmSecondUnusedValues : List SmUnusedValue := [
  ⟨"9.11.3.18D", "Control plane service type value", [4, 5, 6, 7], 0, some false⟩]

/-- A receiver takes a value that the text leaves unused in an element of 24.501 9.11.3.18A to 9.11.3.37A as the text says. 9.11.3.18D: Control plane service type
value, an unused value taken by the network as 0. -/
abbrev mmSecondUnusedValuesAreTakenAsTold : Rule (MmTaken mmSecondUnusedValues) where
  sources := [⟨"24.501", "9.11.3.18D"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.unused.isSome = true
  demands x := x.unused.map (·.taken) = some x.taken
  respected := ⟨false, "9.11.3.18D", "Control plane service type value", 4, 0⟩
  broken := ⟨false, "9.11.3.18D", "Control plane service type value", 4, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondUnusedValuesAreTakenAsTold.watch : Watch mmSecondUnusedValuesAreTakenAsTold where read := mmTakenBy mmSecondUnusedValues

def mmSecondNodesDeedRows : List SmDeedRow := [
  ("ignores the data type of the CIoT small data container", "spare value of it", true),
  ("ignores the MA PDU session information value", "spare value of it", true),
  ("lets the TSC flag count", "NAS key set identifier 7", false),
  ("stores the complete NSSAI", "as many S-NSSAI values as this NSSAI may hold, or fewer", true)]

/-- A node does with the elements of 24.501 9.11.3.18A to 9.11.3.37A what their clauses say. 9.11.3.18B: ignores the data type of the CIoT small data container (spare
value of it); 9.11.3.31A: ignores the MA PDU session information value (spare value of it); 9.11.3.32: never lets the TSC flag count (NAS key set identifier 7);
9.11.3.37: stores the complete NSSAI (as many S-NSSAI values as this NSSAI may hold, or fewer). -/
abbrev mmSecondNodesTreatThemAsTold : Rule (SmTreated (smDeedsOf mmSecondNodesDeedRows)) where
  sources := [⟨"24.501", "9.11.3.18B"⟩, ⟨"24.501", "9.11.3.31A"⟩, ⟨"24.501", "9.11.3.32"⟩, ⟨"24.501", "9.11.3.37"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (x.wanted mmSecondNodesDeedRows).isSome = true
  demands x := x.wanted mmSecondNodesDeedRows = some x.done
  respected := ⟨true, "ignores the data type of the CIoT small data container", "spare value of it", true⟩
  broken := ⟨true, "ignores the data type of the CIoT small data container", "spare value of it", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondNodesTreatThemAsTold.watch : Watch mmSecondNodesTreatThemAsTold where read := mmTreatedBy none (smDeedsOf mmSecondNodesDeedRows)

def mmSecondNetworkDeedRows : List SmDeedRow := [
  ("considers the first 8 LADN DNN values", "more than 8 in a LADN indication", true),
  ("uses what follows the first 8 LADN DNN values", "more than 8 in a LADN indication", false)]

/-- The network does with the elements of 24.501 9.11.3.18A to 9.11.3.37A what their clauses say. 9.11.3.29: considers the first 8 LADN DNN values (more than 8 in a
LADN indication), never uses what follows the first 8 LADN DNN values (more than 8 in a LADN indication). -/
abbrev mmSecondNetworkTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmSecondNetworkDeedRows)) where
  sources := [⟨"24.501", "9.11.3.29"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.byUe = false ∧ (x.wanted mmSecondNetworkDeedRows).isSome = true
  demands x := x.wanted mmSecondNetworkDeedRows = some x.done
  respected := ⟨false, "considers the first 8 LADN DNN values", "more than 8 in a LADN indication", true⟩
  broken := ⟨false, "considers the first 8 LADN DNN values", "more than 8 in a LADN indication", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondNetworkTreatsThemAsTold.watch : Watch mmSecondNetworkTreatsThemAsTold where read := mmTreatedBy (some false) (smDeedsOf mmSecondNetworkDeedRows)

def mmSecondUeDeedRows : List SmDeedRow := [
  ("stores the complete list of ciphering data sets", "16 at most in it", true),
  ("stores the first 16 of the list of ciphering data sets", "more than 16 in it", true),
  ("uses what follows the first 16 of the list of ciphering data sets", "more than 16 in it", false),
  ("ignores the unassigned bits of the positioning SIB types", "unassigned bit received set", true),
  ("takes a positioning SIB type bit that is not included as zero", "shorter list of positioning SIB types received", true),
  ("stores the complete LADN information", "8 at most in it", true),
  ("stores the first 8 of the LADN information", "more than 8 in it", true),
  ("uses what follows the first 8 of the LADN information", "more than 8 in it", false),
  ("stores the first 8 S-NSSAI values of the allowed NSSAI", "more than 8 in it", true),
  ("uses what follows the first 8 S-NSSAI values of the allowed NSSAI", "more than 8 in it", false),
  ("stores the first 16 S-NSSAI values of the configured or pending NSSAI", "more than 16 in it", true),
  ("uses what follows the first 16 S-NSSAI values of the configured or pending NSSAI", "more than 16 in it", false)]

/-- A UE does with the elements of 24.501 9.11.3.18A to 9.11.3.37A what their clauses say. 9.11.3.18C: stores the complete list of ciphering data sets (16 at most in
it), stores the first 16 of the list of ciphering data sets (more than 16 in it), never uses what follows the first 16 of the list of ciphering data sets (more than 16
in it), ignores the unassigned bits of the positioning SIB types (unassigned bit received set), takes a positioning SIB type bit that is not included as zero (shorter
list of positioning SIB types received); 9.11.3.30: stores the complete LADN information (8 at most in it), stores the first 8 of the LADN information (more than 8 in
it), never uses what follows the first 8 of the LADN information (more than 8 in it); 9.11.3.37: stores the first 8 S-NSSAI values of the allowed NSSAI (more than 8 in
it), never uses what follows the first 8 S-NSSAI values of the allowed NSSAI (more than 8 in it), stores the first 16 S-NSSAI values of the configured or pending NSSAI
(more than 16 in it), never uses what follows the first 16 S-NSSAI values of the configured or pending NSSAI (more than 16 in it). -/
abbrev mmSecondUeTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmSecondUeDeedRows)) where
  sources := [⟨"24.501", "9.11.3.18C"⟩, ⟨"24.501", "9.11.3.30"⟩, ⟨"24.501", "9.11.3.37"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmSecondUeDeedRows).isSome = true
  demands x := x.wanted mmSecondUeDeedRows = some x.done
  respected := ⟨true, "stores the complete list of ciphering data sets", "16 at most in it", true⟩
  broken := ⟨true, "stores the complete list of ciphering data sets", "16 at most in it", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmSecondUeTreatsThemAsTold.watch : Watch mmSecondUeTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmSecondUeDeedRows)

end FiveG.Nas
