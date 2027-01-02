import FiveG.Nas.Elements.MmFigures

/-! The elements common to both protocols (24.501 9.11.2): how a node writes them, what their values mean, as what a receiver takes a value that is not used, and what a node does with them,
as tables read by one rule each. The figures and the lengths are in `MmFigures.lean`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

def mmCommonFigureClauses : List String := [
  "9.11.2.1", "9.11.2.1A", "9.11.2.1B", "9.11.2.2", "9.11.2.6", "9.11.2.7", "9.11.2.8", "9.11.2.9", "9.11.2.10", "9.11.2.11", "9.11.2.12", "9.11.2.13", "9.11.2.14",
  "9.11.2.15", "9.11.2.17", "9.11.2.18"]
/-- An element common to both protocols (24.501 9.11.2) follows its figure to its last octet: each field in its place, a field that a flag, a type or a length announces
there and no other, each list as long as its number or its length says, and each entry as long as its own length says. -/
abbrev mmCommonFollowTheirFigure : Rule (MmWritten mmCommonTable) where
  sources := [⟨"24.501", "9.11.2.1"⟩, ⟨"24.501", "9.11.2.1A"⟩, ⟨"24.501", "9.11.2.1B"⟩, ⟨"24.501", "9.11.2.2"⟩, ⟨"24.501", "9.11.2.6"⟩, ⟨"24.501", "9.11.2.7"⟩, ⟨"24.501", "9.11.2.8"⟩, ⟨"24.501", "9.11.2.9"⟩, ⟨"24.501", "9.11.2.10"⟩, ⟨"24.501", "9.11.2.11"⟩, ⟨"24.501", "9.11.2.12"⟩, ⟨"24.501", "9.11.2.13"⟩, ⟨"24.501", "9.11.2.14"⟩, ⟨"24.501", "9.11.2.15"⟩, ⟨"24.501", "9.11.2.17"⟩, ⟨"24.501", "9.11.2.18"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := mmCommonFigureClauses.contains x.seen.clause = true
  demands x := x.follows = true
  respected := ⟨{ byUe := false, clause := "9.11.2.7", content := [5] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.2.7", content := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmCommonFollowTheirFigure.watch : Watch mmCommonFollowTheirFigure where read := mmWrittenOf mmCommonTable

/-- The value part of an element common to both protocols (24.501 9.11.2) is no shorter and no longer than its clause allows, without the IEI and the length octets. -/
abbrev mmCommonLengthsAreInRange : Rule (MmWritten mmCommonTable) where
  sources := [⟨"24.501", "9.11.2.1"⟩, ⟨"24.501", "9.11.2.1A"⟩, ⟨"24.501", "9.11.2.1B"⟩, ⟨"24.501", "9.11.2.2"⟩, ⟨"24.501", "9.11.2.6"⟩, ⟨"24.501", "9.11.2.7"⟩, ⟨"24.501", "9.11.2.8"⟩, ⟨"24.501", "9.11.2.9"⟩, ⟨"24.501", "9.11.2.10"⟩, ⟨"24.501", "9.11.2.11"⟩, ⟨"24.501", "9.11.2.12"⟩, ⟨"24.501", "9.11.2.13"⟩, ⟨"24.501", "9.11.2.14"⟩, ⟨"24.501", "9.11.2.15"⟩, ⟨"24.501", "9.11.2.17"⟩, ⟨"24.501", "9.11.2.18"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.bounds.isSome = true
  demands x := ∀ b ∈ x.bounds, b.1 ≤ x.seen.content.length ∧ x.seen.content.length ≤ b.2
  respected := ⟨{ byUe := false, clause := "9.11.2.7", content := [5] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.2.7", content := [5, 6] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmCommonLengthsAreInRange.watch : Watch mmCommonLengthsAreInRange where read := mmWrittenOf mmCommonTable

/-- Every spare bit and every spare octet of an element common to both protocols (24.501 9.11.2) that follows its figure is 0, in the element and in each entry inside
it. -/
abbrev mmCommonSpareBitsAreZero : Rule (MmWritten mmCommonTable) where
  sources := [⟨"24.501", "9.11.2.1A"⟩, ⟨"24.501", "9.11.2.6"⟩, ⟨"24.501", "9.11.2.9"⟩, ⟨"24.501", "9.11.2.14"⟩, ⟨"24.501", "9.11.2.17"⟩, ⟨"24.501", "9.11.2.18"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.follows = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := ⟨{ byUe := false, clause := "9.11.2.18", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.2.18", content := [3] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmCommonSpareBitsAreZero.watch : Watch mmCommonSpareBitsAreZero where read := mmWrittenOf mmCommonTable

def mmCommonRows : List SmValueRow := [
  { clause := "9.11.2.1A", figure := "9.11.2.1A", holds := (.among "Access type" [1, 2]) },
  { clause := "9.11.2.6", figure := "9.11.2.6", holds := (.all [(.atMost "Type of ciphering algorithm" 7), (.atMost "Type of integrity protection algorithm" 7)]) },
  { clause := "9.11.2.6", figure := "9.11.2.6", holds := (.not (.is "Key set identifier in 5G" 7)) },
  { clause := "9.11.2.8", figure := "9.11.2.8", given := (.all [(.present "Mapped HPLMN SD"), (.known (fact "giving an SST that has no valid SD together with a mapped HPLMN SST and SD"))]), holds := (.is "SD" 16777215) },
  { clause := "9.11.2.8", figure := "9.11.2.8", given := (.known (fact "giving only an S-NSSAI of the HPLMN or of the subscribed SNPN")), holds := (.not (.present "Mapped HPLMN SST")) },
  { clause := "9.11.2.9", figure := "9.11.2.9", holds := (.all [(.atMost "Type of ciphering algorithm" 7), (.atMost "Type of integrity protection algorithm" 7)]) },
  { clause := "9.11.2.9", figure := "9.11.2.9", holds := (.not (.is "Key set identifier in 5G" 7)) },
  { clause := "9.11.2.10", figure := "service-level-AA parameter", given := (.is "Type of service-level-AA parameter" 64), holds := (.is "Type of what follows the payload type" 112) },
  { clause := "9.11.2.14", figure := "9.11.2.14", holds := (.all [(.atMost "SLAR" 2), (.atMost "C2AR" 2)]) },
  { clause := "9.11.2.17", figure := "9.11.2.17", holds := (.is "SLAPI" 1) }]

/-- A node writes the elements common to both protocols (24.501 9.11.2) with the values that their clauses demand. 9.11.2.1A: an access type 1 or 2, never a reserved
one; 9.11.2.6: no reserved algorithm value, no key set identifier 7, which the network does not send; 9.11.2.8: for an SST without a valid SD sent with a mapped SST and
SD, the SD value that says that there is none, no mapped SST or SD when only an S-NSSAI of the HPLMN or of the subscribed SNPN is given; 9.11.2.9: no reserved algorithm
value, no key set identifier 7, which the network does not send; 9.11.2.10: a payload type at once followed by its payload; 9.11.2.14: no reserved SLAR or C2AR value;
9.11.2.17: no reserved SLAPI of 0. -/
abbrev mmCommonValuesAsDemanded : Rule (SmChecked mmCommonRows) where
  sources := [⟨"24.501", "9.11.2.1A"⟩, ⟨"24.501", "9.11.2.6"⟩, ⟨"24.501", "9.11.2.8"⟩, ⟨"24.501", "9.11.2.9"⟩, ⟨"24.501", "9.11.2.10"⟩, ⟨"24.501", "9.11.2.14"⟩, ⟨"24.501", "9.11.2.17"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ mmCommonRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.2.1A", content := [] }, ⟨"9.11.2.1A", [⟨"Access type", 1, []⟩], []⟩,
    { clause := "9.11.2.1A", figure := "9.11.2.1A", holds := (.among "Access type" [1, 2]) }⟩
  broken := ⟨{ byUe := false, clause := "9.11.2.1A", content := [] }, ⟨"9.11.2.1A", [⟨"Access type", 3, []⟩], []⟩,
    { clause := "9.11.2.1A", figure := "9.11.2.1A", holds := (.among "Access type" [1, 2]) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmCommonValuesAsDemanded.watch : Watch mmCommonValuesAsDemanded where read := mmCheckedBy mmCommonRows

def mmCommonMayRows : List SmValueRow := [
  { clause := "9.11.2.8", figure := "9.11.2.8", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }]

/-- A node may write in the elements common to both protocols (24.501 9.11.2) what their clauses allow. 9.11.2.8: a mapped SD with a mapped SST. -/
abbrev mmCommonValuesMayBeSo : Rule (SmChecked mmCommonMayRows) where
  sources := [⟨"24.501", "9.11.2.8"⟩]
  strength := .may
  actors := ["UE", "network"]
  applies x := x.row ∈ mmCommonMayRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.2.8", content := [] }, ⟨"9.11.2.8", [⟨"Mapped HPLMN SST", 1, []⟩, ⟨"Mapped HPLMN SD", 1, []⟩], []⟩,
    { clause := "9.11.2.8", figure := "9.11.2.8", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }⟩
  broken := ⟨{ byUe := false, clause := "9.11.2.8", content := [] }, ⟨"9.11.2.8", [⟨"Mapped HPLMN SST", 1, []⟩], []⟩,
    { clause := "9.11.2.8", figure := "9.11.2.8", given := (.present "Mapped HPLMN SST"), holds := (.present "Mapped HPLMN SD") }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmCommonValuesMayBeSo.watch : Watch mmCommonValuesMayBeSo where read := mmCheckedBy mmCommonMayRows

def mmCommonMeanings1 : List SmMeaning :=
  smWhole "9.11.2.1" "9.11.2.1" "its value is coded as the LCS application wants" ++
  smValues "9.11.2.1A" "9.11.2.1A" "Access type" [(1, "what is pending is to be sent over 3GPP access"), (2, "what is pending is to be sent over non-3GPP access")] ++
  smWhole "9.11.2.1B" "9.11.2.1B" "the DNN value is an APN as 23.003 defines it" ++
  smWhole "9.11.2.2" "9.11.2.2" "the content is an EAP message as RFC 3748 specifies it" ++
  smWhole "9.11.2.3" "9.11.2.3" "it is coded as 10.5.7.3 of 24.008" ++
  smWhole "9.11.2.4" "9.11.2.4" "it is coded as 10.5.7.4 of 24.008" ++
  smWhole "9.11.2.5" "9.11.2.5" "it is coded as 10.5.7.4a of 24.008" ++
  smValues "9.11.2.6" "9.11.2.6" "Type of ciphering algorithm" [(0, "the ciphering algorithm is 5G-EA0"), (1, "the ciphering algorithm is 128-5G-EA1"),
    (2, "the ciphering algorithm is 128-5G-EA2"), (3, "the ciphering algorithm is 128-5G-EA3"), (4, "the ciphering algorithm is 5G-EA4"),
    (5, "the ciphering algorithm is 5G-EA5"), (6, "the ciphering algorithm is 5G-EA6"), (7, "the ciphering algorithm is 5G-EA7")] ++
  smValues "9.11.2.6" "9.11.2.6" "Type of integrity protection algorithm" [(0, "the integrity protection algorithm is 5G-IA0"),
    (1, "the integrity protection algorithm is 128-5G-IA1"), (2, "the integrity protection algorithm is 128-5G-IA2"),
    (3, "the integrity protection algorithm is 128-5G-IA3"), (4, "the integrity protection algorithm is 5G-IA4"),
    (5, "the integrity protection algorithm is 5G-IA5"), (6, "the integrity protection algorithm is 5G-IA6"), (7, "the integrity protection algorithm is 5G-IA7")] ++
  smValues "9.11.2.6" "9.11.2.6" "TSC" [(0, "the key set identifier is that of a native security context"),
    (1, "the key set identifier is that of a mapped security context")] ++
  smFlags "9.11.2.6" "9.11.2.6" [("KACF", "the network has calculated a new KAMF")] ++
  smWhole "9.11.2.6" "9.11.2.6" "the message authentication code is coded as 9.8 says" ++
  smWhole "9.11.2.6" "9.11.2.6" "the sequence number is coded as 9.10 says" ++
  smWhole "9.11.2.7" "9.11.2.7" "the sequence number is coded as 9.10 says"
def mmCommonMeanings2 : List SmMeaning :=
  smWhole "9.11.2.8" "9.11.2.8" "SST and SD are coded as 23.003 says" ++
  smIf "9.11.2.8" "9.11.2.8" (.present "Mapped HPLMN SST") "the mapped HPLMN SST is that of an S-NSSAI of the HPLMN to which the SST is mapped" ++
  smIf "9.11.2.8" "9.11.2.8" (.present "Mapped HPLMN SD") "the mapped HPLMN SD is that of an S-NSSAI of the HPLMN to which the SD is mapped" ++
  smIf "9.11.2.8" "9.11.2.8" (.known (fact "including the element in the slice-specific authentication and authorization")) "SST and SD are those of an S-NSSAI of the HPLMN or of the RSNPN" ++
  smValues "9.11.2.9" "9.11.2.9" "Type of ciphering algorithm" [(0, "the ciphering algorithm is 5G-EA0"), (1, "the ciphering algorithm is 128-5G-EA1"),
    (2, "the ciphering algorithm is 128-5G-EA2"), (3, "the ciphering algorithm is 128-5G-EA3"), (4, "the ciphering algorithm is 5G-EA4"),
    (5, "the ciphering algorithm is 5G-EA5"), (6, "the ciphering algorithm is 5G-EA6"), (7, "the ciphering algorithm is 5G-EA7")] ++
  smValues "9.11.2.9" "9.11.2.9" "Type of integrity protection algorithm" [(0, "the integrity protection algorithm is 5G-IA0"),
    (1, "the integrity protection algorithm is 128-5G-IA1"), (2, "the integrity protection algorithm is 128-5G-IA2"),
    (3, "the integrity protection algorithm is 128-5G-IA3"), (4, "the integrity protection algorithm is 5G-IA4"),
    (5, "the integrity protection algorithm is 5G-IA5"), (6, "the integrity protection algorithm is 5G-IA6"), (7, "the integrity protection algorithm is 5G-IA7")] ++
  smValues "9.11.2.9" "9.11.2.9" "TSC" [(0, "the key set identifier is that of a native security context"),
    (1, "the key set identifier is that of a mapped security context")] ++
  smWhole "9.11.2.9" "9.11.2.9" "the message authentication code is coded as 9.8 says" ++
  smWhole "9.11.2.9" "9.11.2.9" "the NCC is the next hop chaining counter of 33.501" ++
  smIf "9.11.2.10" "service-level-AA parameter" (.is "Type of service-level-AA parameter" 16) "the parameter is a service-level device ID, coded as the value part of 9.11.2.11" ++
  smIf "9.11.2.10" "service-level-AA parameter" (.is "Type of service-level-AA parameter" 32) "the parameter is a service-level-AA server address, coded as the value part of 9.11.2.12" ++
  smIf "9.11.2.10" "service-level-AA parameter" (.is "Type of service-level-AA parameter" 48) "the parameter is a service-level-AA response, coded as the value part of 9.11.2.14" ++
  smIf "9.11.2.10" "service-level-AA parameter" (.is "Type of service-level-AA parameter" 64) "the parameter is a service-level-AA payload type, coded as the value part of 9.11.2.15" ++
  smIf "9.11.2.10" "service-level-AA parameter" (.is "Type of service-level-AA parameter" 112) "the parameter is a service-level-AA payload, coded as the value part of 9.11.2.13"
def mmCommonMeanings3 : List SmMeaning :=
  smIf "9.11.2.10" "service-level-AA parameter" (.is "Type of service-level-AA parameter" 80) "the parameter is a service-level-AA service status indication, coded as the value part of 9.11.2.18" ++
  smIf "9.11.2.10" "service-level-AA parameter" (.all [(.atLeast "Type of service-level-AA parameter" 160),
    (.atMost "Type of service-level-AA parameter" 175)]) "the parameter is a service-level-AA pending indication, coded as the value part of 9.11.2.17" ++
  smWhole "9.11.2.11" "9.11.2.11" "the device ID is a UTF-8 string" ++
  smValues "9.11.2.12" "9.11.2.12" "Service-level-AA server address type" [(1, "the server address is an IPv4 address"),
    (2, "the server address is an IPv6 address"), (3, "the server address is an IPv4 address then an IPv6 address"), (4, "the server address is an FQDN")] ++
  smIf "9.11.2.12" "9.11.2.12" (.is "Service-level-AA server address type" 4) "the FQDN is encoded as 19.4.2.1 of 23.003 says" ++
  smWhole "9.11.2.13" "9.11.2.13" "the payload comes from the upper layers or goes to them, and is carried unchanged" ++
  smValues "9.11.2.14" "9.11.2.14" "SLAR" [(0, "nothing is said of the service level authentication and authorization"),
    (1, "the service level authentication and authorization succeeded"), (2, "the service level authentication and authorization failed, or is revoked")] ++
  smValues "9.11.2.14" "9.11.2.14" "C2AR" [(0, "nothing is said of the C2 authorization"), (1, "the C2 authorization succeeded"),
    (2, "the C2 authorization failed, or is revoked")] ++
  smValues "9.11.2.15" "9.11.2.15" "Service-level-AA payload type" [(1, "the payload is for the UUAA procedure between the UE and the USS"),
    (2, "the payload is for the C2 authorization between the UE and the USS")] ++
  smIf "9.11.2.17" "9.11.2.17" (.set "SLAPI") "a service-level-AA procedure is to be performed" ++
  smFlags "9.11.2.18" "9.11.2.18" [("UAS", "UAS services are enabled")] ++
  smWhole "9.11.2.19" "9.11.2.19" "it is coded as 9.9.3.68 of 24.301" ++
  smWhole "9.11.2.20" "9.11.2.20" "it is coded as 9.9.3.69 of 24.301" ++
  smWhole "9.11.2.21" "9.11.2.21" "it is coded as 9.9.3.70 of 24.301"
def mmCommonMeanings : List SmMeaning := mmCommonMeanings1 ++ mmCommonMeanings2 ++ mmCommonMeanings3

/-- What the values of an element common to both protocols (24.501 9.11.2) stand for is so when a node writes it: a flag says what it names, a value what its table
gives it, an identifier what follows it, and a field that another specification codes is coded as that one says. A value that says the contrary makes the fact not so. -/
abbrev mmCommonMeanWhatTheTextSays : Rule (MmMeant mmCommonMeanings) where
  sources := [⟨"24.501", "9.11.2.1"⟩, ⟨"24.501", "9.11.2.1A"⟩, ⟨"24.501", "9.11.2.1B"⟩, ⟨"24.501", "9.11.2.2"⟩, ⟨"24.501", "9.11.2.3"⟩, ⟨"24.501", "9.11.2.4"⟩, ⟨"24.501", "9.11.2.5"⟩, ⟨"24.501", "9.11.2.6"⟩, ⟨"24.501", "9.11.2.7"⟩, ⟨"24.501", "9.11.2.8"⟩, ⟨"24.501", "9.11.2.9"⟩, ⟨"24.501", "9.11.2.10"⟩, ⟨"24.501", "9.11.2.11"⟩, ⟨"24.501", "9.11.2.12"⟩, ⟨"24.501", "9.11.2.13"⟩, ⟨"24.501", "9.11.2.14"⟩, ⟨"24.501", "9.11.2.15"⟩, ⟨"24.501", "9.11.2.17"⟩, ⟨"24.501", "9.11.2.18"⟩, ⟨"24.501", "9.11.2.19"⟩, ⟨"24.501", "9.11.2.20"⟩, ⟨"24.501", "9.11.2.21"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.meaning ∈ mmCommonMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"9.11.2.7", "9.11.2.7", .yes, "the sequence number is coded as 9.10 says", true⟩, true⟩
  broken := ⟨⟨"9.11.2.7", "9.11.2.7", .yes, "the sequence number is coded as 9.10 says", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmCommonMeanWhatTheTextSays.watch : Watch mmCommonMeanWhatTheTextSays where read := mmMeantBy mmCommonMeanings

def mmCommonNodesDeedRows : List SmDeedRow := [
  ("ignores the service-level-AA parameter", "unknown IEI in its type", true),
  ("applies the error handling of 7.6.1, 7.6.3 and 7.7.1 to the service-level-AA parameter", "error in a parameter of a service-level-AA container", true),
  ("ignores the service-level-AA server address type", "spare value of it", true),
  ("ignores the service-level-AA payload type value", "spare value of it", true)]

/-- A node does with the elements common to both protocols (24.501 9.11.2) what their clauses say. 9.11.2.10: ignores the service-level-AA parameter (unknown IEI in its
type), applies the error handling of 7.6.1, 7.6.3 and 7.7.1 to the service-level-AA parameter (error in a parameter of a service-level-AA container); 9.11.2.12: ignores
the service-level-AA server address type (spare value of it); 9.11.2.15: ignores the service-level-AA payload type value (spare value of it). -/
abbrev mmCommonNodesTreatThemAsTold : Rule (SmTreated (smDeedsOf mmCommonNodesDeedRows)) where
  sources := [⟨"24.501", "9.11.2.10"⟩, ⟨"24.501", "9.11.2.12"⟩, ⟨"24.501", "9.11.2.15"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (x.wanted mmCommonNodesDeedRows).isSome = true
  demands x := x.wanted mmCommonNodesDeedRows = some x.done
  respected := ⟨true, "ignores the service-level-AA parameter", "unknown IEI in its type", true⟩
  broken := ⟨true, "ignores the service-level-AA parameter", "unknown IEI in its type", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmCommonNodesTreatThemAsTold.watch : Watch mmCommonNodesTreatThemAsTold where read := mmTreatedBy none (smDeedsOf mmCommonNodesDeedRows)

def mmCommonUeMayDeedRows : List SmDeedRow := [
  ("ignores octets 9 and 10 of the S1 mode to N1 mode NAS transparent container", "", true)]

/-- A UE may do with the elements common to both protocols (24.501 9.11.2) what their clauses say. 9.11.2.9: ignores octets 9 and 10 of the S1 mode to N1 mode NAS
transparent container. -/
abbrev mmCommonUeMayTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmCommonUeMayDeedRows)) where
  sources := [⟨"24.501", "9.11.2.9"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmCommonUeMayDeedRows).isSome = true
  demands x := x.wanted mmCommonUeMayDeedRows = some x.done
  respected := ⟨true, "ignores octets 9 and 10 of the S1 mode to N1 mode NAS transparent container", "", true⟩
  broken := ⟨true, "ignores octets 9 and 10 of the S1 mode to N1 mode NAS transparent container", "", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmCommonUeMayTreatsThemAsTold.watch : Watch mmCommonUeMayTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmCommonUeMayDeedRows)

end FiveG.Nas
