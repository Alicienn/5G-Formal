import FiveG.Nas.Elements.MmFigures

/-! The elements of 24.501 9.11.3.38 to 9.11.3.53A: how a node writes them, what their values mean, as what a receiver takes a value that is not used, and what a node does with them,
as tables read by one rule each. The figures and the lengths are in `MmFigures.lean`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

def mmThirdFigureClauses : List String := [
  "9.11.3.38", "9.11.3.39", "9.11.3.40", "9.11.3.41", "9.11.3.42", "9.11.3.43", "9.11.3.44", "9.11.3.46", "9.11.3.47", "9.11.3.49", "9.11.3.50", "9.11.3.50A",
  "9.11.3.51", "9.11.3.53A", "9.11.3.39 event notification", "9.11.3.39 multiple payloads"]
/-- An element of 24.501 9.11.3.38 to 9.11.3.53A follows its figure to its last octet: each field in its place, a field that a flag, a type or a length announces there
and no other, each list as long as its number or its length says, and each entry as long as its own length says. -/
abbrev mmThirdFollowTheirFigure : Rule (MmWritten mmThirdTable) where
  sources := [⟨"24.501", "9.11.3.38"⟩, ⟨"24.501", "9.11.3.39"⟩, ⟨"24.501", "9.11.3.40"⟩, ⟨"24.501", "9.11.3.41"⟩, ⟨"24.501", "9.11.3.42"⟩, ⟨"24.501", "9.11.3.43"⟩, ⟨"24.501", "9.11.3.44"⟩, ⟨"24.501", "9.11.3.46"⟩, ⟨"24.501", "9.11.3.47"⟩, ⟨"24.501", "9.11.3.49"⟩, ⟨"24.501", "9.11.3.50"⟩, ⟨"24.501", "9.11.3.50A"⟩, ⟨"24.501", "9.11.3.51"⟩, ⟨"24.501", "9.11.3.53A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := mmThirdFigureClauses.contains x.seen.clause = true
  demands x := x.follows = true
  respected := ⟨{ byUe := false, clause := "9.11.3.50", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.50", content := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdFollowTheirFigure.watch : Watch mmThirdFollowTheirFigure where read := mmWrittenOf mmThirdTable

/-- The value part of an element of 24.501 9.11.3.38 to 9.11.3.53A is no shorter and no longer than its clause allows, without the IEI and the length octets. -/
abbrev mmThirdLengthsAreInRange : Rule (MmWritten mmThirdTable) where
  sources := [⟨"24.501", "9.11.3.38"⟩, ⟨"24.501", "9.11.3.39"⟩, ⟨"24.501", "9.11.3.40"⟩, ⟨"24.501", "9.11.3.41"⟩, ⟨"24.501", "9.11.3.42"⟩, ⟨"24.501", "9.11.3.43"⟩, ⟨"24.501", "9.11.3.44"⟩, ⟨"24.501", "9.11.3.46"⟩, ⟨"24.501", "9.11.3.47"⟩, ⟨"24.501", "9.11.3.49"⟩, ⟨"24.501", "9.11.3.50"⟩, ⟨"24.501", "9.11.3.50A"⟩, ⟨"24.501", "9.11.3.51"⟩, ⟨"24.501", "9.11.3.53A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.bounds.isSome = true
  demands x := ∀ b ∈ x.bounds, b.1 ≤ x.seen.content.length ∧ x.seen.content.length ≤ b.2
  respected := ⟨{ byUe := false, clause := "9.11.3.50", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.50", content := [1, 1] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdLengthsAreInRange.watch : Watch mmThirdLengthsAreInRange where read := mmWrittenOf mmThirdTable

/-- Every spare bit and every spare octet of an element of 24.501 9.11.3.38 to 9.11.3.53A that follows its figure is 0, in the element and in each entry inside it. -/
abbrev mmThirdSpareBitsAreZero : Rule (MmWritten mmThirdTable) where
  sources := [⟨"24.501", "9.11.3.38"⟩, ⟨"24.501", "9.11.3.39"⟩, ⟨"24.501", "9.11.3.42"⟩, ⟨"24.501", "9.11.3.44"⟩, ⟨"24.501", "9.11.3.47"⟩, ⟨"24.501", "9.11.3.50A"⟩, ⟨"24.501", "9.11.3.51"⟩, ⟨"24.501", "9.11.3.53A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.follows = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := ⟨{ byUe := false, clause := "9.11.3.50A", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "9.11.3.50A", content := [3] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdSpareBitsAreZero.watch : Watch mmThirdSpareBitsAreZero where read := mmWrittenOf mmThirdTable

def mmThirdRows : List SmValueRow := [
  { clause := "9.11.3.38", figure := "9.11.3.38", holds := (.count "Precedence value" 0 32) },
  { clause := "9.11.3.38", figure := "access category definition", holds := (.atLeast "Criteria" 1) },
  { clause := "9.11.3.38", figure := "access category definition", given := (.set "PSAC"), holds := (.among "Standardized access category" [0, 1, 2, 3, 4, 5, 6, 7, 9, 10]) },
  { clause := "9.11.3.38", figure := "criteria component", holds := (.all [(.atMost "Criteria type" 2), (SmTest.implies (.is "Criteria type" 0) (.atLeast "Number of DNNs" 1)), (SmTest.implies (.is "Criteria type" 1) (.atLeast "Number of app ids" 1)), (SmTest.implies (.is "Criteria type" 2) (.atLeast "Number of S-NSSAIs" 1))]) },
  { clause := "9.11.3.39", figure := "9.11.3.39 event notification", holds := (.atLeast "Number of event notification indicators" 1) },
  { clause := "9.11.3.39", figure := "event notification indicator", given := (.is "Type of event notification indicator" 0), holds := (.is "Length of event notification indicator" 0) },
  { clause := "9.11.3.39", figure := "payload container entry", holds := (.not (.among "Payload container type" [0, 13, 14])) },
  { clause := "9.11.3.40", figure := "9.11.3.40", holds := (.not (.among "Payload container type value" [0, 13, 14])) },
  { clause := "9.11.3.46", figure := "rejected S-NSSAI", holds := (.all [(.among "Length of rejected S-NSSAI" [1, 4]), (.atMost "Cause value" 2)]) },
  { clause := "9.11.3.46", figure := "9.11.3.46", holds := (.count "SST" 1 8) },
  { clause := "9.11.3.47", figure := "9.11.3.47", holds := (.not (.is "Request type value" 7)) },
  { clause := "9.11.3.49", figure := "partial service area list", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.49", figure := "partial service area list", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.49", figure := "9.11.3.49", holds := (.any [(.eachAtMost "Allowed type" 0), (.eachAmong "Allowed type" [1])]) },
  { clause := "9.11.3.49", figure := "partial service area list", given := (.is "Type of list" 3), holds := (.is "Allowed type" 0) },
  { clause := "9.11.3.49", figure := "partial service area list", given := (.known (fact "sending the list for an SNPN")), holds := (.not (.is "Type of list" 2)) },
  { clause := "9.11.3.50", figure := "9.11.3.50", holds := (.atMost "Service type value" 11) },
  { clause := "9.11.3.51", figure := "SNPN identity", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.51", figure := "SNPN identity", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.51", figure := "GIN", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.51", figure := "GIN", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.51", figure := "SNPN info", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.51", figure := "SNPN info", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.51", figure := "GIN info", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.51", figure := "GIN info", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.51", figure := "tracking areas of a PLMN", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.51", figure := "tracking areas of a PLMN", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.51", figure := "tracking areas of an SNPN", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "9.11.3.51", figure := "tracking areas of an SNPN", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "9.11.3.51", figure := "9.11.3.51", given := fromUe, holds := (.is "SOR data type" 1) },
  { clause := "9.11.3.51", figure := "9.11.3.51", given := fromNetwork, holds := (.is "SOR data type" 0) },
  { clause := "9.11.3.51", figure := "9.11.3.51", given := (.is "SOR data type" 1), holds := (.is "AP" 0) },
  { clause := "9.11.3.51", figure := "9.11.3.51", given := (.all [(.is "SOR data type" 0), (.set "AP")]), holds := (.all [(.set "List type or MSSNPNSI"), (.not (.known (fact "serving an ME without SOR-CMCI, SOR-SNPN-SI and SOR-SNPN-SI-LS")))]) },
  { clause := "9.11.3.51", figure := "9.11.3.51", given := (.all [(.is "SOR data type" 1), (.set "ACK or MSSNPNSILS")]), holds := (.set "List type or MSSNPNSI") },
  { clause := "9.11.3.51", figure := "9.11.3.51", given := (.all [(.is "SOR data type" 1), (.set "List type or MSSNPNSI")]), holds := (.all [(.not (.known (fact "without access to an SNPN by the credentials of a credentials holder"))), (.not (.known (fact "operating in SNPN access operation mode")))]) },
  { clause := "9.11.3.51", figure := "9.11.3.51", holds := (.count "Access technology identifier" 0 16) },
  { clause := "9.11.3.51", figure := "SOR-CMCI rule", given := (.among "Criterion type" [1, 2, 3, 4, 5, 6, 7, 8, 255]), holds := (.not (.present "Superfluous octets")) },
  { clause := "9.11.3.51", figure := "SNPN info", given := (.set "LAII"), holds := (.setCount ["GADI", "TAIPI", "TAISI"] 1 3) },
  { clause := "9.11.3.51", figure := "GIN info", given := (.set "LAII"), holds := (.setCount ["GADI", "TAIPI", "TAISI"] 1 3) },
  { clause := "9.11.3.51", figure := "tracking areas of a PLMN", holds := (.atLeast "Number of TACs" 1) },
  { clause := "9.11.3.51", figure := "tracking areas of an SNPN", holds := (.atLeast "Number of TACs" 1) },
  { clause := "9.11.3.51", figure := "SNPN info", holds := (.all [(SmTest.implies (.all [(.not (.set "GADI")), (.set "TAIPI")]) (.atLeast "Number of PLMNs" 1)), (SmTest.implies (.all [(.not (.set "GADI")), (.set "TAISI")]) (.atLeast "Number of SNPNs" 1))]) },
  { clause := "9.11.3.51", figure := "GIN info", holds := (.all [(SmTest.implies (.all [(.not (.set "GADI")), (.set "TAIPI")]) (.atLeast "Number of PLMNs" 1)), (SmTest.implies (.all [(.not (.set "GADI")), (.set "TAISI")]) (.atLeast "Number of SNPNs" 1))]) },
  { clause := "9.11.3.53A", figure := "9.11.3.53A", given := fromUe, holds := (.is "UPU data type" 1) },
  { clause := "9.11.3.53A", figure := "9.11.3.53A", given := fromNetwork, holds := (.is "UPU data type" 0) },
  { clause := "9.11.3.53A", figure := "9.11.3.53A", given := (.is "UPU data type" 1), holds := (.is "REG" 0) },
  { clause := "9.11.3.53A", figure := "UPU data set", holds := (.among "Type of the data set" [1, 2, 3, 4, 5]) },
  { clause := "9.11.3.53A", figure := "UPU data set", given := (.is "Type of the data set" 5), holds := (.is "Protected UPU data type" 0) },
  { clause := "9.11.3.53A", figure := "UPU data set", given := (.is "Type of the data set" 4), holds := (.all [(.atMost "Routing indicator digit 1" 9), (.among "Routing indicator digit 2" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15]), (.among "Routing indicator digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15]), (.among "Routing indicator digit 4" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15]), (SmTest.implies (.is "Routing indicator digit 2" 15) (.is "Routing indicator digit 3" 15)), (SmTest.implies (.is "Routing indicator digit 3" 15) (.is "Routing indicator digit 4" 15))]) },
  { clause := "9.11.3.53A", figure := "UPU data set", given := (.is "Type of the data set" 2), holds := (.count "Length of S-NSSAI contents" 1 16) }]

/-- A node writes the elements of 24.501 9.11.3.38 to 9.11.3.53A with the values that their clauses demand. 9.11.3.38: 32 definitions at most, one criteria component at
least in a definition, no reserved standardized access category, no reserved criteria type, and one DNN, app id or S-NSSAI at least in a criteria component; 9.11.3.39:
one event notification indicator at least, no value with the SRVCC handover cancelled indicator, no reserved payload container type in an entry; 9.11.3.40: no reserved
payload container type; 9.11.3.46: a length of 1 or 4, that of the SST alone or with the SD, and no reserved cause, 8 rejected S-NSSAIs at most; 9.11.3.47: no reserved
request type 7; 9.11.3.49: decimal digits in MCC and MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits, the same allowed type
in all the partial lists, allowed type 0 with the list of whole PLMNs, no list of TAIs of several PLMNs in an SNPN; 9.11.3.50: no reserved service type from 12 to 15;
9.11.3.51: decimal digits in MCC and MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits, SOR data type 1, the acknowledgement,
from the UE, SOR data type 0, the steering information, from the network, bit 5 of the header zero with SOR data type 1, additional parameters only with list type 1 and
for an ME that supports SOR-CMCI, SOR-SNPN-SI or SOR-SNPN-SI-LS, SOR-SNPN-SI support with SOR-SNPN-SI-LS support, SOR-SNPN-SI support told only by a UE that reaches
SNPNs with the credentials of a credentials holder and is not in SNPN access operation mode, 16 PLMN IDs with access technology at most, no octet after the criterion
value of its type, one part at least in a location assistance information, one TAC at least for a PLMN or an SNPN, one PLMN or SNPN at least in the tracking area
information; 9.11.3.53A: UPU data type 1, the acknowledgement, from the UE, UPU data type 0, the update list, from the network, bit 3 of the header zero with UPU data
type 1, no reserved type of data set, UPU data type 0 in a protected header, a routing indicator of one to four decimal digits, filled with 1111, from 1 to 16 S-NSSAIs
in a default configured NSSAI. -/
abbrev mmThirdValuesAsDemanded : Rule (SmChecked mmThirdRows) where
  sources := [⟨"24.501", "9.11.3.38"⟩, ⟨"24.501", "9.11.3.39"⟩, ⟨"24.501", "9.11.3.40"⟩, ⟨"24.501", "9.11.3.46"⟩, ⟨"24.501", "9.11.3.47"⟩, ⟨"24.501", "9.11.3.49"⟩, ⟨"24.501", "9.11.3.50"⟩, ⟨"24.501", "9.11.3.51"⟩, ⟨"24.501", "9.11.3.53A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ mmThirdRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := true, clause := "9.11.3.47", content := [] }, ⟨"9.11.3.47", [⟨"Request type value", 1, []⟩], []⟩,
    { clause := "9.11.3.47", figure := "9.11.3.47", holds := (.not (.is "Request type value" 7)) }⟩
  broken := ⟨{ byUe := true, clause := "9.11.3.47", content := [] }, ⟨"9.11.3.47", [⟨"Request type value", 7, []⟩], []⟩,
    { clause := "9.11.3.47", figure := "9.11.3.47", holds := (.not (.is "Request type value" 7)) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdValuesAsDemanded.watch : Watch mmThirdValuesAsDemanded where read := mmCheckedBy mmThirdRows

def mmThirdMeanings1 : List SmMeaning :=
  smWhole "9.11.3.38" "access category definition" "the access category number is the value of its field plus 32" ++
  smWhole "9.11.3.38" "access category definition" "the precedence value is that of its octet, from 0 to 255" ++
  smIf "9.11.3.38" "access category definition" (.set "PSAC") "the standardized access category serves with the access identities to determine the establishment cause" ++
  smValues "9.11.3.38" "criteria component" "Criteria type" [(0, "the criteria are DNNs"), (1, "the criteria are OS ids with OS app ids"),
    (2, "the criteria are S-NSSAIs")] ++
  smWhole "9.11.3.38" "app id value" "the OS id is a UUID of RFC 9562" ++
  smWhole "9.11.3.38" "S-NSSAI criterion" "SST and SD are those of 23.003" ++
  smIf "9.11.3.39" "event notification indicator" (.is "Type of event notification indicator" 0) "the SRVCC handover is cancelled and the IMS session has to be established again" ++
  smWhole "9.11.3.39" "9.11.3.39 multiple payloads" "the number of entries is the total number of payload container entries" ++
  smWhole "9.11.3.39" "payload container entry" "the number of optional IEs is that of the IEs that go with the contents of the entry" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 18) "the optional IE is the PDU session ID, coded as the value part of 9.11.3.41" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 36) "the optional IE is the additional information, coded as the value part of 9.11.2.1" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 88) "the optional IE is the 5GMM cause, coded as the value part of 9.11.3.2" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 55) "the optional IE is the back-off timer value, coded as the value part of 9.11.2.5" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 89) "the optional IE is the old PDU session ID, coded as the value part of 9.11.3.41"
def mmThirdMeanings2 : List SmMeaning :=
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 128) "the optional IE is the request type, coded as the value part of 9.11.3.47" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 34) "the optional IE is the S-NSSAI, coded as the value part of 9.11.2.8" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 37) "the optional IE is the DNN, coded as the value part of 9.11.2.1B" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 240) "the optional IE is the release assistance indication, coded as the value part of 9.11.3.46A" ++
  smIf "9.11.3.39" "optional IE" (.is "Type of optional IE" 160) "the optional IE is the MA PDU session information, coded as the value part of 9.11.3.31A" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.is "Payload container type value" 1)]) "the payload container holds a 5GSM message of 8.3" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.known (fact "writing a DL NAS TRANSPORT")),
    (.is "Payload container type value" 4)]) "the payload container holds the contents of a SOR transparent container of SOR data type 0, without its first three octets" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.known (fact "writing a UL NAS TRANSPORT")),
    (.is "Payload container type value" 4)]) "the payload container holds the contents of a SOR transparent container of SOR data type 1, without its first three octets" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.known (fact "writing a REGISTRATION REQUEST"))]), (.is "Payload container type value" 5)]) "the payload container holds what Annex D defines" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.known (fact "writing a DL NAS TRANSPORT")),
    (.is "Payload container type value" 6)]) "the payload container holds the contents of a UE parameters update container of data type 0, without its first three octets" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.known (fact "writing a UL NAS TRANSPORT")),
    (.is "Payload container type value" 6)]) "the payload container holds the contents of a UE parameters update container of data type 1, without its first three octets" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.is "Payload container type value" 2)]) "the payload container holds a CP-DATA, CP-ACK or CP-ERROR of 24.011" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.known (fact "writing a CONTROL PLANE SERVICE REQUEST")),
    (.is "Payload container type value" 2)]) "the payload container holds the contents of a NAS message container of 24.301 9.9.3.22, without its first two octets" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.known (fact "writing a CONTROL PLANE SERVICE REQUEST"))]),
    (.is "Payload container type value" 8)]) "the payload container holds the contents of a user data container of 24.301 9.9.4.24, without its first three octets"
def mmThirdMeanings3 : List SmMeaning :=
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.known (fact "writing a CONTROL PLANE SERVICE REQUEST"))]), (.is "Payload container type value" 7)]) "the payload container holds a location services message" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.is "Payload container type value" 3)]) "the payload container holds an LPP message" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.is "Payload container type value" 12)]) "the payload container holds an SLPP message" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.is "Payload container type value" 9)]) "the payload container holds the contents of a service-level-AA container of 9.11.2.10" ++
  smIf "9.11.3.39" "9.11.3.40" (.is "Payload container type value" 10) "the payload container holds one or more event notification indicators" ++
  smIf "9.11.3.39" "9.11.3.40" (.all [(.any [(.known (fact "writing a UL NAS TRANSPORT")), (.known (fact "writing a DL NAS TRANSPORT"))]),
    (.is "Payload container type value" 11)]) "the payload container holds UPP-CMI messages of 24.572" ++
  smIf "9.11.3.39" "9.11.3.40" (.is "Payload container type value" 15) "the payload container holds a list of payload container entries" ++
  smValues "9.11.3.40" "9.11.3.40" "Payload container type value" [(1, "the payload is N1 SM information"), (2, "the payload is an SMS"),
    (3, "the payload is an LPP message container"), (4, "the payload is a SOR transparent container"), (5, "the payload is a UE policy container"),
    (6, "the payload is a UE parameters update transparent container"), (7, "the payload is a location services message container"),
    (8, "the payload is a CIoT user data container"), (9, "the payload is a service-level-AA container"), (10, "the payload is an event notification"),
    (11, "the payload is a UPP-CMI container"), (12, "the payload is an SLPP message container"), (15, "there are several payloads")] ++
  smWhole "9.11.3.41" "9.11.3.41" "the value is coded as the PDU session identity of 24.007" ++
  smFlags "9.11.3.42" "9.11.3.42" [("PSI(1)", "the user plane of PDU session 1 was asked for or allowed and is not established"),
    ("PSI(2)", "the user plane of PDU session 2 was asked for or allowed and is not established"),
    ("PSI(3)", "the user plane of PDU session 3 was asked for or allowed and is not established"),
    ("PSI(4)", "the user plane of PDU session 4 was asked for or allowed and is not established"),
    ("PSI(5)", "the user plane of PDU session 5 was asked for or allowed and is not established"),
    ("PSI(6)", "the user plane of PDU session 6 was asked for or allowed and is not established"),
    ("PSI(7)", "the user plane of PDU session 7 was asked for or allowed and is not established"),
    ("PSI(8)", "the user plane of PDU session 8 was asked for or allowed and is not established"),
    ("PSI(9)", "the user plane of PDU session 9 was asked for or allowed and is not established"),
    ("PSI(10)", "the user plane of PDU session 10 was asked for or allowed and is not established"),
    ("PSI(11)", "the user plane of PDU session 11 was asked for or allowed and is not established"),
    ("PSI(12)", "the user plane of PDU session 12 was asked for or allowed and is not established"),
    ("PSI(13)", "the user plane of PDU session 13 was asked for or allowed and is not established"),
    ("PSI(14)", "the user plane of PDU session 14 was asked for or allowed and is not established"),
    ("PSI(15)", "the user plane of PDU session 15 was asked for or allowed and is not established")] ++
  smWhole "9.11.3.43" "PDU session with its cause" "the PDU session ID is coded as 9.4 says" ++
  smWhole "9.11.3.43" "PDU session with its cause" "the cause is coded as the second octet of a 5GMM cause of 9.11.3.2" ++
  smFlags "9.11.3.44" "9.11.3.44" [("PSI(1)", "PDU session 1 is not in the 5GSM state PDU SESSION INACTIVE"),
    ("PSI(2)", "PDU session 2 is not in the 5GSM state PDU SESSION INACTIVE"), ("PSI(3)", "PDU session 3 is not in the 5GSM state PDU SESSION INACTIVE"),
    ("PSI(4)", "PDU session 4 is not in the 5GSM state PDU SESSION INACTIVE"), ("PSI(5)", "PDU session 5 is not in the 5GSM state PDU SESSION INACTIVE"),
    ("PSI(6)", "PDU session 6 is not in the 5GSM state PDU SESSION INACTIVE"), ("PSI(7)", "PDU session 7 is not in the 5GSM state PDU SESSION INACTIVE"),
    ("PSI(8)", "PDU session 8 is not in the 5GSM state PDU SESSION INACTIVE"), ("PSI(9)", "PDU session 9 is not in the 5GSM state PDU SESSION INACTIVE"),
    ("PSI(10)", "PDU session 10 is not in the 5GSM state PDU SESSION INACTIVE"), ("PSI(11)", "PDU session 11 is not in the 5GSM state PDU SESSION INACTIVE"),
    ("PSI(12)", "PDU session 12 is not in the 5GSM state PDU SESSION INACTIVE"), ("PSI(13)", "PDU session 13 is not in the 5GSM state PDU SESSION INACTIVE"),
    ("PSI(14)", "PDU session 14 is not in the 5GSM state PDU SESSION INACTIVE"), ("PSI(15)", "PDU session 15 is not in the 5GSM state PDU SESSION INACTIVE")] ++
  smWhole "9.11.3.45" "9.11.3.45" "it is coded as 10.5.1.13 of 24.008"
def mmThirdMeanings4 : List SmMeaning :=
  smValues "9.11.3.46" "rejected S-NSSAI" "Cause value" [(0, "the S-NSSAI is not available in the current PLMN or SNPN"),
    (1, "the S-NSSAI is not available in the current registration area"),
    (2, "the S-NSSAI is not available because its slice-specific authentication and authorization failed or is revoked")] ++
  smWhole "9.11.3.46" "rejected S-NSSAI" "SST and SD are coded as 23.003 says" ++
  smIf "9.11.3.46" "rejected S-NSSAI" (.is "Cause value" 2) "SST and SD are those of an S-NSSAI of the HPLMN" ++
  smWhole "9.11.3.46A" "9.11.3.46A" "it is coded as 9.9.4.25 of 24.301" ++
  smValues "9.11.3.47" "9.11.3.47" "Request type value" [(1, "the request is an initial request"), (2, "the request is for an existing PDU session"),
    (3, "the request is an initial emergency request"), (4, "the request is for an existing emergency PDU session"), (5, "the request is a modification request"),
    (6, "the request is an MA PDU request")] ++
  smWhole "9.11.3.48" "9.11.3.48" "it is coded as 9.9.3.34 of 24.301" ++
  smWhole "9.11.3.48A" "9.11.3.48A" "it is coded as 9.9.3.36 of 24.301" ++
  smFlags "9.11.3.49" "partial service area list" [("Allowed type", "the tracking areas of the list are in the non-allowed area")] (.not (.is "Type of list" 3)) ++
  smValues "9.11.3.49" "partial service area list" "Type of list" [(0, "the list holds TACs of one PLMN that do not follow each other"),
    (1, "the list holds TACs of one PLMN that follow each other"), (2, "the list holds TAIs of different PLMNs"),
    (3, "all the tracking areas of the PLMNs of the registration area are allowed")] ++
  smIf "9.11.3.49" "partial service area list" (.is "Type of list" 1) "each other TAC of the list is the one before plus 1" ++
  smIf "9.11.3.49" "partial service area list" (.not (.is "Type of list" 3)) "the number of elements is the value of its field plus 1" ++
  smWhole "9.11.3.49" "partial service area list" "the MCC is coded as E.212 annex A says" ++
  smValues "9.11.3.50" "9.11.3.50" "Service type value" [(0, "the service is signalling"), (1, "the service is data"), (2, "the service is mobile terminated"),
    (3, "the service is emergency services"), (4, "the service is an emergency services fallback"), (5, "the service is high priority access"),
    (6, "the service is elevated signalling")] ++
  smFlags "9.11.3.50A" "9.11.3.50A" [("SAI", "SMS over NAS is available")]
def mmThirdMeanings5 : List SmMeaning :=
  smValues "9.11.3.51" "9.11.3.51" "SOR data type" [(0, "the container carries steering of roaming information"),
    (1, "the container acknowledges the steering of roaming information")] ++
  smFlags "9.11.3.51" "9.11.3.51" [("List indication or MSSI", "a list of preferred PLMN and access technology combinations is given")] (.all [(.is "SOR data type" 0),
    (.set "List type or MSSNPNSI")]) ++
  smValues "9.11.3.51" "9.11.3.51" "List type or MSSNPNSI" [(0, "the list is a secured packet"),
    (1, "the list is a PLMN ID and access technology list")] (.is "SOR data type" 0) ++
  smFlags "9.11.3.51" "9.11.3.51" [("ACK or MSSNPNSILS", "an acknowledgement is requested"), ("AP", "additional parameters are included")] (.is "SOR data type" 0) ++
  smFlags "9.11.3.51" "9.11.3.51" [("List indication or MSSI", "the ME supports SOR-CMCI"), ("List type or MSSNPNSI", "the ME supports SOR-SNPN-SI"),
    ("ACK or MSSNPNSILS", "the ME supports SOR-SNPN-SI-LS")] (.is "SOR data type" 1) ++
  smFlags "9.11.3.51" "9.11.3.51" [("SI", "an SOR-CMCI is present"), ("SSCMI", "the ME has to store the SOR-CMCI"), ("SSSI", "an SOR-SNPN-SI is present"),
    ("SSSLI", "an SOR-SNPN-SI-LS is present")] ++
  smIf "9.11.3.51" "9.11.3.51" (.all [(.present "SSSI"), (.not (.set "SSSI"))]) "the SOR-SNPN-SI stored in the UE stays as it is" ++
  smIf "9.11.3.51" "9.11.3.51" (.all [(.is "SOR data type" 0), (.set "List type or MSSNPNSI"),
    (.not (.set "List indication or MSSI"))]) "the operator controlled PLMN selector stored in the UE stays as it is" ++
  smWhole "9.11.3.51" "9.11.3.51" "SOR-MAC and CounterSOR are coded as 33.501 says" ++
  smIf "9.11.3.51" "9.11.3.51" (.present "Secured packet") "the secured packet is coded as 31.115 says" ++
  smIf "9.11.3.51" "9.11.3.51" (.present "Access technology identifier") "PLMN IDs come from the highest priority to the lowest, coded as 31.102 4.2.5 says" ++
  smWhole "9.11.3.51" "SOR-CMCI rule" "the Tsor-cm timer value is coded as octet 2 of a GPRS timer of 24.008 10.5.7.3" ++
  smValues "9.11.3.51" "SOR-CMCI rule" "Criterion type" [(1, "the criterion is a DNN"), (2, "the criterion is an SST"), (3, "the criterion is an SST with an SD"),
    (4, "the criterion is IMS registration signalling"), (5, "the criterion is an MMTEL voice call"), (6, "the criterion is an MMTEL video call"),
    (7, "the criterion is SMS over NAS or SMSoIP"), (8, "the criterion is an SOR security check that failed"), (255, "the criterion matches all")] ++
  smIf "9.11.3.51" "SOR-CMCI rule" (.present "SST") "SST and SD are those of an S-NSSAI of the HPLMN"
def mmThirdMeanings6 : List SmMeaning :=
  smFlags "9.11.3.51" "SOR-SNPN-SI" [("CLSI", "a list of preferred SNPNs is present"), ("CLGI", "a list of GINs is present")] ++
  smFlags "9.11.3.51" "SOR-SNPN-SI-LS" [("CLSLSI", "a list of preferred SNPNs for localized services is present"),
    ("CLGLSI", "a list of preferred GINs for localized services is present")] ++
  smFlags "9.11.3.51" "SNPN info" [("Time indication", "a time validity information is included"), ("LAII", "a location assistance information is included"),
    ("LVII", "a location validity information is included"), ("GADI", "geographical area descriptions are included"),
    ("TAIPI", "tracking areas of PLMNs are included"), ("TAISI", "tracking areas of SNPNs are included"), ("TACI", "a TAC list is included")] ++
  smIf "9.11.3.51" "SNPN info" (.present "Time period") "a time period is coded as a time window of 24.526 table 5.2.1" ++
  smIf "9.11.3.51" "SNPN info" (.set "GADI") "the shapes are typed and described as 23.032 says" ++
  smFlags "9.11.3.51" "GIN info" [("Time indication", "a time validity information is included"), ("LAII", "a location assistance information is included"),
    ("LVII", "a location validity information is included"), ("GADI", "geographical area descriptions are included"),
    ("TAIPI", "tracking areas of PLMNs are included"), ("TAISI", "tracking areas of SNPNs are included"), ("TACI", "a TAC list is included")] ++
  smIf "9.11.3.51" "GIN info" (.present "Time period") "a time period is coded as a time window of 24.526 table 5.2.1" ++
  smIf "9.11.3.51" "GIN info" (.set "GADI") "the shapes are typed and described as 23.032 says" ++
  smWhole "9.11.3.51" "SNPN identity" "the NID assignment mode and the NID value are coded as 23.003 says" ++
  smWhole "9.11.3.51" "SNPN identity" "the MCC is coded as E.212 annex A says" ++
  smWhole "9.11.3.51" "GIN" "the NID assignment mode and the NID value are coded as 23.003 says" ++
  smWhole "9.11.3.51" "GIN" "the MCC is coded as E.212 annex A says" ++
  smWhole "9.11.3.51" "SNPN info" "the NID assignment mode and the NID value are coded as 23.003 says" ++
  smWhole "9.11.3.51" "SNPN info" "the MCC is coded as E.212 annex A says"
def mmThirdMeanings7 : List SmMeaning :=
  smWhole "9.11.3.51" "GIN info" "the NID assignment mode and the NID value are coded as 23.003 says" ++
  smWhole "9.11.3.51" "GIN info" "the MCC is coded as E.212 annex A says" ++
  smWhole "9.11.3.51" "tracking areas of an SNPN" "the NID assignment mode and the NID value are coded as 23.003 says" ++
  smWhole "9.11.3.51" "tracking areas of an SNPN" "the MCC is coded as E.212 annex A says" ++
  smWhole "9.11.3.51A" "9.11.3.51A" "it is coded as 10.5.4.32 of 24.008" ++
  smWhole "9.11.3.52" "9.11.3.52" "it is coded as 10.5.3.8 of 24.008" ++
  smWhole "9.11.3.53" "9.11.3.53" "it is coded as 10.5.3.9 of 24.008" ++
  smValues "9.11.3.53A" "9.11.3.53A" "UPU data type" [(0, "the container carries a UE parameters update list"),
    (1, "the container acknowledges a UE parameters update list")] ++
  smFlags "9.11.3.53A" "9.11.3.53A" [("ACK or UHP", "an acknowledgement is requested"), ("REG", "a re-registration is requested")] (.is "UPU data type" 0) ++
  smFlags "9.11.3.53A" "9.11.3.53A" [("ACK or UHP", "the protection of the UE parameters update header is supported")] (.is "UPU data type" 1) ++
  smValues "9.11.3.53A" "UPU data set" "Type of the data set" [(1, "the data set is a routing indicator update"),
    (2, "the data set is a default configured NSSAI update"), (3, "the data set is a disaster roaming information update"),
    (4, "the data set is an ME routing indicator update"), (5, "the data set is a protected UE parameters update header")] ++
  smFlags "9.11.3.53A" "UPU data set" [("DREI", "disaster roaming is enabled in the UE"),
    ("AOL", "the lists of PLMNs for disaster condition of a VPLMN are applicable"), ("DREIEPS", "disaster roaming in EPS is enabled in the UE")] ++
  smFlags "9.11.3.53A" "UPU data set" [("Protected ACK", "an acknowledgement is requested"), ("Protected REG", "a re-registration is requested")] ++
  smWhole "9.11.3.53A" "9.11.3.53A" "UPU-MAC and CounterUPU are coded as 33.501 says"
def mmThirdMeanings8 : List SmMeaning :=
  smIf "9.11.3.53A" "UPU data set" (.is "Type of the data set" 1) "the secured packet is coded as 31.115 says" ++
  smIf "9.11.3.53A" "UPU data set" (.is "Type of the data set" 2) "the default configured NSSAI is the value part of an NSSAI of 9.11.3.37" ++
  smIf "9.11.3.53A" "UPU data set" (.is "Type of the data set" 4) "the routing indicator is coded as that of 9.11.3.4"
def mmThirdMeanings : List SmMeaning := mmThirdMeanings1 ++ mmThirdMeanings2 ++ mmThirdMeanings3 ++ mmThirdMeanings4 ++ mmThirdMeanings5 ++ mmThirdMeanings6 ++ mmThirdMeanings7 ++ mmThirdMeanings8

/-- What the values of an element of 24.501 9.11.3.38 to 9.11.3.53A stand for is so when a node writes it: a flag says what it names, a value what its table gives it,
an identifier what follows it, and a field that another specification codes is coded as that one says. A value that says the contrary makes the fact not so. -/
abbrev mmThirdMeanWhatTheTextSays : Rule (MmMeant mmThirdMeanings) where
  sources := [⟨"24.501", "9.11.3.38"⟩, ⟨"24.501", "9.11.3.39"⟩, ⟨"24.501", "9.11.3.40"⟩, ⟨"24.501", "9.11.3.41"⟩, ⟨"24.501", "9.11.3.42"⟩, ⟨"24.501", "9.11.3.43"⟩, ⟨"24.501", "9.11.3.44"⟩, ⟨"24.501", "9.11.3.45"⟩, ⟨"24.501", "9.11.3.46"⟩, ⟨"24.501", "9.11.3.46A"⟩, ⟨"24.501", "9.11.3.47"⟩, ⟨"24.501", "9.11.3.48"⟩, ⟨"24.501", "9.11.3.48A"⟩, ⟨"24.501", "9.11.3.49"⟩, ⟨"24.501", "9.11.3.50"⟩, ⟨"24.501", "9.11.3.50A"⟩, ⟨"24.501", "9.11.3.51"⟩, ⟨"24.501", "9.11.3.51A"⟩, ⟨"24.501", "9.11.3.52"⟩, ⟨"24.501", "9.11.3.53"⟩, ⟨"24.501", "9.11.3.53A"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.meaning ∈ mmThirdMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"9.11.3.41", "9.11.3.41", .yes, "the value is coded as the PDU session identity of 24.007", true⟩, true⟩
  broken := ⟨⟨"9.11.3.41", "9.11.3.41", .yes, "the value is coded as the PDU session identity of 24.007", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdMeanWhatTheTextSays.watch : Watch mmThirdMeanWhatTheTextSays where read := mmMeantBy mmThirdMeanings

def mmThirdUnusedValues : List SmUnusedValue := [
  ⟨"9.11.3.47", "Request type value", [0], 1, some false⟩,
  ⟨"9.11.3.49", "Number of elements", [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], 15, some true⟩,
  ⟨"9.11.3.50", "Service type value", [7, 8], 0, some false⟩,
  ⟨"9.11.3.50", "Service type value", [9, 10, 11], 1, some false⟩]

/-- A receiver takes a value that the text leaves unused in an element of 24.501 9.11.3.38 to 9.11.3.53A as the text says. 9.11.3.47: Request type value, an unused
value taken by the network as 1; 9.11.3.49: Number of elements, an unused value taken by the UE as 15; 9.11.3.50: Service type value, an unused value taken by the
network as 0, Service type value, an unused value taken by the network as 1. -/
abbrev mmThirdUnusedValuesAreTakenAsTold : Rule (MmTaken mmThirdUnusedValues) where
  sources := [⟨"24.501", "9.11.3.47"⟩, ⟨"24.501", "9.11.3.49"⟩, ⟨"24.501", "9.11.3.50"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.unused.isSome = true
  demands x := x.unused.map (·.taken) = some x.taken
  respected := ⟨false, "9.11.3.47", "Request type value", 0, 1⟩
  broken := ⟨false, "9.11.3.47", "Request type value", 0, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdUnusedValuesAreTakenAsTold.watch : Watch mmThirdUnusedValuesAreTakenAsTold where read := mmTakenBy mmThirdUnusedValues

def mmThirdNodesDeedRows : List SmDeedRow := [
  ("ignores the optional IE of a payload container entry", "unknown IEI in its type", true),
  ("applies the error handling of 7.6.3 and 7.7.1 to the optional IE of a payload container entry", "error in an optional IE of an entry", true),
  ("gives the payload container type of several payloads", "contents that are not several payloads in entries", false),
  ("takes the Tsor-cm timer value as infinite", "timer unit that says deactivated", true),
  ("ignores the SOR-CMCI rule", "spare criterion type in it", true),
  ("ignores the superfluous octets at the end of the SOR-CMCI rule", "length above that of its figure", true),
  ("ignores the superfluous octets at the end of the SOR-SNPN-SI", "length above that of its figure", true),
  ("ignores the superfluous octets at the end of the SOR-SNPN-SI-LS", "length above that of its figure", true)]

/-- A node does with the elements of 24.501 9.11.3.38 to 9.11.3.53A what their clauses say. 9.11.3.39: ignores the optional IE of a payload container entry (unknown IEI
in its type), applies the error handling of 7.6.3 and 7.7.1 to the optional IE of a payload container entry (error in an optional IE of an entry); 9.11.3.40: never
gives the payload container type of several payloads (contents that are not several payloads in entries); 9.11.3.51: takes the Tsor-cm timer value as infinite (timer
unit that says deactivated), ignores the SOR-CMCI rule (spare criterion type in it), ignores the superfluous octets at the end of the SOR-CMCI rule (length above that
of its figure), ignores the superfluous octets at the end of the SOR-SNPN-SI (length above that of its figure), ignores the superfluous octets at the end of the
SOR-SNPN-SI-LS (length above that of its figure). -/
abbrev mmThirdNodesTreatThemAsTold : Rule (SmTreated (smDeedsOf mmThirdNodesDeedRows)) where
  sources := [⟨"24.501", "9.11.3.39"⟩, ⟨"24.501", "9.11.3.40"⟩, ⟨"24.501", "9.11.3.51"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (x.wanted mmThirdNodesDeedRows).isSome = true
  demands x := x.wanted mmThirdNodesDeedRows = some x.done
  respected := ⟨true, "ignores the optional IE of a payload container entry", "unknown IEI in its type", true⟩
  broken := ⟨true, "ignores the optional IE of a payload container entry", "unknown IEI in its type", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdNodesTreatThemAsTold.watch : Watch mmThirdNodesTreatThemAsTold where read := mmTreatedBy none (smDeedsOf mmThirdNodesDeedRows)

def mmThirdNetworkDeedRows : List SmDeedRow := [
  ("takes an MA PDU request as an initial request", "network without MA PDU sessions", true),
  ("puts in the service area list a PLMN that is not in the list of equivalent PLMNs", "list of TAIs of different PLMNs", false),
  ("gives in the tracking areas of SNPNs the SNPN identity of the entry itself", "SNPN info with location assistance information", false),
  ("sends a new routing indicator as routing indicator update data", "SNPN whose primary authentication is 5G AKA or EAP with EAP-AKA prime", true),
  ("sends a new routing indicator as ME routing indicator update data", "SNPN whose primary authentication is 5G AKA or EAP with EAP-AKA prime", false),
  ("sends a new routing indicator as ME routing indicator update data", "SNPN with another primary authentication", true),
  ("sends a new routing indicator as routing indicator update data", "SNPN with another primary authentication", false)]

/-- The network does with the elements of 24.501 9.11.3.38 to 9.11.3.53A what their clauses say. 9.11.3.47: takes an MA PDU request as an initial request (network
without MA PDU sessions); 9.11.3.49: never puts in the service area list a PLMN that is not in the list of equivalent PLMNs (list of TAIs of different PLMNs);
9.11.3.51: never gives in the tracking areas of SNPNs the SNPN identity of the entry itself (SNPN info with location assistance information); 9.11.3.53A: sends a new
routing indicator as routing indicator update data (SNPN whose primary authentication is 5G AKA or EAP with EAP-AKA prime), never sends a new routing indicator as ME
routing indicator update data (SNPN whose primary authentication is 5G AKA or EAP with EAP-AKA prime), sends a new routing indicator as ME routing indicator update data
(SNPN with another primary authentication), never sends a new routing indicator as routing indicator update data (SNPN with another primary authentication). -/
abbrev mmThirdNetworkTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmThirdNetworkDeedRows)) where
  sources := [⟨"24.501", "9.11.3.47"⟩, ⟨"24.501", "9.11.3.49"⟩, ⟨"24.501", "9.11.3.51"⟩, ⟨"24.501", "9.11.3.53A"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.byUe = false ∧ (x.wanted mmThirdNetworkDeedRows).isSome = true
  demands x := x.wanted mmThirdNetworkDeedRows = some x.done
  respected := ⟨false, "takes an MA PDU request as an initial request", "network without MA PDU sessions", true⟩
  broken := ⟨false, "takes an MA PDU request as an initial request", "network without MA PDU sessions", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdNetworkTreatsThemAsTold.watch : Watch mmThirdNetworkTreatsThemAsTold where read := mmTreatedBy (some false) (smDeedsOf mmThirdNetworkDeedRows)

def mmThirdUeMayDeedRows : List SmDeedRow := [
  ("ignores the MCC and MNC of the list", "list of whole PLMNs", true)]

/-- A UE may do with the elements of 24.501 9.11.3.38 to 9.11.3.53A what their clauses say. 9.11.3.49: ignores the MCC and MNC of the list (list of whole PLMNs). -/
abbrev mmThirdUeMayTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmThirdUeMayDeedRows)) where
  sources := [⟨"24.501", "9.11.3.49"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmThirdUeMayDeedRows).isSome = true
  demands x := x.wanted mmThirdUeMayDeedRows = some x.done
  respected := ⟨true, "ignores the MCC and MNC of the list", "list of whole PLMNs", true⟩
  broken := ⟨true, "ignores the MCC and MNC of the list", "list of whole PLMNs", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdUeMayTreatsThemAsTold.watch : Watch mmThirdUeMayTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmThirdUeMayDeedRows)

def mmThirdUeDeedRows : List SmDeedRow := [
  ("ignores the event notification indicator", "type from 1 to 255", true),
  ("stores the complete list of rejected S-NSSAIs", "8 at most in it", true),
  ("stores the first 8 of the list of rejected S-NSSAIs", "more than 8 in it", true),
  ("uses what follows the first 8 of the list of rejected S-NSSAIs", "more than 8 in it", false),
  ("takes allowed type 1 as 0", "list of whole PLMNs", true),
  ("ignores the number of elements", "list of whole PLMNs", true),
  ("stores the complete service area list", "16 at most in it", true),
  ("stores the first 16 of the service area list", "more than 16 in it", true),
  ("uses what follows the first 16 of the service area list", "more than 16 in it", false),
  ("ignores the location validity information", "no TAC list in it", true),
  ("applies the SOR-CMCI rules as 23.122 annex C says", "SOR-CMCI rules received", true),
  ("tells that the ME supports SOR-CMCI", "UE of an earlier release", false),
  ("uses the header information of the protected UE parameters update header", "protected header received by a UE that supports it", true)]

/-- A UE does with the elements of 24.501 9.11.3.38 to 9.11.3.53A what their clauses say. 9.11.3.39: ignores the event notification indicator (type from 1 to 255);
9.11.3.46: stores the complete list of rejected S-NSSAIs (8 at most in it), stores the first 8 of the list of rejected S-NSSAIs (more than 8 in it), never uses what
follows the first 8 of the list of rejected S-NSSAIs (more than 8 in it); 9.11.3.49: takes allowed type 1 as 0 (list of whole PLMNs), ignores the number of elements
(list of whole PLMNs), stores the complete service area list (16 at most in it), stores the first 16 of the service area list (more than 16 in it), never uses what
follows the first 16 of the service area list (more than 16 in it); 9.11.3.51: ignores the location validity information (no TAC list in it), applies the SOR-CMCI rules
as 23.122 annex C says (SOR-CMCI rules received), never tells that the ME supports SOR-CMCI (UE of an earlier release); 9.11.3.53A: uses the header information of the
protected UE parameters update header (protected header received by a UE that supports it). -/
abbrev mmThirdUeTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmThirdUeDeedRows)) where
  sources := [⟨"24.501", "9.11.3.39"⟩, ⟨"24.501", "9.11.3.46"⟩, ⟨"24.501", "9.11.3.49"⟩, ⟨"24.501", "9.11.3.51"⟩, ⟨"24.501", "9.11.3.53A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmThirdUeDeedRows).isSome = true
  demands x := x.wanted mmThirdUeDeedRows = some x.done
  respected := ⟨true, "ignores the event notification indicator", "type from 1 to 255", true⟩
  broken := ⟨true, "ignores the event notification indicator", "type from 1 to 255", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmThirdUeTreatsThemAsTold.watch : Watch mmThirdUeTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmThirdUeDeedRows)

end FiveG.Nas
