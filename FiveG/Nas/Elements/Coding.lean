import FiveG.Nas.Elements.Figures

/-! How a node writes the elements of 24.501 9.11.4: their figures, their lengths, their spare bits, and the values that the text demands or allows, as tables of tests read by a few rules. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-! ## Figures, lengths, spare bits -/

def smSources (cs : List String) : List Source := cs.map (⟨"24.501", ·⟩)
/-- The clauses of 9.11.4 that give a figure and a length. -/
def smAllClauses : List Source := [⟨"24.501", "9.11.4.1"⟩, ⟨"24.501", "9.11.4.2"⟩, ⟨"24.501", "9.11.4.3"⟩, ⟨"24.501", "9.11.4.4"⟩, ⟨"24.501", "9.11.4.5"⟩, ⟨"24.501", "9.11.4.7"⟩, ⟨"24.501", "9.11.4.8"⟩, ⟨"24.501", "9.11.4.9"⟩, ⟨"24.501", "9.11.4.10"⟩, ⟨"24.501", "9.11.4.11"⟩, ⟨"24.501", "9.11.4.12"⟩, ⟨"24.501", "9.11.4.13"⟩, ⟨"24.501", "9.11.4.14"⟩, ⟨"24.501", "9.11.4.15"⟩, ⟨"24.501", "9.11.4.16"⟩, ⟨"24.501", "9.11.4.17"⟩, ⟨"24.501", "9.11.4.18"⟩, ⟨"24.501", "9.11.4.21"⟩, ⟨"24.501", "9.11.4.22"⟩, ⟨"24.501", "9.11.4.23"⟩, ⟨"24.501", "9.11.4.24"⟩, ⟨"24.501", "9.11.4.25"⟩, ⟨"24.501", "9.11.4.26"⟩, ⟨"24.501", "9.11.4.27"⟩, ⟨"24.501", "9.11.4.28"⟩, ⟨"24.501", "9.11.4.29"⟩, ⟨"24.501", "9.11.4.30"⟩, ⟨"24.501", "9.11.4.31"⟩, ⟨"24.501", "9.11.4.32"⟩, ⟨"24.501", "9.11.4.33"⟩, ⟨"24.501", "9.11.4.34"⟩, ⟨"24.501", "9.11.4.36"⟩, ⟨"24.501", "9.11.4.37"⟩, ⟨"24.501", "9.11.4.38"⟩, ⟨"24.501", "9.11.4.39"⟩, ⟨"24.501", "9.11.4.40"⟩, ⟨"24.501", "9.11.4.41"⟩]
/-- All the clauses of 9.11.4 that define an element, with the two that send to another specification for its coding. -/
def smDefiningClauses : List Source := [⟨"24.501", "9.11.4.1"⟩, ⟨"24.501", "9.11.4.2"⟩, ⟨"24.501", "9.11.4.3"⟩, ⟨"24.501", "9.11.4.4"⟩, ⟨"24.501", "9.11.4.5"⟩, ⟨"24.501", "9.11.4.6"⟩, ⟨"24.501", "9.11.4.7"⟩, ⟨"24.501", "9.11.4.8"⟩, ⟨"24.501", "9.11.4.9"⟩, ⟨"24.501", "9.11.4.10"⟩, ⟨"24.501", "9.11.4.11"⟩, ⟨"24.501", "9.11.4.12"⟩, ⟨"24.501", "9.11.4.13"⟩, ⟨"24.501", "9.11.4.14"⟩, ⟨"24.501", "9.11.4.15"⟩, ⟨"24.501", "9.11.4.16"⟩, ⟨"24.501", "9.11.4.17"⟩, ⟨"24.501", "9.11.4.18"⟩, ⟨"24.501", "9.11.4.20"⟩, ⟨"24.501", "9.11.4.21"⟩, ⟨"24.501", "9.11.4.22"⟩, ⟨"24.501", "9.11.4.23"⟩, ⟨"24.501", "9.11.4.24"⟩, ⟨"24.501", "9.11.4.25"⟩, ⟨"24.501", "9.11.4.26"⟩, ⟨"24.501", "9.11.4.27"⟩, ⟨"24.501", "9.11.4.28"⟩, ⟨"24.501", "9.11.4.29"⟩, ⟨"24.501", "9.11.4.30"⟩, ⟨"24.501", "9.11.4.31"⟩, ⟨"24.501", "9.11.4.32"⟩, ⟨"24.501", "9.11.4.33"⟩, ⟨"24.501", "9.11.4.34"⟩, ⟨"24.501", "9.11.4.36"⟩, ⟨"24.501", "9.11.4.37"⟩, ⟨"24.501", "9.11.4.38"⟩, ⟨"24.501", "9.11.4.39"⟩, ⟨"24.501", "9.11.4.40"⟩, ⟨"24.501", "9.11.4.41"⟩]
def smLengthOf (c : String) : Option (Nat × Nat) := smLengths.lookup c

/-- An element of 9.11.4 that a UE or the network writes follows its figure to its last octet: each field in its place, a field that a flag or a value announces there and no other,
each list as long as its number or its length says, each entry and each parameter as long as its own length says. -/
abbrev smElementsFollowTheirFigure : Rule SmSeen where
  sources := smAllClauses
  strength := .must
  actors := ["UE", "network"]
  applies x := smFigureClauses.contains x.clause = true
  demands x := x.read.isSome = true
  respected := { byUe := true, clause := "9.11.4.7", content := [0xff, 0xff] }
  broken := { byUe := true, clause := "9.11.4.7", content := [0xff] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smElementsFollowTheirFigure.watch : Watch smElementsFollowTheirFigure where read := smSightings

/-- The value part of an element of 9.11.4 is as long as its clause allows: from the least to the greatest length that the clause gives, without the IEI and the length octets. -/
abbrev smElementLengthsAreInRange : Rule SmSeen where
  sources := smAllClauses
  strength := .must
  actors := ["UE", "network"]
  applies x := (smLengthOf x.clause).isSome = true
  demands x := ∀ b ∈ smLengthOf x.clause, b.1 ≤ x.content.length ∧ x.content.length ≤ b.2
  respected := { byUe := false, clause := "9.11.4.14", content := [6, 0, 10, 6, 0, 10] }
  broken := { byUe := false, clause := "9.11.4.14", content := [6, 0, 10, 6, 0] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smElementLengthsAreInRange.watch : Watch smElementLengthsAreInRange where read := smSightings

/-- Every spare bit of an element of 9.11.4 that follows its figure is 0, in the element and in each entry, parameter, filter or set inside it; so are the spare octets at the end of
a 5GSM capability or a 5GSM network feature support. -/
abbrev smSpareBitsAreZero : Rule SmSeen where
  sources := [⟨"24.501", "9.11.4.1"⟩, ⟨"24.501", "9.11.4.3"⟩, ⟨"24.501", "9.11.4.4"⟩, ⟨"24.501", "9.11.4.5"⟩, ⟨"24.501", "9.11.4.8"⟩, ⟨"24.501", "9.11.4.9"⟩, ⟨"24.501", "9.11.4.10"⟩, ⟨"24.501", "9.11.4.11"⟩, ⟨"24.501", "9.11.4.12"⟩, ⟨"24.501", "9.11.4.13"⟩, ⟨"24.501", "9.11.4.16"⟩, ⟨"24.501", "9.11.4.17"⟩, ⟨"24.501", "9.11.4.18"⟩, ⟨"24.501", "9.11.4.21"⟩, ⟨"24.501", "9.11.4.23"⟩, ⟨"24.501", "9.11.4.24"⟩, ⟨"24.501", "9.11.4.28"⟩, ⟨"24.501", "9.11.4.29"⟩, ⟨"24.501", "9.11.4.30"⟩, ⟨"24.501", "9.11.4.31"⟩, ⟨"24.501", "9.11.4.34"⟩, ⟨"24.501", "9.11.4.37"⟩, ⟨"24.501", "9.11.4.39"⟩, ⟨"24.501", "9.11.4.41"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.read.isSome = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := { byUe := true, clause := "9.11.4.9", content := [0x02, 0x00] }
  broken := { byUe := true, clause := "9.11.4.9", content := [0x02, 0x01] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smSpareBitsAreZero.watch : Watch smSpareBitsAreZero where read := smSightings

/-! ## Values -/

/-- What the text demands or allows of one figure of an element: when `given` holds on a figure read in it, `holds` does too. The fields of the figures around it count as its own.
From: 24.501 9.11.4 -/
structure SmValueRow where
  clause : String
  figure : String
  given : SmTest := .yes
  holds : SmTest
deriving DecidableEq

/-- A figure read in an element that follows its figures, with a row of the table `rows` about it.
From: 24.501 9.11.4 -/
structure SmChecked (rows : List SmValueRow) where
  seen : SmSeen
  inst : SmInstance
  row : SmValueRow
deriving DecidableEq

def SmChecked.given {rows : List SmValueRow} (x : SmChecked rows) : Bool := x.row.given.holds x.seen (x.inst.got ++ x.inst.inherited) false
def SmChecked.holds {rows : List SmValueRow} (x : SmChecked rows) : Bool := x.row.holds.holds x.seen (x.inst.got ++ x.inst.inherited) false
/-- The rows of the table for each figure read in each element written. -/
def smCheckedBy (rows : List SmValueRow) (es : List Event) : List (Nat × SmChecked rows) :=
  (smSightings es).flatMap fun (n, x) => x.instances.flatMap fun i =>
    (rows.filter fun r => r.clause == x.clause && r.figure == i.figure).map fun r => (n, ⟨x, i, r⟩)

/-- The UE sends it, not the network. -/
def fromUe : SmTest := .byUe
def fromNetwork : SmTest := .not .byUe
/-- None of the fields named `f` has one of these values. -/
def noneOf (f : String) (vs : List Nat) : SmTest := .all (vs.map fun v => .not (.has f v))
/-- Some field named `f` has one of these values. -/
def someOfValues (f : String) (vs : List Nat) : SmTest := .any (vs.map fun v => .has f v)
/-- The packet filter does not have both component types. -/
def notBoth (a b : Nat) : SmTest := .not (.and (.has componentType a) (.has componentType b))
/-- The field is there with the value 0. -/
def zeroThere (f : String) : SmTest := .and (.present f) (.is f 0)

/-! ### Capabilities, addresses, types, modes and other single elements -/

def smSingleRows : List SmValueRow := [
  -- 9.11.4.1: the reserved steering values are not sent; for an MA PDU session one ATSSS field at least is not zero; without ATSSS-LL, neither MPTCP, MPQUIC-UDP nor MPQUIC-E
  { clause := "9.11.4.1", figure := "9.11.4.1", holds := .atMost "ATSSS-ST" 3 },
  { clause := "9.11.4.1", figure := "9.11.4.1", given := .and fromUe (.known maSession), holds := .setCount ["ATSSS-ST", "ATSSS-LL", "MPTCP", "MPQUIC-UDP", "MPQUIC-IP", "MPQUIC-E"] 1 6 },
  { clause := "9.11.4.1", figure := "9.11.4.1", given := .is "ATSSS-LL" 0, holds := .all [.not (.set "MPTCP"), .not (.set "MPQUIC-UDP"), .not (.set "MPQUIC-E")] },
  -- 9.11.4.7: a UE writes only 64 kbps, NULL or full rate; NULL without N3 data transfer or without standalone NR; full rate with both
  { clause := "9.11.4.7", figure := "9.11.4.7", given := fromUe, holds := .and (.among "Maximum data rate for uplink" [0, 1, 255]) (.among "Maximum data rate for downlink" [0, 1, 255]) },
  { clause := "9.11.4.7", figure := "9.11.4.7", given := .and fromUe (.known lacksN3OrStandaloneNr), holds := .and (.is "Maximum data rate for uplink" 1) (.is "Maximum data rate for downlink" 1) },
  { clause := "9.11.4.7", figure := "9.11.4.7", given := .and fromUe (.known hasN3AndStandaloneNr), holds := .and (.is "Maximum data rate for uplink" 255) (.is "Maximum data rate for downlink" 255) },
  -- 9.11.4.9: from 17 to 1024 packet filters
  { clause := "9.11.4.9", figure := "9.11.4.9", holds := .and (.atLeast "Maximum number of supported packet filters" 17) (.atMost "Maximum number of supported packet filters" 1024) },
  -- 9.11.4.10: IPv4, IPv6 or IPv4v6 only; from the UE, no SMF link local address
  { clause := "9.11.4.10", figure := "9.11.4.10", holds := .among "PDU session type value" [1, 2, 3] },
  { clause := "9.11.4.10", figure := "9.11.4.10", given := fromUe, holds := .not (.set "SI6LLA") },
  -- 9.11.4.11 and 9.11.4.16: reserved values are not sent
  { clause := "9.11.4.11", figure := "9.11.4.11", holds := .not (.is "PDU session type value" 7) },
  { clause := "9.11.4.16", figure := "9.11.4.16", holds := .not (.among "SSC mode value" [0, 7]) },
  -- 9.11.4.23: the reserved value 0 is not sent
  { clause := "9.11.4.23", figure := "9.11.4.23", holds := .is "CPOI" 1 },
  -- 9.11.4.24: MAX_CID from 1 to 16383; a container of 251 octets at most
  { clause := "9.11.4.24", figure := "9.11.4.24", holds := .and (.atLeast "MAX_CID" 1) (.atMost "MAX_CID" 16383) },
  { clause := "9.11.4.24", figure := "9.11.4.24", given := .present "Additional header compression context parameters container",
    holds := .length "Additional header compression context parameters container" 0 251 },
  -- 9.11.4.26: a residence time too large for the field is all ones but the highest bit of the last octet
  { clause := "9.11.4.26", figure := "9.11.4.26", given := .known residenceTooLarge, holds := .data "UE-DS-TT residence time" [255, 255, 255, 255, 255, 255, 255, 127] },
  -- 9.11.4.29: reserved identity types and protocols are not sent
  { clause := "9.11.4.29", figure := "remote UE context", holds := .and (.among "Remote UE ID type" [1, 2, 3, 4]) (.among "Protocol used by remote UE" [0, 1, 2, 4, 5]) },
  -- 9.11.4.32: reserved pair identities are not sent
  { clause := "9.11.4.32", figure := "9.11.4.32", holds := .atMost "PDU session pair ID" 6 },
  -- 9.11.4.33: a UE writes v1 or v2 only
  { clause := "9.11.4.33", figure := "9.11.4.33", given := fromUe, holds := .among "RSN" [0, 1] },
  -- 9.11.4.41: reserved session types and presence values are not sent
  { clause := "9.11.4.41", figure := "9.11.4.41", holds := .among "PDU session type value" [1, 2, 3, 5] },
  { clause := "9.11.4.41", figure := "non-3GPP device information", holds := .and (.not (.is "I4API" 3)) (.not (.is "I6APPI" 3)) }]

/-- A node writes the single elements of 9.11.4 as their clauses demand: no reserved ATSSS steering value, and for an MA PDU session a UE sets one ATSSS field at least, with MPTCP,
MPQUIC-UDP and MPQUIC-E at 0 when ATSSS-LL is 0; a UE writes a maximum data rate for integrity protection of 64 kbps, NULL or full rate, NULL without N3 data transfer or standalone NR,
full rate with both; from 17 to 1024 packet filters; a PDU address of type IPv4, IPv6 or IPv4v6, without the SMF's link local address when a UE sends it; no reserved PDU session type,
SSC mode or control plane only value; MAX_CID from 1 to 16383 and an additional container of 251 octets at most; a residence time too large for its field as all ones but the highest bit;
no reserved remote UE identity type or protocol; a PDU session pair ID from 0 to 6; a UE writes the RSN v1 or v2; no reserved session type or presence value of an IPv4v6 connection in a non-3GPP device information. -/
abbrev smSingleValuesAsDemanded : Rule (SmChecked smSingleRows) where
  sources := [⟨"24.501", "9.11.4.1"⟩, ⟨"24.501", "9.11.4.7"⟩, ⟨"24.501", "9.11.4.9"⟩, ⟨"24.501", "9.11.4.10"⟩, ⟨"24.501", "9.11.4.11"⟩, ⟨"24.501", "9.11.4.16"⟩, ⟨"24.501", "9.11.4.23"⟩, ⟨"24.501", "9.11.4.24"⟩, ⟨"24.501", "9.11.4.26"⟩, ⟨"24.501", "9.11.4.29"⟩, ⟨"24.501", "9.11.4.32"⟩, ⟨"24.501", "9.11.4.33"⟩, ⟨"24.501", "9.11.4.41"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ smSingleRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := true, clause := "9.11.4.9", content := [0x02, 0x20] }, ⟨"9.11.4.9", [⟨"Maximum number of supported packet filters", 17, []⟩], []⟩,
    { clause := "9.11.4.9", figure := "9.11.4.9", holds := .and (.atLeast "Maximum number of supported packet filters" 17) (.atMost "Maximum number of supported packet filters" 1024) }⟩
  broken := ⟨{ byUe := true, clause := "9.11.4.9", content := [0x01, 0xe0] }, ⟨"9.11.4.9", [⟨"Maximum number of supported packet filters", 15, []⟩], []⟩,
    { clause := "9.11.4.9", figure := "9.11.4.9", holds := .and (.atLeast "Maximum number of supported packet filters" 17) (.atMost "Maximum number of supported packet filters" 1024) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smSingleValuesAsDemanded.watch : Watch smSingleValuesAsDemanded where read := smCheckedBy smSingleRows

/-! ### QoS flow descriptions, mapped EPS bearer contexts, N3QAI -/

def smFlowRows : List SmValueRow := [
  -- 9.11.4.8: no reserved operation; a new bearer comes with its parameters, and so does a modified one
  { clause := "9.11.4.8", figure := "mapped EPS bearer context", holds := .not (.is "Operation code" 0) },
  { clause := "9.11.4.8", figure := "mapped EPS bearer context", given := .is "Operation code" 1, holds := .is "E bit" 1 },
  { clause := "9.11.4.8", figure := "mapped EPS bearer context", given := .and (.is "Operation code" 1) (.is "E bit" 1), holds := .set "Number of EPS parameters" },
  { clause := "9.11.4.8", figure := "mapped EPS bearer context", given := .is "Operation code" 3, holds := .set "Number of EPS parameters" },
  -- 9.11.4.12: the network gives a QFI; no reserved operation or E bit; parameters by operation; no reserved 5QI; a subscribed rate is left out; MFBR not 0 both ways; no EBI from the UE
  { clause := "9.11.4.12", figure := "QoS flow description", given := fromNetwork, holds := .set "QFI" },
  { clause := "9.11.4.12", figure := "QoS flow description", holds := .among "Operation code" [1, 2, 3] },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .is "Operation code" 1, holds := .is "E bit" 1 },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .is "Operation code" 2, holds := .is "E bit" 0 },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .and (.is "Operation code" 2) (.is "E bit" 0), holds := .is "Number of parameters" 0 },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .and (.is "Operation code" 1) (.is "E bit" 1), holds := .set "Number of parameters" },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .is "Operation code" 3, holds := .set "Number of parameters" },
  { clause := "9.11.4.12", figure := "QoS flow description", holds := noneOf "5QI" [0, 255] },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .and fromUe (.known subscribedGfbrUplink), holds := .not (.has "Parameter identifier" 2) },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .and fromUe (.known subscribedGfbrDownlink), holds := .not (.has "Parameter identifier" 3) },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .and fromUe (.known subscribedMfbrUplink), holds := .not (.has "Parameter identifier" 4) },
  { clause := "9.11.4.12", figure := "QoS flow description", given := .and fromUe (.known subscribedMfbrDownlink), holds := .not (.has "Parameter identifier" 5) },
  { clause := "9.11.4.12", figure := "QoS flow description", holds := .not (.and (zeroThere "MFBR uplink value") (zeroThere "MFBR downlink value")) },
  { clause := "9.11.4.12", figure := "QoS flow description", given := fromUe, holds := .not (.has "Parameter identifier" 7) },
  -- 9.11.4.36: no reserved QFI; no reserved 5QI; an ARP priority level from 1 to 15
  { clause := "9.11.4.36", figure := "N3QAI", holds := .not (.has "QFI" 0) },
  { clause := "9.11.4.36", figure := "N3QAI", holds := noneOf "5QI" [0, 255] },
  { clause := "9.11.4.36", figure := "N3QAI parameter", given := .present "ARP", holds := .and (.atLeast "ARP" 1) (.atMost "ARP" 15) }]

/-- A node writes QoS flow descriptions, mapped EPS bearer contexts and N3QAI as their clauses demand: no reserved operation code; a new EPS bearer with its parameter list and a number
of parameters that is not 0, and a modified one with parameters; the network sets a QFI that is not 0; a new QoS flow description has E at 1 and parameters, a deleted one E at 0 and none,
a modified one parameters; no reserved 5QI; a UE that asks for a subscribed GFBR or MFBR leaves that parameter out; no MFBR of 0 kbps for both directions; a UE gives no EPS bearer identity;
an N3QAI has no reserved QFI or 5QI and an ARP priority level from 1 to 15. -/
abbrev smFlowValuesAsDemanded : Rule (SmChecked smFlowRows) where
  sources := [⟨"24.501", "9.11.4.8"⟩, ⟨"24.501", "9.11.4.12"⟩, ⟨"24.501", "9.11.4.36"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ smFlowRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.4.12", content := [] }, ⟨"QoS flow description", [⟨"QFI", 1, []⟩], []⟩,
    { clause := "9.11.4.12", figure := "QoS flow description", given := fromNetwork, holds := .set "QFI" }⟩
  broken := ⟨{ byUe := false, clause := "9.11.4.12", content := [] }, ⟨"QoS flow description", [⟨"QFI", 0, []⟩], []⟩,
    { clause := "9.11.4.12", figure := "QoS flow description", given := fromNetwork, holds := .set "QFI" }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smFlowValuesAsDemanded.watch : Watch smFlowValuesAsDemanded where read := smCheckedBy smFlowRows

/-! ### QoS rules -/

def smRuleRows : List SmValueRow := [
  { clause := "9.11.4.13", figure := "QoS rule", given := fromNetwork, holds := .set "QoS rule identifier" },
  { clause := "9.11.4.13", figure := "QoS rule", given := .and fromNetwork (.present "QFI"), holds := .set "QFI" },
  { clause := "9.11.4.13", figure := "QoS rule", holds := .not (.among "Rule operation code" [0, 7]) },
  { clause := "9.11.4.13", figure := "QoS rule", given := .is "Rule operation code" 2, holds := .all [.is "Length of QoS rule" 1, .not (.present "QoS rule precedence"), .not (.present "QFI")] },
  { clause := "9.11.4.13", figure := "QoS rule", given := .is "Rule operation code" 1, holds := .and (.present "QoS rule precedence") (.present "QFI") },
  { clause := "9.11.4.13", figure := "QoS rule", given := .among "Rule operation code" [2, 6], holds := .is "Number of packet filters" 0 },
  { clause := "9.11.4.13", figure := "QoS rule", given := .among "Rule operation code" [3, 5], holds := .set "Number of packet filters" },
  { clause := "9.11.4.13", figure := "QoS rule", given := .present "QoS rule precedence", holds := .not (.is "QoS rule precedence" 80) },
  { clause := "9.11.4.13", figure := "QoS rule", given := .and fromNetwork (.present "Segregation"), holds := .is "Segregation" 0 },
  { clause := "9.11.4.13", figure := "packet filter", given := .and fromUe (.among "Rule operation code" [1, 3, 4]), holds := .is "Packet filter identifier" 0 }]

/-- A node writes QoS rules as 9.11.4.13 demands: the network sets a QRI and a QFI that are not 0; no reserved rule operation code; a deleted rule has a length of 1, without precedence
or QFI, and a new one has both; deleting a rule or modifying it without its packet filters takes no packet filter, adding filters or deleting some takes at least one; no reserved
precedence 80; the segregation bit is 0 from the network; a UE that asks to create a rule, to add or to replace its filters writes packet filter identifiers 0. -/
abbrev smRuleValuesAsDemanded : Rule (SmChecked smRuleRows) where
  sources := [⟨"24.501", "9.11.4.13"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ smRuleRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.4.13", content := [] }, ⟨"QoS rule", [⟨"Rule operation code", 6, []⟩], []⟩,
    { clause := "9.11.4.13", figure := "QoS rule", holds := .not (.among "Rule operation code" [0, 7]) }⟩
  broken := ⟨{ byUe := false, clause := "9.11.4.13", content := [] }, ⟨"QoS rule", [⟨"Rule operation code", 7, []⟩], []⟩,
    { clause := "9.11.4.13", figure := "QoS rule", holds := .not (.among "Rule operation code" [0, 7]) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smRuleValuesAsDemanded.watch : Watch smRuleValuesAsDemanded where read := smCheckedBy smRuleRows

/-! ### Packet filters, in QoS rules and in non-3GPP delay budgets -/

/-- The rows of a packet filter of 9.11.4.13, for the element of the clause `c`: 9.11.4.13 itself, or 9.11.4.37, whose packet filters follow its figure and table. -/
def filterRows (c : String) : List SmValueRow := [
  { clause := c, figure := "packet filter", holds := .not (.is "Packet filter direction" 0) },
  { clause := c, figure := "packet filter", given := .has componentType 1, holds := .not (.is "Packet filter direction" 1) },
  { clause := c, figure := "packet filter", holds := .and (.count componentType 1 255) (.distinct componentType) },
  { clause := c, figure := "packet filter", holds := .all [notBoth 0x10 0x21, notBoth 0x11 0x23, notBoth 0x40 0x41, notBoth 0x50 0x51, notBoth 0x81 0x88, notBoth 0x82 0x89] },
  { clause := c, figure := "packet filter", given := .has componentType 1, holds := .and (.count componentType 1 1) (.is "Packet filter contents" 1) },
  { clause := c, figure := "packet filter", given := .and (.has componentType 0x87) (.not (.among "Ethertype" [0x0800, 0x86dd])), holds := noneOf componentType ipComponents },
  { clause := c, figure := "packet filter", given := .has componentType 0x91, holds := someOfValues componentType ipComponents },
  { clause := c, figure := "packet filter", holds := .eachAmong componentType definedComponents },
  { clause := c, figure := "packet filter component", given := isComponent 0x91,
    holds := .and (.not (.collide "Payload type" "RTCP packet type" 0)) (.not (.collide "Payload type" "RTCP packet type" 128)) },
  { clause := c, figure := "media identification entry", holds := .setCount ["SSRCPI", "PTPI", "MITPI", "RSHEMPI", "RPTPI"] 1 5 },
  { clause := c, figure := "media identification entry", given := .and (.set "RPTPI") (.not (.set "PTPI")), holds := .or (.set "SSRCPI") (.set "MITPI") },
  { clause := c, figure := "media identification entry", given := .set "PTPI", holds := .and (.together "MITPI" "RSHEMPI") (.not (.set "RPTPI")) },
  { clause := c, figure := "media identification entry", given := .and (.not (.set "PTPI")) (.not (.set "RPTPI")), holds := .and (.together "MITPI" "RSHEMPI") (.or (.set "SSRCPI") (.set "MITPI")) },
  { clause := c, figure := "media identification entry", given := .present "Payload type", holds := .atMost "Payload type" 127 }]
def smFilterRows : List SmValueRow := filterRows "9.11.4.13" ++ filterRows "9.11.4.37"

/-- A node writes the packet filters of QoS rules and of non-3GPP delay budgets as 9.11.4.13 demands: no reserved direction, and match-all not for downlink only; at least one component,
each type once, no IPv4 and IPv6 remote address together, nor local ones, nor a single port and a range on one side, nor a MAC address and a range for one end; match-all alone, in contents
of one octet; with an Ethertype other than IPv4 and IPv6, no IP component; media identification only with an IP component; no reserved component type; payload types and RTCP packet types
that do not collide, even with 128 added; in each media identification entry an indicator at least, an RTCP entry with an SSRC or a MID, an RTP entry with the MID and its header extension
id together and no RTCP packet type, an entry for both with an SSRC, the MID and its id, or all, and payload types from 0 to 127. -/
abbrev smFilterValuesAsDemanded : Rule (SmChecked smFilterRows) where
  sources := [⟨"24.501", "9.11.4.13"⟩, ⟨"24.501", "9.11.4.37"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ smFilterRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.4.13", content := [] }, ⟨"packet filter", [⟨"Packet filter direction", 3, []⟩], []⟩,
    { clause := "9.11.4.13", figure := "packet filter", holds := .not (.is "Packet filter direction" 0) }⟩
  broken := ⟨{ byUe := false, clause := "9.11.4.13", content := [] }, ⟨"packet filter", [⟨"Packet filter direction", 0, []⟩], []⟩,
    { clause := "9.11.4.13", figure := "packet filter", holds := .not (.is "Packet filter direction" 0) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smFilterValuesAsDemanded.watch : Watch smFilterValuesAsDemanded where read := smCheckedBy smFilterRows

/-! ### MBS, ECS address, delay budgets, URSP reports, protocol descriptions -/

def smOtherRows : List SmValueRow := [
  { clause := "9.11.4.30", figure := "multicast MBS session information", holds := .and (.among "Type of multicast MBS session ID" [1, 2, 3]) (.among "MBS operation" [1, 2]) },
  { clause := "9.11.4.31", figure := "received MBS information", given := .not (.among "MD" [3, 4]), holds := .is "Rejection cause" 0 },
  { clause := "9.11.4.31", figure := "NR CGI", holds := .all [.atMost "MNC digit 1" 9, .atMost "MNC digit 2" 9, .or (.atMost "MNC digit 3" 9) (.is "MNC digit 3" 15)] },
  { clause := "9.11.4.31", figure := "NR CGI", given := .known twoDigitMnc, holds := .is "MNC digit 3" 15 },
  { clause := "9.11.4.34", figure := "country", holds := .is "MCC filler" 15 },
  { clause := "9.11.4.34", figure := "country", given := .known twoDigitMcc, holds := .is "MCC digit 3" 15 },
  { clause := "9.11.4.37", figure := "non-3GPP delay budget", holds := .not (.has "QFI" 0) },
  { clause := "9.11.4.38", figure := "URSP rule enforcement report", holds := .set "Number of connection capability identifiers" },
  { clause := "9.11.4.39", figure := "protocol description", given := .is "RTP header extension type" 1, holds := .atLeast "RTP header extension id" 1 },
  { clause := "9.11.4.39", figure := "protocol description", given := .set "PILPI", holds := .count "RTP payload format" 1 1 },
  { clause := "9.11.4.39", figure := "RTP payload information", holds := .eachAtMost "RTP payload type" 127 }]

/-- A node writes the other elements of 9.11.4 as their clauses demand: no reserved type of multicast MBS session ID or MBS operation; a rejection cause only when the MBS join is rejected
or the UE removed, else 0; MNC digits in BCD, the third one 1111 for an MNC of two digits; the high half of the second MCC octet of a country 1111, and the whole octet so for an MCC of
two digits; no reserved QFI in a non-3GPP delay budget; at least one connection capability identifier in a URSP rule enforcement report; an RTP header extension id from 1 when its type
is known; one RTP payload information entry when the list is there; RTP payload types from 0 to 127. -/
abbrev smOtherValuesAsDemanded : Rule (SmChecked smOtherRows) where
  sources := [⟨"24.501", "9.11.4.30"⟩, ⟨"24.501", "9.11.4.31"⟩, ⟨"24.501", "9.11.4.34"⟩, ⟨"24.501", "9.11.4.37"⟩, ⟨"24.501", "9.11.4.38"⟩, ⟨"24.501", "9.11.4.39"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ smOtherRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := true, clause := "9.11.4.38", content := [] }, ⟨"URSP rule enforcement report", [⟨"Number of connection capability identifiers", 1, []⟩], []⟩,
    { clause := "9.11.4.38", figure := "URSP rule enforcement report", holds := .set "Number of connection capability identifiers" }⟩
  broken := ⟨{ byUe := true, clause := "9.11.4.38", content := [] }, ⟨"URSP rule enforcement report", [⟨"Number of connection capability identifiers", 0, []⟩], []⟩,
    { clause := "9.11.4.38", figure := "URSP rule enforcement report", holds := .set "Number of connection capability identifiers" }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smOtherValuesAsDemanded.watch : Watch smOtherValuesAsDemanded where read := smCheckedBy smOtherRows

/-! ### What the text allows -/

def smMayRows : List SmValueRow := [
  { clause := "9.11.4.13", figure := "media identification entry", given := .set "PTPI", holds := .set "SSRCPI" },
  { clause := "9.11.4.13", figure := "media identification entry", given := .set "PTPI", holds := .and (.set "MITPI") (.set "RSHEMPI") },
  { clause := "9.11.4.24", figure := "9.11.4.24", holds := .present "Additional header compression context parameters container" },
  { clause := "9.11.4.34", figure := "9.11.4.34", holds := .set "EAMI" }]

/-- A node may add to an RTP entry of media identification an SSRC, the MID with its header extension id, or both; may add to an IP header compression configuration the parameters of
an additional context; and may give in an ECS address the authentication methods of the ECS. -/
abbrev smValuesMayBeSo : Rule (SmChecked smMayRows) where
  sources := [⟨"24.501", "9.11.4.13"⟩, ⟨"24.501", "9.11.4.24"⟩, ⟨"24.501", "9.11.4.34"⟩]
  strength := .may
  actors := ["UE", "network"]
  applies x := x.row ∈ smMayRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "9.11.4.34", content := [] }, ⟨"9.11.4.34", [⟨"EAMI", 1, []⟩], []⟩, { clause := "9.11.4.34", figure := "9.11.4.34", holds := .set "EAMI" }⟩
  broken := ⟨{ byUe := false, clause := "9.11.4.34", content := [] }, ⟨"9.11.4.34", [⟨"EAMI", 0, []⟩], []⟩, { clause := "9.11.4.34", figure := "9.11.4.34", holds := .set "EAMI" }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smValuesMayBeSo.watch : Watch smValuesMayBeSo where read := smCheckedBy smMayRows

end FiveG.Nas
