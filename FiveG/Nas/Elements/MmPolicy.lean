import FiveG.Nas.Elements.MmFigures

/-! The elements of UE policy delivery (24.501 D.6): how a node writes them, what their values mean, as what a receiver takes a value that is not used, and what a node does with them,
as tables read by one rule each. The figures and the lengths are in `MmFigures.lean`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

def mmPolicyFigureClauses : List String := [
  "D.6.2", "D.6.3", "D.6.4", "D.6.5", "D.6.6", "D.6.7", "D.6.8"]
/-- An element of UE policy delivery (24.501 D.6) follows its figure to its last octet: each field in its place, a field that a flag, a type or a length announces there
and no other, each list as long as its number or its length says, and each entry as long as its own length says. -/
abbrev mmPolicyFollowTheirFigure : Rule (MmWritten mmPolicyTable) where
  sources := [⟨"24.501", "D.6.2"⟩, ⟨"24.501", "D.6.3"⟩, ⟨"24.501", "D.6.4"⟩, ⟨"24.501", "D.6.5"⟩, ⟨"24.501", "D.6.6"⟩, ⟨"24.501", "D.6.7"⟩, ⟨"24.501", "D.6.8"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := mmPolicyFigureClauses.contains x.seen.clause = true
  demands x := x.follows = true
  respected := ⟨{ byUe := false, clause := "D.6.7", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "D.6.7", content := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmPolicyFollowTheirFigure.watch : Watch mmPolicyFollowTheirFigure where read := mmWrittenOf mmPolicyTable

/-- The value part of an element of UE policy delivery (24.501 D.6) is no shorter and no longer than its clause allows, without the IEI and the length octets. -/
abbrev mmPolicyLengthsAreInRange : Rule (MmWritten mmPolicyTable) where
  sources := [⟨"24.501", "D.6.2"⟩, ⟨"24.501", "D.6.3"⟩, ⟨"24.501", "D.6.4"⟩, ⟨"24.501", "D.6.5"⟩, ⟨"24.501", "D.6.6"⟩, ⟨"24.501", "D.6.7"⟩, ⟨"24.501", "D.6.8"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.bounds.isSome = true
  demands x := ∀ b ∈ x.bounds, b.1 ≤ x.seen.content.length ∧ x.seen.content.length ≤ b.2
  respected := ⟨{ byUe := false, clause := "D.6.7", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "D.6.7", content := [1, 0, 0, 0] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmPolicyLengthsAreInRange.watch : Watch mmPolicyLengthsAreInRange where read := mmWrittenOf mmPolicyTable

/-- Every spare bit and every spare octet of an element of UE policy delivery (24.501 D.6) that follows its figure is 0, in the element and in each entry inside it. -/
abbrev mmPolicySpareBitsAreZero : Rule (MmWritten mmPolicyTable) where
  sources := [⟨"24.501", "D.6.2"⟩, ⟨"24.501", "D.6.5"⟩, ⟨"24.501", "D.6.7"⟩, ⟨"24.501", "D.6.8"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.follows = true
  demands x := ∀ g ∈ x.got, g.name = "spare" → g.value = 0
  respected := ⟨{ byUe := false, clause := "D.6.7", content := [1] }⟩
  broken := ⟨{ byUe := false, clause := "D.6.7", content := [3] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmPolicySpareBitsAreZero.watch : Watch mmPolicySpareBitsAreZero where read := mmWrittenOf mmPolicyTable

def mmPolicyRows : List SmValueRow := [
  { clause := "D.6.2", figure := "sublist contents", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "D.6.2", figure := "sublist contents", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "D.6.2", figure := "UE policy part contents", holds := (.among "UE policy part type" [1, 2, 3, 4, 5, 6]) },
  { clause := "D.6.2", figure := "sublist contents", holds := (.count "Instruction contents" 1 65535) },
  { clause := "D.6.3", figure := "UE policy section management subresult", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "D.6.3", figure := "UE policy section management subresult", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "D.6.3", figure := "UE policy section management subresult", holds := (.atLeast "Number of results" 1) },
  { clause := "D.6.4", figure := "UPSI sublist contents", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "D.6.4", figure := "UPSI sublist contents", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "D.6.4", figure := "UPSI sublist contents", holds := (.count "UPSC" 1 65535) },
  { clause := "D.6.4", figure := "D.6.4", given := (.known (fact "without UPSIs to list")), holds := (.is "length of the value part" 0) },
  { clause := "D.6.8", figure := "PLMN ID of a descriptor", given := (.present "MCC digit 1"), holds := (.all [(.atMost "MCC digit 1" 9), (.atMost "MCC digit 2" 9), (.atMost "MCC digit 3" 9), (.atMost "MNC digit 1" 9), (.atMost "MNC digit 2" 9), (.among "MNC digit 3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15])]) },
  { clause := "D.6.8", figure := "PLMN ID of a descriptor", given := (.all [(.present "MCC digit 1"), (.known (fact "writing a PLMN whose MNC has two digits"))]), holds := (.is "MNC digit 3" 15) },
  { clause := "D.6.8", figure := "D.6.8", holds := (.not (.among "Replacement type" [0, 3])) },
  { clause := "D.6.8", figure := "network descriptor entry", holds := (.among "Network descriptor entry type" [1, 2, 3]) },
  { clause := "D.6.8", figure := "tuple contents", holds := (.atLeast "Number of network descriptor entries" 1) },
  { clause := "D.6.8", figure := "network descriptor entry", holds := (.all [(SmTest.implies (.is "Network descriptor entry type" 1) (.atLeast "Number of PLMN IDs" 1)), (SmTest.implies (.is "Network descriptor entry type" 2) (.atLeast "Number of MCCs" 1))]) },
  { clause := "D.6.8", figure := "network descriptor entry", given := (.present "Odd MCC digit 1"), holds := (.all [(.atMost "Odd MCC digit 1" 9), (.atMost "Odd MCC digit 2" 9), (.atMost "Odd MCC digit 3" 9)]) }]

/-- A node writes the elements of UE policy delivery (24.501 D.6) with the values that their clauses demand. D.6.2: decimal digits in MCC and MNC, the third MNC digit
1111 when there are two, third digit 1111 for an MNC of two digits, no reserved UE policy part type, one instruction at least in a sublist; D.6.3: decimal digits in MCC
and MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits, one result at least in a subresult; D.6.4: decimal digits in MCC and
MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits, one UPSC at least in a sublist, a length of 0 when the list holds no UPSI;
D.6.8: decimal digits in MCC and MNC, the third MNC digit 1111 when there are two, third digit 1111 for an MNC of two digits, no reserved replacement type, no reserved
network descriptor entry type, one network descriptor entry at least in a tuple, one PLMN ID or MCC at least in an entry of their type, decimal digits in an odd MCC. -/
abbrev mmPolicyValuesAsDemanded : Rule (SmChecked mmPolicyRows) where
  sources := [⟨"24.501", "D.6.2"⟩, ⟨"24.501", "D.6.3"⟩, ⟨"24.501", "D.6.4"⟩, ⟨"24.501", "D.6.8"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.row ∈ mmPolicyRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ byUe := false, clause := "D.6.8", content := [] }, ⟨"D.6.8", [⟨"Replacement type", 1, []⟩], []⟩,
    { clause := "D.6.8", figure := "D.6.8", holds := (.not (.among "Replacement type" [0, 3])) }⟩
  broken := ⟨{ byUe := false, clause := "D.6.8", content := [] }, ⟨"D.6.8", [⟨"Replacement type", 0, []⟩], []⟩,
    { clause := "D.6.8", figure := "D.6.8", holds := (.not (.among "Replacement type" [0, 3])) }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmPolicyValuesAsDemanded.watch : Watch mmPolicyValuesAsDemanded where read := mmCheckedBy mmPolicyRows

def mmPolicyMeanings1 : List SmMeaning :=
  smWhole "D.6.2" "sublist contents" "the MCC is coded as E.212 annex A says" ++
  smValues "D.6.2" "UE policy part contents" "UE policy part type" [(1, "the part is a URSP, encoded as 24.526 says"),
    (2, "the part is an ANDSP, encoded as 24.526 says"), (3, "the part is a V2XP, encoded as 24.588 says"), (4, "the part is a ProSeP, encoded as 24.555 says"),
    (5, "the part is an A2XP, encoded as 24.578 says"), (6, "the part is an RSLPP, encoded as 24.514 says")] ++
  smWhole "D.6.2" "instruction contents" "the UPSC is the one that the PCF chose" ++
  smWhole "D.6.3" "UE policy section management subresult" "the MCC is coded as E.212 annex A says" ++
  smWhole "D.6.3" "result" "the failed instruction order is the place, from 1 on, of the instruction that failed in its sublist" ++
  smIf "D.6.3" "result" (.is "Cause" 111) "the cause is a protocol error that is not specified" ++
  smWhole "D.6.3" "result" "the UPSC is the one that the PCF chose" ++
  smWhole "D.6.4" "UPSI sublist contents" "the MCC is coded as E.212 annex A says" ++
  smWhole "D.6.4" "UPSC of a sublist" "the UPSC is the one that the PCF chose" ++
  smFlags "D.6.5" "D.6.5" [("SupportANDSP", "the UE supports ANDSP"), ("EPSURSP", "the UE supports URSP provisioning in EPS"),
    ("SVPSU", "the UE supports VPS URSP"), ("SupportRURE", "the UE supports the report of URSP rule enforcement"),
    ("E802CSTAG", "the UE supports the traffic descriptor of extended 802.1Q C-TAG and S-TAG PCP and DEI")] ++
  smWhole "D.6.6" "OS Id" "the OS Id is a UUID of RFC 9562" ++
  smValues "D.6.7" "D.6.7" "NSSUI" [(0, "the UE may accept a URSP signalled by an SNPN that it did not subscribe to"),
    (1, "the UE may not accept a URSP signalled by an SNPN that it did not subscribe to")] ++
  smWhole "D.6.8" "PLMN ID of a descriptor" "the MCC is coded as E.212 annex A says" ++
  smValues "D.6.8" "D.6.8" "Replacement type" [(1, "the tuples given replace those with the same tuple ID"), (2, "the tuples given are the full list")]
def mmPolicyMeanings2 : List SmMeaning :=
  smValues "D.6.8" "network descriptor entry" "Network descriptor entry type" [(1, "the entry gives one or more VPLMNs"), (2, "the entry gives one or more MCCs"),
    (3, "the entry stands for any VPLMN")] ++
  smIf "D.6.8" "network descriptor entry" (.is "Network descriptor entry type" 2) "the MCCs go by pairs on 3 octets, and an odd one comes last on 2 octets whose last 4 bits are spare" ++
  smWhole "D.6.8" "tuple contents" "each UPSC of a tuple is that of a UE policy section of the HPLMN with URSP parts alone, whose rules apply to the VPLMN and its equivalent PLMNs"
def mmPolicyMeanings : List SmMeaning := mmPolicyMeanings1 ++ mmPolicyMeanings2

/-- What the values of an element of UE policy delivery (24.501 D.6) stand for is so when a node writes it: a flag says what it names, a value what its table gives it,
an identifier what follows it, and a field that another specification codes is coded as that one says. A value that says the contrary makes the fact not so. -/
abbrev mmPolicyMeanWhatTheTextSays : Rule (MmMeant mmPolicyMeanings) where
  sources := [⟨"24.501", "D.6.2"⟩, ⟨"24.501", "D.6.3"⟩, ⟨"24.501", "D.6.4"⟩, ⟨"24.501", "D.6.5"⟩, ⟨"24.501", "D.6.6"⟩, ⟨"24.501", "D.6.7"⟩, ⟨"24.501", "D.6.8"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.meaning ∈ mmPolicyMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"D.6.7", "D.6.7", (.all [.yes, .present "NSSUI", .is "NSSUI" 1]), "the UE may not accept a URSP signalled by an SNPN that it did not subscribe to", true⟩, true⟩
  broken := ⟨⟨"D.6.7", "D.6.7", (.all [.yes, .present "NSSUI", .is "NSSUI" 1]), "the UE may not accept a URSP signalled by an SNPN that it did not subscribe to", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmPolicyMeanWhatTheTextSays.watch : Watch mmPolicyMeanWhatTheTextSays where read := mmMeantBy mmPolicyMeanings

def mmPolicyUnusedValues : List SmUnusedValue := [
  ⟨"D.6.3", "Cause", ((List.range 256).filter (· ≠ 111)), 111, none⟩]

/-- A receiver takes a value that the text leaves unused in an element of UE policy delivery (24.501 D.6) as the text says. D.6.3: Cause, an unused value taken by any
receiver as 111. -/
abbrev mmPolicyUnusedValuesAreTakenAsTold : Rule (MmTaken mmPolicyUnusedValues) where
  sources := [⟨"24.501", "D.6.3"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.unused.isSome = true
  demands x := x.unused.map (·.taken) = some x.taken
  respected := ⟨true, "D.6.3", "Cause", 1, 111⟩
  broken := ⟨true, "D.6.3", "Cause", 1, 112⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmPolicyUnusedValuesAreTakenAsTold.watch : Watch mmPolicyUnusedValuesAreTakenAsTold where read := mmTakenBy mmPolicyUnusedValues

def mmPolicyNetworkDeedRows : List SmDeedRow := [
  ("gives the PLMN ID part of its SNPN identity in the UE policy section management sublist", "PCF in an SNPN", true),
  ("ignores the EPSURSP bit", "entity of EPS that receives it", true)]

/-- The network does with the elements of UE policy delivery (24.501 D.6) what their clauses say. D.6.2: gives the PLMN ID part of its SNPN identity in the UE policy
section management sublist (PCF in an SNPN); D.6.5: ignores the EPSURSP bit (entity of EPS that receives it). -/
abbrev mmPolicyNetworkTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmPolicyNetworkDeedRows)) where
  sources := [⟨"24.501", "D.6.2"⟩, ⟨"24.501", "D.6.5"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.byUe = false ∧ (x.wanted mmPolicyNetworkDeedRows).isSome = true
  demands x := x.wanted mmPolicyNetworkDeedRows = some x.done
  respected := ⟨false, "gives the PLMN ID part of its SNPN identity in the UE policy section management sublist", "PCF in an SNPN", true⟩
  broken := ⟨false, "gives the PLMN ID part of its SNPN identity in the UE policy section management sublist", "PCF in an SNPN", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmPolicyNetworkTreatsThemAsTold.watch : Watch mmPolicyNetworkTreatsThemAsTold where read := mmTreatedBy (some false) (smDeedsOf mmPolicyNetworkDeedRows)

def mmPolicyUeDeedRows : List SmDeedRow := [
  ("gives the PLMN ID part of the SNPN identity in the UE policy section management subresult", "UE in SNPN access operation mode", true),
  ("gives the PLMN ID part of the SNPN identity in the UPSI sublist", "UE in SNPN access operation mode", true),
  ("ignores the NSSUI bit", "EHPLMN list empty or absent, and bit received from an RPLMN that is not the HPLMN", true),
  ("ignores the NSSUI bit", "EHPLMN list not empty, and bit received from an RPLMN that is not an EHPLMN", true),
  ("ignores the NSSUI bit", "bit received from an RSNPN that is not the subscribed SNPN", true)]

/-- A UE does with the elements of UE policy delivery (24.501 D.6) what their clauses say. D.6.3: gives the PLMN ID part of the SNPN identity in the UE policy section
management subresult (UE in SNPN access operation mode); D.6.4: gives the PLMN ID part of the SNPN identity in the UPSI sublist (UE in SNPN access operation mode);
D.6.7: ignores the NSSUI bit (EHPLMN list empty or absent, and bit received from an RPLMN that is not the HPLMN), ignores the NSSUI bit (EHPLMN list not empty, and bit
received from an RPLMN that is not an EHPLMN), ignores the NSSUI bit (bit received from an RSNPN that is not the subscribed SNPN). -/
abbrev mmPolicyUeTreatsThemAsTold : Rule (SmTreated (smDeedsOf mmPolicyUeDeedRows)) where
  sources := [⟨"24.501", "D.6.3"⟩, ⟨"24.501", "D.6.4"⟩, ⟨"24.501", "D.6.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted mmPolicyUeDeedRows).isSome = true
  demands x := x.wanted mmPolicyUeDeedRows = some x.done
  respected := ⟨true, "gives the PLMN ID part of the SNPN identity in the UE policy section management subresult", "UE in SNPN access operation mode", true⟩
  broken := ⟨true, "gives the PLMN ID part of the SNPN identity in the UE policy section management subresult", "UE in SNPN access operation mode", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmPolicyUeTreatsThemAsTold.watch : Watch mmPolicyUeTreatsThemAsTold where read := mmTreatedBy (some true) (smDeedsOf mmPolicyUeDeedRows)

end FiveG.Nas
