import FiveG.Nas.Elements.Meanings

/-! What the text of 24.501 9.11.4 asks of a node that fills in or reads an element, beyond its octets: tables of deeds and of the circumstance that calls for each, one rule for each side and strength. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-- A row of a table: the deed, the circumstance that calls for it ("" for none), and whether it is to be done.
From: none, it is how the tables of this file are written -/
abbrev SmDeedRow := String × String × Bool

/-- What a node of a side did, or did not do, with an element, in a circumstance, among `deeds`.
From: 24.501 9.11.4
Differs: FiveG.Pfcp.ElementTreated, the deeds of PFCP functions, named by a type of their own -/
structure SmTreated (deeds : List String) where
  byUe : Bool
  deed : String
  circumstance : String
  done : Bool
deriving DecidableEq

/-- What the row for this deed and circumstance wants, if there is one. -/
def SmTreated.wanted {deeds : List String} (x : SmTreated deeds) (table : List SmDeedRow) : Option Bool := (table.find? fun r => r.1 == x.deed && r.2.1 == x.circumstance).map (·.2.2)
def smDeedsOf (table : List SmDeedRow) : List String := (table.map (·.1)).foldl (fun l d => if l.contains d then l else l ++ [d]) []
def smTreatedBy (side : Option Bool) (deeds : List String) (es : List Event) : List (Nat × SmTreated deeds) := (smEvents es).filterMap fun (n, e) => match e with
  | .treated u d c b => if (side.map (· == u)).getD true && deeds.contains d then some (n, ⟨u, d, c, b⟩) else none
  | _ => none

/-! ## The UE -/

def smUeRows : List SmDeedRow := [
  ("fills the ATSSS-ST bits as a UE of an earlier release would", "", true),
  ("chooses a 5QI of a GBR QoS flow", "5QI not understood, in a flow with GFBR and MFBR for both directions", true),
  ("chooses a 5QI of a non-GBR QoS flow", "5QI not understood, in a flow with GFBR and MFBR for both directions", false),
  ("chooses a 5QI of a non-GBR QoS flow", "5QI not understood, in a flow without GFBR or MFBR", true),
  ("chooses a 5QI of a GBR QoS flow", "5QI not understood, in a flow without GFBR or MFBR", false),
  ("chooses a 5QI that this release does not define", "5QI not understood", false),
  ("uses the chosen 5QI beyond its internal operations", "5QI not understood", false),
  ("uses the received 5QI in later NAS signalling", "5QI not understood", true),
  ("ignores the media identification entry", "spare RTP payload type in it", true),
  ("takes the control plane only indication as absent", "CPOI value 0", true),
  ("ignores IPAT", "IPAE 0", true),
  ("ignores the ECS address", "spare type of ECS address", true),
  ("ignores the spatial validity condition", "unknown type of spatial validity condition", true),
  ("passes the remaining fields of the ECS address to the upper layers", "type of ECS address unspecified", true),
  ("ignores the QFI value", "spare QFI value in an N3QAI", true),
  ("ignores the QFI value", "spare QFI value in a non-3GPP delay budget", true),
  ("ignores the protocol description entry", "spare transport protocol in it", true),
  ("ignores the RTP payload information entry", "spare RTP payload format in it", true),
  ("ignores the RTP payload type value", "spare RTP payload type in a protocol description", true),
  ("deletes the protocol description of the QoS rule", "protocol description of length 1", true),
  ("adds or replaces the protocol description of the QoS rule", "protocol description longer than 1", true)]

/-- A UE fills ATSSS-ST as a UE of an earlier release; for a 5QI that it does not understand and that is not reserved, it chooses one that this release defines, of a GBR flow when the flow
has both GFBR and both MFBR, of a non-GBR flow when it has none of them, uses it only internally and gives the received one in later NAS signalling; it ignores a media identification entry
with a spare payload type; takes a CPOI of 0 as an absent indication; ignores IPAT when IPAE is 0; ignores an ECS address of spare type and a spatial validity condition of unknown type,
and passes the rest of an ECS address of unspecified type to the upper layers; ignores a spare QFI in an N3QAI or a non-3GPP delay budget, a protocol description entry with a spare
transport protocol, an RTP payload information entry with a spare format and a spare RTP payload type; deletes the protocol description of a QoS rule for an entry of length 1, and adds or
replaces it for a longer one. -/
abbrev smUeTreatsElementsAsTold : Rule (SmTreated (smDeedsOf smUeRows)) where
  sources := [⟨"24.501", "9.11.4.1"⟩, ⟨"24.501", "9.11.4.12"⟩, ⟨"24.501", "9.11.4.13"⟩, ⟨"24.501", "9.11.4.23"⟩, ⟨"24.501", "9.11.4.31"⟩, ⟨"24.501", "9.11.4.34"⟩, ⟨"24.501", "9.11.4.36"⟩, ⟨"24.501", "9.11.4.37"⟩, ⟨"24.501", "9.11.4.39"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted smUeRows).isSome = true
  demands x := x.wanted smUeRows = some x.done
  respected := ⟨true, "ignores IPAT", "IPAE 0", true⟩
  broken := ⟨true, "ignores IPAT", "IPAE 0", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smUeTreatsElementsAsTold.watch : Watch smUeTreatsElementsAsTold where read := smTreatedBy (some true) (smDeedsOf smUeRows)

def smUeShouldRows : List SmDeedRow := [("uses the MCC and MNC of the key domain ID in another context", "", false)]

/-- A UE should not use the MCC and MNC from which an MBS key domain ID is built in another context, such as a comparison with what the lower layers give. -/
abbrev smUeShouldKeepKeyDomainApart : Rule (SmTreated (smDeedsOf smUeShouldRows)) where
  sources := [⟨"24.501", "9.11.4.31"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.byUe = true ∧ (x.wanted smUeShouldRows).isSome = true
  demands x := x.wanted smUeShouldRows = some x.done
  respected := ⟨true, "uses the MCC and MNC of the key domain ID in another context", "", false⟩
  broken := ⟨true, "uses the MCC and MNC of the key domain ID in another context", "", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smUeShouldKeepKeyDomainApart.watch : Watch smUeShouldKeepKeyDomainApart where read := smTreatedBy (some true) (smDeedsOf smUeShouldRows)

/-! ## The network -/

def smNetworkRows : List SmDeedRow := [
  ("considers the 5QI unsupported", "5QI not defined in this release", true),
  ("copies the source and destination addresses from the requested MBS container", "", true),
  ("ignores the URSP rule enforcement reports", "a report with no connection capability identifier", true)]

/-- The network considers a 5QI that this release does not define as unsupported; copies the source and destination addresses of a received MBS container from the requested one; ignores
URSP rule enforcement reports where a report has no connection capability identifier. -/
abbrev smNetworkTreatsElementsAsTold : Rule (SmTreated (smDeedsOf smNetworkRows)) where
  sources := [⟨"24.501", "9.11.4.12"⟩, ⟨"24.501", "9.11.4.31"⟩, ⟨"24.501", "9.11.4.38"⟩]
  strength := .must
  actors := ["network", "SMF"]
  applies x := x.byUe = false ∧ (x.wanted smNetworkRows).isSome = true
  demands x := x.wanted smNetworkRows = some x.done
  respected := ⟨false, "considers the 5QI unsupported", "5QI not defined in this release", true⟩
  broken := ⟨false, "considers the 5QI unsupported", "5QI not defined in this release", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smNetworkTreatsElementsAsTold.watch : Watch smNetworkTreatsElementsAsTold where read := smTreatedBy (some false) (smDeedsOf smNetworkRows)

/-! ## Both sides -/

def smAnyRows : List SmDeedRow := [
  ("discards the parameter", "parameter identifier not supported", true),
  ("sets the parameter to its new value", "extension, parameter given before", true),
  ("deletes the parameter", "replacement, parameter given before and not again", true),
  ("takes the E bit into account", "create or delete operation of a mapped EPS bearer context", false),
  ("takes the request as a syntactical error", "MFBR of 0 kbps for both directions", true),
  ("evaluates the outermost tag", "several C-TAGs or S-TAGs in the Ethernet frame header", true),
  ("supports the No Compression profile", "", true)]

/-- A node discards a parameter of a mapped EPS bearer context, a QoS flow description or an N3QAI whose identifier it does not support; for an extension it sets a parameter given before
to its new value, for a replacement it deletes a parameter given before and not again; it does not look at the E bit of a mapped EPS bearer context created or deleted; it takes a request
of 0 kbps MFBR for both directions as a syntactical error; it evaluates the outermost C-TAG or S-TAG of a frame that has several; it always supports the ROHC No Compression profile. -/
abbrev smNodesTreatElementsAsTold : Rule (SmTreated (smDeedsOf smAnyRows)) where
  sources := [⟨"24.501", "9.11.4.8"⟩, ⟨"24.501", "9.11.4.12"⟩, ⟨"24.501", "9.11.4.13"⟩, ⟨"24.501", "9.11.4.24"⟩, ⟨"24.501", "9.11.4.36"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := (x.wanted smAnyRows).isSome = true
  demands x := x.wanted smAnyRows = some x.done
  respected := ⟨true, "discards the parameter", "parameter identifier not supported", true⟩
  broken := ⟨true, "discards the parameter", "parameter identifier not supported", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smNodesTreatElementsAsTold.watch : Watch smNodesTreatElementsAsTold where read := smTreatedBy none (smDeedsOf smAnyRows)

end FiveG.Nas
