import FiveG.Security.Events
import FiveG.Security.Messages

/-! How each key and each code of the 5G system is derived: the input string, the input key, and the part of the output that is used (33.501 annex A).
A derivation is an act that its node declares, `derives`, after the act `takesRoles` of `FiveG/Security/Events.lean` has told the roles of the node. It changes nothing in what is under way. It says what is derived, with which function and from which key, the values that the node had, each under the name that the tables below give it, the circumstances, and then the string S, the output of the function and the octets that were used. A value or a circumstance that is not told is unknown, and a rule that needs it stays silent.
What is derived goes by its name in the text. Where one name covers two inputs, words tell them apart: "KAUSF of 5G AKA", "KNG-RAN* for a gNB", "KAMF' in mobility", "KAMF' from EPS in a handover". -/
namespace FiveG.Security
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part Said say)

/-- A key or a code that a node derives.
From: 33.501 A.1.1 -/
inductive DerivationAct where
  | derives (product function key : String) (values : List (String × Octets)) (circumstances : List (String × Bool)) (string output result : Octets)
deriving DecidableEq

def DerivationAct.words : DerivationAct → String
  | .derives .. => "security: derives a key"
def DerivationAct.data : DerivationAct → Octets
  | .derives p f k v c s o r => join [pack p, pack f, pack k, pack v, pack c, s, o, r]
def DerivationAct.ofWords (words : String) (o : Octets) : Option DerivationAct :=
  let l := partsOf o
  match words with
  | "security: derives a key" => some (.derives (part l 0) (part l 1) (part l 2) (part l 3) (part l 4) (part l 5) (part l 6) (part l 7))
  | _ => none
instance : Said DerivationAct := ⟨DerivationAct.words, DerivationAct.data, DerivationAct.ofWords⟩

/-- A derivation as the rules see it. `product`: what is derived. `function` and `key`: the names of the function and of the input key. `values`: what the node had, by name; "KEY" is the input key itself. `facts`: the circumstances known. `string`: S. `output`: what the function gave. `result`: what was used of it.
From: 33.501 A.1.1, 33.220 B.2.0 -/
structure KeyDerivation (aspect : String) where
  roles : List String
  product : String
  function : String := "KDF of 33.220"
  key : String := ""
  values : List (String × Octets) := []
  facts : List (String × Bool) := []
  string : Octets := []
  output : Octets := []
  result : Octets := []
deriving DecidableEq

abbrev KeyDerivation.hasRole {a : String} (x : KeyDerivation a) (role : String) : Prop := role ∈ x.roles.flatMap heldRoles
/-- These circumstances hold, and those are known not to. -/
abbrev KeyDerivation.fits {a : String} (x : KeyDerivation a) (so no : List String) : Prop := (∀ f ∈ so, x.facts.lookup f = some true) ∧ ∀ f ∈ no, x.facts.lookup f = some false

/-- The derivations of a course of events, each with the roles that its node had then. -/
def derivations (aspect : String) (es : List Event) : List (Nat × KeyDerivation aspect) :=
  (es.foldl (fun (m : Std.TreeMap String (List String) × List (Nat × KeyDerivation aspect)) e => match e with
    | .inside n _ node words o => match SecurityAct.ofWords words o with
      | some (.takesRoles l) => (m.1.insert node l, m.2)
      | _ => match DerivationAct.ofWords words o with
        | some (.derives p f k v c s u r) => (m.1, (n, { roles := m.1.getD node [], product := p, function := f, key := k, values := v, facts := c, string := s, output := u, result := r }) :: m.2)
        | none => m
    | .packet _ => m) (∅, [])).2.reverse

/-- The course in which a node, the `i`th, makes this derivation. -/
def derivationCourse {a : String} (i : Nat) (x : KeyDerivation a) : List Event :=
  let node := "Node " ++ toString i
  [say (10 * i) (10 * i) node (SecurityAct.takesRoles x.roles), say (10 * i + 1) (10 * i + 1) node (DerivationAct.derives x.product x.function x.key x.values x.facts x.string x.output x.result)]

/-! What is said is read back as it was said. -/
def spokenDerivation : DerivationAct := .derives "KgNB" "KDF of 33.220" "KAMF" [("uplink NAS COUNT", [0, 0, 0, 7]), ("access type distinguisher", [1])] [("f", true)] [0x6e] [1, 2] [2]
example : DerivationAct.ofWords spokenDerivation.words spokenDerivation.data = some spokenDerivation := by decide +kernel

/-! ## The input string and the input key -/

/-- One kind of derivation: what is derived and by whom, the value of FC, the names of the parameters P0, P1... in their order, and the keys that the text gives as input key; none where the key depends on circumstances, which `rightKeyCases` tells.
From: 33.501 A.1.1 -/
structure DerivationRow where
  product : String
  who : List String
  fc : UInt8
  parameters : List String
  keys : List String := []
deriving DecidableEq

/-- A parameter, then its length in two octets. -/
def withLength (p : Octets) : Octets := p ++ [(p.length / 256).toUInt8, (p.length % 256).toUInt8]
/-- S for this row, when all its parameters are known: FC, then each parameter with its length (33.220 B.2.0). -/
def DerivationRow.input (r : DerivationRow) (values : List (String × Octets)) : Option Octets :=
  if r.parameters.all fun p => (values.lookup p).isSome then some (r.fc :: r.parameters.flatMap fun p => withLength ((values.lookup p).getD [])) else none
/-- The derivation is of a row of this table, made by who the row says, with all the parameters known. -/
abbrev KeyDerivation.ofTable {a : String} (x : KeyDerivation a) (rows : List DerivationRow) : Prop :=
  ∃ r ∈ rows, r.product = x.product ∧ (∃ w ∈ r.who, x.hasRole w) ∧ (r.input x.values).isSome = true
/-- It has the string and one of the keys of its row. -/
abbrev KeyDerivation.follows {a : String} (x : KeyDerivation a) (rows : List DerivationRow) : Prop :=
  ∀ r ∈ rows, r.product = x.product → r.input x.values = some x.string ∧ (r.keys = [] ∨ x.key ∈ r.keys)

/-- The serving network name of the examples, in octets. -/
def servingNameOctets : Octets := exampleName.toList.map fun c => c.toNat.toUInt8

def authenticationRows : List DerivationRow :=
  [{ product := "KAUSF of 5G AKA", who := ["ARPF", "UE"], fc := 0x6a, parameters := ["serving network name", "SQN xor AK"], keys := ["CK || IK"] },
   { product := "RES*", who := ["UE"], fc := 0x6b, parameters := ["serving network name", "RAND", "RES"], keys := ["CK || IK"] },
   { product := "XRES*", who := ["ARPF"], fc := 0x6b, parameters := ["serving network name", "RAND", "XRES"], keys := ["CK || IK"] },
   { product := "KSEAF", who := ["AUSF", "UE"], fc := 0x6c, parameters := ["serving network name"], keys := ["KAUSF"] },
   { product := "KAMF", who := ["SEAF", "UE"], fc := 0x6d, parameters := ["identity of the subscriber", "ABBA parameter"], keys := ["KSEAF"] }]

/-- The input string and the input key of what an authentication derives: KAUSF of 5G AKA, RES* and XRES*, KSEAF and KAMF. -/
abbrev authenticationKeysHaveTheirInput : Rule (KeyDerivation "input of the keys of an authentication") where
  sources := [⟨"33.501", "A.2"⟩, ⟨"33.501", "A.4"⟩, ⟨"33.501", "A.6"⟩, ⟨"33.501", "A.7.0"⟩, ⟨"33.501", "A.7.1"⟩]
  strength := .must
  actors := ["UE", "ARPF", "UDM", "AUSF", "SEAF", "AMF"]
  applies x := x.ofTable authenticationRows
  demands x := x.follows authenticationRows
  respected := { roles := ["UDM"], product := "KAUSF of 5G AKA", key := "CK || IK", values := [("serving network name", [0x35, 0x47]), ("SQN xor AK", [1, 2, 3, 4, 5, 6])], string := [0x6a, 0x35, 0x47, 0, 2, 1, 2, 3, 4, 5, 6, 0, 6] }
  broken := { roles := ["UDM"], product := "KAUSF of 5G AKA", key := "CK || IK", values := [("serving network name", [0x35, 0x47]), ("SQN xor AK", [1, 2, 3, 4, 5, 6])], string := [0x6b, 0x35, 0x47, 0, 2, 1, 2, 3, 4, 5, 6, 0, 6] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationKeysHaveTheirInput.watch : Watch authenticationKeysHaveTheirInput where read := derivations "input of the keys of an authentication"

def hierarchyRows : List DerivationRow :=
  ["KNASenc", "KNASint"].map (fun p => { product := p, who := ["AMF", "UE"], fc := 0x69, parameters := ["algorithm type distinguisher", "algorithm identity"], keys := ["KAMF"] }) ++
  ["KRRCenc", "KRRCint", "KUPenc", "KUPint"].map (fun p => { product := p, who := ["gNB", "UE"], fc := 0x69, parameters := ["algorithm type distinguisher", "algorithm identity"], keys := ["KgNB", "KSN"] }) ++
  ["KgNB", "KN3IWF", "KWAGF", "KTNGF", "KTWIF"].map (fun p => { product := p, who := ["AMF", "UE"], fc := 0x6e, parameters := ["uplink NAS COUNT", "access type distinguisher"], keys := ["KAMF"] }) ++
  [{ product := "NH", who := ["AMF", "UE"], fc := 0x6f, parameters := ["SYNC-input"], keys := ["KAMF"] },
   { product := "KNG-RAN* for a gNB", who := ["NG-RAN", "UE"], fc := 0x70, parameters := ["target PCI", "target ARFCN-DL"] },
   { product := "KNG-RAN* for an ng-eNB", who := ["NG-RAN", "UE"], fc := 0x71, parameters := ["target PCI", "target EARFCN-DL"] },
   { product := "KAMF' in mobility", who := ["AMF", "UE"], fc := 0x72, parameters := ["DIRECTION", "COUNT"], keys := ["KAMF"] },
   { product := "KTIPSec", who := ["TNGF", "UE"], fc := 0x84, parameters := ["usage type distinguisher"], keys := ["KTNGF"] },
   { product := "KTNAP", who := ["TNGF", "TWIF", "UE", "N5CW device"], fc := 0x84, parameters := ["usage type distinguisher"], keys := ["KTNGF", "KTWIF"] },
   { product := "KFT", who := ["TNGF", "TWIF", "UE", "N5CW device"], fc := 0x84, parameters := ["usage type distinguisher"], keys := ["KTNGF", "KTWIF"] }]

/-- The input string and the input key of the keys under KAMF: the keys of the algorithms, those of each access, NH, KNG-RAN*, the KAMF' of a mobility within 5G, and those of trusted non-3GPP access. For KNG-RAN* the input key depends on circumstances, and another rule says it. -/
abbrev hierarchyKeysHaveTheirInput : Rule (KeyDerivation "input of the keys under KAMF") where
  sources := [⟨"33.501", "A.8"⟩, ⟨"33.501", "A.9"⟩, ⟨"33.501", "A.10"⟩, ⟨"33.501", "A.11"⟩, ⟨"33.501", "A.12"⟩, ⟨"33.501", "A.13"⟩, ⟨"33.501", "A.22"⟩]
  strength := .must
  actors := ["UE", "AMF", "NG-RAN", "gNB", "ng-eNB", "TNGF", "TWIF", "N5CW device"]
  applies x := x.ofTable hierarchyRows
  demands x := x.follows hierarchyRows
  respected := { roles := ["AMF"], product := "KNASint", key := "KAMF", values := [("algorithm type distinguisher", [2]), ("algorithm identity", [1])], string := [0x69, 2, 0, 1, 1, 0, 1] }
  broken := { roles := ["AMF"], product := "KNASint", key := "KAMF", values := [("algorithm type distinguisher", [2]), ("algorithm identity", [1])], string := [0x69, 1, 0, 1, 2, 0, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hierarchyKeysHaveTheirInput.watch : Watch hierarchyKeysHaveTheirInput where read := derivations "input of the keys under KAMF"

def interworkingRows : List DerivationRow :=
  [{ product := "KASME' in idle mode mobility", who := ["AMF", "UE"], fc := 0x73, parameters := ["uplink NAS COUNT"], keys := ["KAMF"] },
   { product := "KASME' in a handover", who := ["AMF", "UE"], fc := 0x74, parameters := ["downlink NAS COUNT"], keys := ["KAMF"] },
   { product := "KAMF' from EPS in idle mode mobility", who := ["AMF", "UE"], fc := 0x75, parameters := ["uplink NAS COUNT of the enclosed TAU"], keys := ["KASME"] },
   { product := "KAMF' from EPS in a handover", who := ["AMF", "UE"], fc := 0x76, parameters := ["NH"], keys := ["KASME"] },
   { product := "KASME_SRVCC", who := ["AMF", "UE"], fc := 0x7d, parameters := ["downlink NAS COUNT"], keys := ["KAMF"] }]

/-- The input string and the input key of the mapped keys: KASME' for EPS, KAMF' from EPS, in idle mode and in a handover, and KASME_SRVCC for a call that goes on in UTRAN. -/
abbrev mappedKeysHaveTheirInput : Rule (KeyDerivation "input of the mapped keys") where
  sources := [⟨"33.501", "A.14.1"⟩, ⟨"33.501", "A.14.2"⟩, ⟨"33.501", "A.15.1"⟩, ⟨"33.501", "A.15.2"⟩, ⟨"33.501", "A.21"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.ofTable interworkingRows
  demands x := x.follows interworkingRows
  respected := { roles := ["AMF"], product := "KASME' in a handover", key := "KAMF", values := [("downlink NAS COUNT", [0, 0, 1, 7])], string := [0x74, 0, 0, 1, 7, 0, 4] }
  broken := { roles := ["AMF"], product := "KASME' in a handover", key := "KAMF", values := [("downlink NAS COUNT", [0, 0, 1, 7])], string := [0x73, 0, 0, 1, 7, 0, 4] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedKeysHaveTheirInput.watch : Watch mappedKeysHaveTheirInput where read := derivations "input of the mapped keys"

def secondNodeRows : List DerivationRow :=
  [{ product := "KSN", who := ["MN", "UE"], fc := 0x79, parameters := ["SN Counter"] }] ++
  ["KIAB", "KIAB-CU-CP", "KIAB-CU-UP"].map fun p => { product := p, who := ["IAB-node", "IAB-donor"], fc := 0x83, parameters := ["address of the IAB-donor-CU", "address of the DU of the IAB-node"] }

/-- The input string of KSN, the key of a secondary node, and of KIAB, which protects F1 of an IAB-node. Their input key depends on circumstances, and another rule says it. -/
abbrev secondNodeKeysHaveTheirInput : Rule (KeyDerivation "input of KSN and KIAB") where
  sources := [⟨"33.501", "A.16"⟩, ⟨"33.501", "A.23"⟩]
  strength := .must
  actors := ["MN", "NG-RAN", "UE", "IAB-node", "IAB-donor"]
  applies x := x.ofTable secondNodeRows
  demands x := x.follows secondNodeRows
  respected := { roles := ["gNB", "MN"], product := "KSN", key := "KgNB", values := [("SN Counter", [0, 3])], string := [0x79, 0, 3, 0, 2] }
  broken := { roles := ["gNB", "MN"], product := "KSN", key := "KgNB", values := [("SN Counter", [0, 3])], string := [0x79, 0, 3, 0, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondNodeKeysHaveTheirInput.watch : Watch secondNodeKeysHaveTheirInput where read := derivations "input of KSN and KIAB"

def homeCodeRows : List DerivationRow :=
  [{ product := "SoR-MAC-IAUSF", who := ["AUSF", "UE"], fc := 0x77, parameters := ["SoR header", "CounterSoR", "octets of the SoR transparent container after octet 22"], keys := ["KAUSF"] },
   { product := "SoR-MAC-IAUSF without steering data", who := ["AUSF", "UE"], fc := 0x77, parameters := ["SoR header", "CounterSoR"], keys := ["KAUSF"] },
   { product := "SoR-MAC-IUE", who := ["UE"], fc := 0x78, parameters := ["SoR acknowledgement", "CounterSoR"], keys := ["KAUSF"] },
   { product := "SoR-XMAC-IUE", who := ["AUSF"], fc := 0x78, parameters := ["SoR acknowledgement", "CounterSoR"], keys := ["KAUSF"] },
   { product := "UPU-MAC-IAUSF", who := ["AUSF", "UE"], fc := 0x7b, parameters := ["UE Parameters Update Data", "CounterUPU"], keys := ["KAUSF"] },
   { product := "UPU-MAC-IUE", who := ["UE"], fc := 0x7c, parameters := ["UPU acknowledgement", "CounterUPU"], keys := ["KAUSF"] },
   { product := "UPU-XMAC-IUE", who := ["AUSF"], fc := 0x7c, parameters := ["UPU acknowledgement", "CounterUPU"], keys := ["KAUSF"] }]

/-- The input string and the input key of the codes that protect the steering of roaming and the update of the UE parameters, and of those that acknowledge them. Without steering data in the request to the AUSF, the code of the steering has no third parameter. The steering data are what the container holds after its octet 22; the data of an update are those of its container from octet 23 on. -/
abbrev homeCodesHaveTheirInput : Rule (KeyDerivation "input of the codes of the home network") where
  sources := [⟨"33.501", "A.17"⟩, ⟨"33.501", "A.18"⟩, ⟨"33.501", "A.19"⟩, ⟨"33.501", "A.20"⟩]
  strength := .must
  actors := ["UE", "AUSF"]
  applies x := x.ofTable homeCodeRows
  demands x := x.follows homeCodeRows
  respected := { roles := ["UE"], product := "SoR-MAC-IUE", key := "KAUSF", values := [("SoR acknowledgement", [1]), ("CounterSoR", [0, 2])], string := [0x78, 1, 0, 1, 0, 2, 0, 2] }
  broken := { roles := ["UE"], product := "SoR-MAC-IUE", key := "KAUSF", values := [("SoR acknowledgement", [1]), ("CounterSoR", [0, 2])], string := [0x78, 0, 2, 0, 2, 1, 0, 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeCodesHaveTheirInput.watch : Watch homeCodesHaveTheirInput where read := derivations "input of the codes of the home network"

/-- The input key where it depends on circumstances: what is derived, the circumstances that hold, those that are known not to, and the key. -/
def rightKeyCases : List (List String × List String × List String × String) :=
  [(["KNG-RAN* for a gNB", "KNG-RAN* for an ng-eNB"], ["the NCC increases in the handover"], [], "NH"),
   (["KNG-RAN* for a gNB", "KNG-RAN* for an ng-eNB"], ["the source is a gNB"], ["the NCC increases in the handover"], "KgNB"),
   (["KNG-RAN* for a gNB", "KNG-RAN* for an ng-eNB"], ["the source is an ng-eNB"], ["the NCC increases in the handover"], "KeNB"),
   (["KSN"], ["the MN is an ng-eNB"], [], "KeNB"),
   (["KSN"], ["the MN is a gNB"], [], "KgNB"),
   (["KIAB", "KIAB-CU-CP", "KIAB-CU-UP"], ["the IAB-UE and the IAB-donor-CU have KgNB after the IAB-UE setup procedure"], [], "KgNB"),
   (["KIAB", "KIAB-CU-CP", "KIAB-CU-UP"], ["the IAB-UE and the IAB-donor-CU, an SN for EN-DC, have S-KgNB after the dual connectivity procedure"], [], "S-KgNB"),
   (["KIAB", "KIAB-CU-CP", "KIAB-CU-UP"], ["the IAB-UE and the IAB-donor-CU, an SN for NR-DC, have KSN after the dual connectivity procedure"], [], "KSN")]

/-- KNG-RAN* comes from NH when the NCC increases, and else from the current key of the source, KgNB or KeNB. KSN comes from the key of the master node. KIAB comes from the key that the IAB-UE shares with the donor: KgNB after the setup, also with a donor that is the master node, and S-KgNB or KSN when the donor is a secondary node. -/
abbrev derivationTakesTheRightKey : Rule (KeyDerivation "input key that depends on circumstances") where
  sources := [⟨"33.501", "A.11"⟩, ⟨"33.501", "A.12"⟩, ⟨"33.501", "A.16"⟩, ⟨"33.501", "A.23"⟩]
  strength := .must
  actors := ["UE", "NG-RAN", "gNB", "ng-eNB", "MN", "IAB-node", "IAB-donor"]
  applies x := ∃ c ∈ rightKeyCases, x.product ∈ c.1 ∧ x.fits c.2.1 c.2.2.1
  demands x := ∀ c ∈ rightKeyCases, x.product ∈ c.1 → x.fits c.2.1 c.2.2.1 → x.key = c.2.2.2
  respected := { roles := ["gNB"], product := "KNG-RAN* for a gNB", key := "NH", facts := [("the NCC increases in the handover", true)] }
  broken := { roles := ["gNB"], product := "KNG-RAN* for a gNB", key := "KgNB", facts := [("the NCC increases in the handover", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivationTakesTheRightKey.watch : Watch derivationTakesTheRightKey where read := derivations "input key that depends on circumstances"

/-- For KAUSF of 5G AKA, RES* and XRES*, the input key is CK followed by IK. -/
abbrev keyIsCkThenIk : Rule (KeyDerivation "CK and IK as input key") where
  sources := [⟨"33.501", "A.2"⟩, ⟨"33.501", "A.4"⟩]
  strength := .must
  actors := ["UE", "ARPF", "UDM"]
  applies x := x.product ∈ ["KAUSF of 5G AKA", "RES*", "XRES*"] ∧ ∀ n ∈ ["CK", "IK", "KEY"], (x.values.lookup n).isSome = true
  demands x := x.values.lookup "KEY" = some ((x.values.lookup "CK").getD [] ++ (x.values.lookup "IK").getD [])
  respected := { roles := ["UDM"], product := "XRES*", key := "CK || IK", values := [("CK", [1, 2]), ("IK", [3, 4]), ("KEY", [1, 2, 3, 4])] }
  broken := { roles := ["UDM"], product := "XRES*", key := "CK || IK", values := [("CK", [1, 2]), ("IK", [3, 4]), ("KEY", [3, 4, 1, 2])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyIsCkThenIk.watch : Watch keyIsCkThenIk where read := derivations "CK and IK as input key"

/-! ## The function -/

/-- Everything in the five tables of input strings. -/
def kdfProducts : List String := (authenticationRows ++ hierarchyRows ++ interworkingRows ++ secondNodeRows ++ homeCodeRows).map (·.product)
/-- The function of each derivation: for CK' and IK' that of 33.402, for HRES* and HXRES* a plain SHA-256, and for the others the key derivation function of 33.220. -/
def functionOf (product : String) : Option String :=
  if kdfProducts.contains product then some "KDF of 33.220" else if product == "CK' and IK'" then some "KDF of 33.402 A.2" else if ["HRES*", "HXRES*"].contains product then some "SHA-256" else none

/-- Every key of the 5GC is derived with the key derivation function of 33.220, input parameters encoded as there. CK' and IK' are derived as in 33.402 A.2, and HRES* and HXRES* by SHA-256. -/
abbrev derivationUsesItsFunction : Rule (KeyDerivation "function of a derivation") where
  sources := [⟨"33.501", "A.1.1"⟩, ⟨"33.501", "A.3"⟩, ⟨"33.501", "A.5"⟩]
  strength := .must
  actors := ["any"]
  applies x := (functionOf x.product).isSome = true
  demands x := functionOf x.product = some x.function
  respected := { roles := ["SEAF"], product := "HRES*", function := "SHA-256" }
  broken := { roles := ["SEAF"], product := "HRES*", function := "KDF of 33.220" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivationUsesItsFunction.watch : Watch derivationUsesItsFunction where read := derivations "function of a derivation"

/-- The values of FC that belong to 33.501: 0x69 to 0x79, 0x7B to 0x7D, 0x83 and 0x84. -/
def isOwnFc (b : UInt8) : Bool := 0x69 ≤ b && b ≤ 0x79 || 0x7b ≤ b && b ≤ 0x7d || b == 0x83 || b == 0x84

/-- A derivation of 33.501 has an FC out of the values allocated to it. -/
abbrev fcIsAllocated : Rule (KeyDerivation "range of FC") where
  sources := [⟨"33.501", "A.1.2"⟩]
  strength := .must
  actors := ["any"]
  applies x := x.product ∈ kdfProducts ∧ x.string ≠ []
  demands x := x.string.head?.any isOwnFc = true
  respected := { roles := ["AMF"], product := "NH", string := [0x6f] }
  broken := { roles := ["AMF"], product := "NH", string := [0x7a] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fcIsAllocated.watch : Watch fcIsAllocated where read := derivations "range of FC"

/-- CK' and IK' take the serving network name in the place of the access network identity, the P0 of 33.402. -/
abbrev primeKeysTakeTheServingName : Rule (KeyDerivation "network of CK' and IK'") where
  sources := [⟨"33.501", "A.3"⟩]
  strength := .must
  actors := ["UE", "ARPF", "UDM"]
  applies x := x.product = "CK' and IK'" ∧ (x.values.lookup "access network identity").isSome = true ∧ (x.values.lookup "serving network name").isSome = true
  demands x := x.values.lookup "access network identity" = x.values.lookup "serving network name"
  respected := { roles := ["UDM"], product := "CK' and IK'", function := "KDF of 33.402 A.2", values := [("access network identity", servingNameOctets), ("serving network name", servingNameOctets)] }
  broken := { roles := ["UDM"], product := "CK' and IK'", function := "KDF of 33.402 A.2", values := [("access network identity", [0x57, 0x4c, 0x41, 0x4e]), ("serving network name", servingNameOctets)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def primeKeysTakeTheServingName.watch : Watch primeKeysTakeTheServingName where read := derivations "network of CK' and IK'"

/-- HRES* of the SEAF is hashed from RAND followed by RES*, and HXRES* of the AUSF from RAND followed by XRES*, with neither an FC nor lengths. -/
abbrev hashedResponseHasItsInput : Rule (KeyDerivation "input of HRES* and HXRES*") where
  sources := [⟨"33.501", "A.5"⟩]
  strength := .must
  actors := ["SEAF", "AMF", "AUSF"]
  applies x := ∃ c ∈ [("SEAF", "HRES*", "RES*"), ("AUSF", "HXRES*", "XRES*")], x.hasRole c.1 ∧ x.product = c.2.1 ∧ (x.values.lookup "RAND").isSome = true ∧ (x.values.lookup c.2.2).isSome = true
  demands x := x.string = (x.values.lookup "RAND").getD [] ++ (x.values.lookup (if x.product = "HRES*" then "RES*" else "XRES*")).getD []
  respected := { roles := ["AUSF"], product := "HXRES*", function := "SHA-256", values := [("RAND", [1, 2]), ("XRES*", [3, 4])], string := [1, 2, 3, 4] }
  broken := { roles := ["AUSF"], product := "HXRES*", function := "SHA-256", values := [("RAND", [1, 2]), ("XRES*", [3, 4])], string := [3, 4, 1, 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hashedResponseHasItsInput.watch : Watch hashedResponseHasItsInput where read := derivations "input of HRES* and HXRES*"

/-! ## The values of the parameters -/

/-- The parameters whose length the text gives: in which derivations, the name, and the least and the greatest number of octets. "KEY" is the input key, where the text gives its length. -/
def parameterLengths : List (List String × String × Nat × Nat) :=
  [(["KAUSF of 5G AKA"], "SQN xor AK", 6, 6), (["RES*", "XRES*"], "RAND", 16, 16), (["RES*"], "RES", 4, 16), (["XRES*"], "XRES", 4, 16),
   (["KNASenc", "KNASint", "KRRCenc", "KRRCint", "KUPenc", "KUPint"], "algorithm type distinguisher", 1, 1), (["KNASenc", "KNASint", "KRRCenc", "KRRCint", "KUPenc", "KUPint"], "algorithm identity", 1, 1),
   (["KgNB", "KN3IWF", "KWAGF", "KTNGF", "KTWIF"], "uplink NAS COUNT", 4, 4), (["KgNB", "KN3IWF", "KWAGF", "KTNGF", "KTWIF"], "access type distinguisher", 1, 1),
   (["NH"], "SYNC-input", 32, 32), (["KNG-RAN* for a gNB", "KNG-RAN* for an ng-eNB"], "target PCI", 2, 2), (["KNG-RAN* for a gNB"], "target ARFCN-DL", 3, 3), (["KNG-RAN* for an ng-eNB"], "target EARFCN-DL", 3, 3),
   (["KAMF' in mobility"], "DIRECTION", 1, 1), (["KAMF' in mobility"], "COUNT", 4, 4),
   (["KASME' in idle mode mobility"], "uplink NAS COUNT", 4, 4), (["KASME' in a handover", "KASME_SRVCC"], "downlink NAS COUNT", 4, 4), (["KAMF' from EPS in idle mode mobility"], "uplink NAS COUNT of the enclosed TAU", 4, 4), (["KAMF' from EPS in a handover"], "NH", 32, 32),
   (["KSN"], "SN Counter", 2, 2), (["SoR-MAC-IUE", "SoR-XMAC-IUE"], "SoR acknowledgement", 1, 1), (["UPU-MAC-IUE", "UPU-XMAC-IUE"], "UPU acknowledgement", 1, 1),
   (["KTIPSec", "KTNAP", "KFT"], "usage type distinguisher", 1, 1),
   (["KAMF", "KNASenc", "KNASint", "KRRCenc", "KRRCint", "KUPenc", "KUPint", "KgNB", "KN3IWF", "KWAGF", "KTNGF", "KTWIF", "NH", "KNG-RAN* for a gNB", "KNG-RAN* for an ng-eNB", "KTIPSec", "KTNAP", "KFT"], "KEY", 32, 32)]

/-- Each parameter has the length that its clause gives: a NAS COUNT four octets, a PCI two, a carrier frequency three, a response of the authentication four to sixteen. An input key that is said to have 256 bits has them. -/
abbrev parametersHaveTheirLength : Rule (KeyDerivation "length of the parameters") where
  sources := [⟨"33.501", "A.2"⟩, ⟨"33.501", "A.4"⟩, ⟨"33.501", "A.7.0"⟩, ⟨"33.501", "A.8"⟩, ⟨"33.501", "A.9"⟩, ⟨"33.501", "A.10"⟩, ⟨"33.501", "A.11"⟩, ⟨"33.501", "A.12"⟩, ⟨"33.501", "A.13"⟩, ⟨"33.501", "A.14.1"⟩, ⟨"33.501", "A.14.2"⟩, ⟨"33.501", "A.15.1"⟩, ⟨"33.501", "A.15.2"⟩, ⟨"33.501", "A.16"⟩, ⟨"33.501", "A.18"⟩, ⟨"33.501", "A.20"⟩, ⟨"33.501", "A.21"⟩, ⟨"33.501", "A.22"⟩]
  strength := .must
  actors := ["any"]
  applies x := ∃ c ∈ parameterLengths, x.product ∈ c.1 ∧ (x.values.lookup c.2.1).isSome = true
  demands x := ∀ c ∈ parameterLengths, x.product ∈ c.1 → ∀ v ∈ x.values.lookup c.2.1, c.2.2.1 ≤ v.length ∧ v.length ≤ c.2.2.2
  respected := { roles := ["gNB"], product := "KNG-RAN* for a gNB", values := [("target PCI", [1, 44]), ("target ARFCN-DL", [9, 154, 160])] }
  broken := { roles := ["gNB"], product := "KNG-RAN* for a gNB", values := [("target PCI", [1, 44]), ("target ARFCN-DL", [0, 9, 154, 160])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersHaveTheirLength.watch : Watch parametersHaveTheirLength where read := derivations "length of the parameters"

/-- The parameters whose value the text gives: in which derivations, the circumstance needed or "" for none, the name and the value. -/
def parameterValues : List (List String × String × String × Octets) :=
  [(["KNASenc"], "", "algorithm type distinguisher", [1]), (["KNASint"], "", "algorithm type distinguisher", [2]), (["KRRCenc"], "", "algorithm type distinguisher", [3]), (["KRRCint"], "", "algorithm type distinguisher", [4]), (["KUPenc"], "", "algorithm type distinguisher", [5]), (["KUPint"], "", "algorithm type distinguisher", [6]),
   (["KgNB"], "", "access type distinguisher", [1]), (["KN3IWF", "KWAGF", "KTWIF", "KTNGF"], "", "access type distinguisher", [2]),
   (["KTWIF"], "", "uplink NAS COUNT", [0, 0, 0, 0]), (["KWAGF"], "it is for an AUN3 device", "uplink NAS COUNT", [0, 0, 0, 0]),
   (["KAMF' in mobility"], "it is a handover", "DIRECTION", [1]), (["KAMF' in mobility"], "it is a mobility registration update", "DIRECTION", [0]),
   (["SoR-MAC-IUE", "SoR-XMAC-IUE"], "", "SoR acknowledgement", [1]), (["UPU-MAC-IUE", "UPU-XMAC-IUE"], "", "UPU acknowledgement", [1]),
   (["KTIPSec"], "", "usage type distinguisher", [1]), (["KTNAP"], "", "usage type distinguisher", [2]), (["KFT"], "", "usage type distinguisher", [3])]

/-- The distinguishers of the algorithms, of the accesses and of the uses have the values of their tables. DIRECTION is 1 in a handover and 0 in a mobility registration update. An acknowledgement is 1. The uplink NAS COUNT is 0 for KTWIF, and for the KWAGF of an AUN3 device, because these devices have no NAS over non-3GPP access. -/
abbrev parametersHaveTheirValue : Rule (KeyDerivation "fixed values of the parameters") where
  sources := [⟨"33.501", "A.8"⟩, ⟨"33.501", "A.9"⟩, ⟨"33.501", "A.13"⟩, ⟨"33.501", "A.18"⟩, ⟨"33.501", "A.20"⟩, ⟨"33.501", "A.22"⟩]
  strength := .must
  actors := ["any"]
  applies x := ∃ c ∈ parameterValues, x.product ∈ c.1 ∧ (c.2.1 = "" ∨ x.facts.lookup c.2.1 = some true) ∧ (x.values.lookup c.2.2.1).isSome = true
  demands x := ∀ c ∈ parameterValues, x.product ∈ c.1 → (c.2.1 = "" ∨ x.facts.lookup c.2.1 = some true) → ∀ v ∈ x.values.lookup c.2.2.1, v = c.2.2.2
  respected := { roles := ["UE"], product := "KNASint", values := [("algorithm type distinguisher", [2])] }
  broken := { roles := ["UE"], product := "KNASint", values := [("algorithm type distinguisher", [1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersHaveTheirValue.watch : Watch parametersHaveTheirValue where read := derivations "fixed values of the parameters"

/-- The parameters that repeat another value that the node has: in which derivation, the circumstances that hold, those that are known not to, the name, and the name of the other value. -/
def parameterOrigins : List (String × List String × List String × String × String) :=
  [("KAMF", ["the SUPI is an IMSI"], [], "identity of the subscriber", "IMSI"),
   ("KAMF", ["the SUPI is a network specific identifier"], [], "identity of the subscriber", "NAI"),
   ("KAMF", ["the SUPI is a GLI"], [], "identity of the subscriber", "GLI in the form of a NAI"),
   ("KAMF", ["the SUPI is a GCI"], [], "identity of the subscriber", "GCI in the form of a NAI"),
   ("KAMF", [], [], "ABBA parameter", "ABBA parameter provided by the SEAF"),
   ("NH", ["it is the initial NH derivation"], [], "SYNC-input", "newly derived KgNB"),
   ("NH", [], ["it is the initial NH derivation"], "SYNC-input", "previous NH"),
   ("KAMF' in mobility", ["it is a handover"], [], "COUNT", "downlink NAS COUNT of 3GPP access"),
   ("KAMF' in mobility", ["it is a mobility registration update"], [], "COUNT", "uplink NAS COUNT of 3GPP access used in the Registration Request"),
   ("SoR-MAC-IAUSF", ["the SoR header was received from the requester"], [], "SoR header", "received SoR header"),
   ("SoR-MAC-IAUSF without steering data", ["the SoR header was received from the requester"], [], "SoR header", "received SoR header"),
   ("SoR-MAC-IAUSF", [], ["the SoR header was received from the requester"], "SoR header", "SoR header constructed as in 24.501 9.11.3.51"),
   ("SoR-MAC-IAUSF without steering data", [], ["the SoR header was received from the requester"], "SoR header", "SoR header constructed as in 24.501 9.11.3.51"),
   ("SoR-MAC-IAUSF", [], [], "octets of the SoR transparent container after octet 22", "steering data of the request to the AUSF"),
   ("KIAB-CU-CP", ["the IAB-donor-CU has its control plane and its user plane apart"], [], "address of the IAB-donor-CU", "IP address of the IAB-donor-CU-CP"),
   ("KIAB-CU-UP", ["the IAB-donor-CU has its control plane and its user plane apart"], [], "address of the IAB-donor-CU", "IP address of the IAB-donor-CU-UP")]

/-- Where a parameter comes from. In KAMF the identity is the IMSI, or the NAI, GLI or GCI written as a NAI, as the type of the SUPI has it, and the ABBA parameter is that of the SEAF. The first NH comes from the new KgNB and each later one from the NH before it. In KAMF' the COUNT is the downlink one in a handover and the uplink one of the Registration Request in an update, both of 3GPP access. The code of the steering takes the SoR header of the requester or else the one that the AUSF constructs, and the very data given to the AUSF. With a donor in two parts, each KIAB takes the address of its part. -/
abbrev parametersComeFromTheirOrigin : Rule (KeyDerivation "origin of the parameters") where
  sources := [⟨"33.501", "A.7.0"⟩, ⟨"33.501", "A.7.1"⟩, ⟨"33.501", "A.10"⟩, ⟨"33.501", "A.13"⟩, ⟨"33.501", "A.17"⟩, ⟨"33.501", "A.23"⟩]
  strength := .must
  actors := ["any"]
  applies x := ∃ c ∈ parameterOrigins, x.product = c.1 ∧ x.fits c.2.1 c.2.2.1 ∧ (x.values.lookup c.2.2.2.1).isSome = true ∧ (x.values.lookup c.2.2.2.2).isSome = true
  demands x := ∀ c ∈ parameterOrigins, x.product = c.1 → x.fits c.2.1 c.2.2.1 → ∀ v ∈ x.values.lookup c.2.2.2.1, ∀ w ∈ x.values.lookup c.2.2.2.2, v = w
  respected := { roles := ["AMF"], product := "NH", facts := [("it is the initial NH derivation", false)], values := [("SYNC-input", [7, 7]), ("previous NH", [7, 7]), ("newly derived KgNB", [1, 1])] }
  broken := { roles := ["AMF"], product := "NH", facts := [("it is the initial NH derivation", false)], values := [("SYNC-input", [1, 1]), ("previous NH", [7, 7]), ("newly derived KgNB", [1, 1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersComeFromTheirOrigin.watch : Watch parametersComeFromTheirOrigin where read := derivations "origin of the parameters"

/-- Without steering data in the request to the AUSF, the code of the steering is made without the third parameter; with them, it is made with it. -/
abbrev steeringDataAreInTheCode : Rule (KeyDerivation "steering data in the code") where
  sources := [⟨"33.501", "A.17"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.product ∈ ["SoR-MAC-IAUSF", "SoR-MAC-IAUSF without steering data"] ∧ (x.facts.lookup "the request to the AUSF has steering data").isSome = true
  demands x := x.product = if x.facts.lookup "the request to the AUSF has steering data" = some true then "SoR-MAC-IAUSF" else "SoR-MAC-IAUSF without steering data"
  respected := { roles := ["AUSF"], product := "SoR-MAC-IAUSF", facts := [("the request to the AUSF has steering data", true)] }
  broken := { roles := ["AUSF"], product := "SoR-MAC-IAUSF without steering data", facts := [("the request to the AUSF has steering data", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringDataAreInTheCode.watch : Watch steeringDataAreInTheCode where read := derivations "steering data in the code"

/-- These octets are the serving network name of 6.1.1.4. -/
def isServingName (o : Octets) : Bool := let l := o.map fun b => Char.ofNat b.toNat
  l.take 3 == "5G:".toList && (isPlmnNetwork (l.drop 3) || isPlmnNetwork ((l.drop 3).take 29) && (l.drop 32).length == 12 && l[32]? == some ':' && (l.drop 33).all fun c => c.isDigit || ('A' ≤ c && c ≤ 'F'))

/-- The serving network name in a derivation is the one of 6.1.1.4: the service code "5G", a colon and the identifier of the serving network. -/
abbrev derivationHasTheServingName : Rule (KeyDerivation "serving network name") where
  sources := [⟨"33.501", "A.2"⟩, ⟨"33.501", "A.3"⟩, ⟨"33.501", "A.4"⟩, ⟨"33.501", "A.6"⟩]
  strength := .must
  actors := ["UE", "ARPF", "UDM", "AUSF"]
  applies x := x.product ∈ ["KAUSF of 5G AKA", "CK' and IK'", "RES*", "XRES*", "KSEAF"] ∧ (x.values.lookup "serving network name").isSome = true
  demands x := (x.values.lookup "serving network name").all isServingName = true
  respected := { roles := ["AUSF"], product := "KSEAF", values := [("serving network name", servingNameOctets)] }
  broken := { roles := ["AUSF"], product := "KSEAF", values := [("serving network name", servingNameOctets.drop 3)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def derivationHasTheServingName.watch : Watch derivationHasTheServingName where read := derivations "serving network name"

/-- The second parameter of KAUSF is the exclusive or of SQN and AK, octet by octet. Without an AK, AK counts as zeros, and the parameter is SQN itself. -/
abbrev sequenceIsHiddenByAk : Rule (KeyDerivation "SQN and AK") where
  sources := [⟨"33.501", "A.2"⟩]
  strength := .must
  actors := ["UE", "ARPF", "UDM"]
  applies x := x.product = "KAUSF of 5G AKA" ∧ (x.values.lookup "SQN xor AK").isSome = true ∧ (x.values.lookup "SQN").isSome = true ∧ (x.facts.lookup "AK is used" = some false ∨ x.facts.lookup "AK is used" = some true ∧ (x.values.lookup "AK").isSome = true)
  demands x := x.values.lookup "SQN xor AK" = if x.facts.lookup "AK is used" = some true then some (((x.values.lookup "SQN").getD []).zipWith (· ^^^ ·) ((x.values.lookup "AK").getD [])) else x.values.lookup "SQN"
  respected := { roles := ["UDM"], product := "KAUSF of 5G AKA", facts := [("AK is used", true)], values := [("SQN", [0, 0, 0, 0, 1, 32]), ("AK", [1, 1, 1, 1, 1, 1]), ("SQN xor AK", [1, 1, 1, 1, 0, 33])] }
  broken := { roles := ["UDM"], product := "KAUSF of 5G AKA", facts := [("AK is used", true)], values := [("SQN", [0, 0, 0, 0, 1, 32]), ("AK", [1, 1, 1, 1, 1, 1]), ("SQN xor AK", [0, 0, 0, 0, 1, 32])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sequenceIsHiddenByAk.watch : Watch sequenceIsHiddenByAk where read := derivations "SQN and AK"

/-- The identity in KAMF is a string of characters: for an IMSI its digits, fifteen at most; for a NAI, a GLI or a GCI a name with "@" in it. -/
abbrev identityIsACharacterString : Rule (KeyDerivation "identity as characters") where
  sources := [⟨"33.501", "A.7.0"⟩]
  strength := .must
  actors := ["UE", "SEAF", "AMF"]
  applies x := x.product = "KAMF" ∧ (x.values.lookup "identity of the subscriber").isSome = true ∧ ∃ f ∈ ["the SUPI is an IMSI", "the SUPI is a network specific identifier", "the SUPI is a GLI", "the SUPI is a GCI"], x.facts.lookup f = some true
  demands x := ∀ v ∈ x.values.lookup "identity of the subscriber", if x.facts.lookup "the SUPI is an IMSI" = some true then v ≠ [] ∧ v.length ≤ 15 ∧ ∀ b ∈ v, 0x30 ≤ b ∧ b ≤ 0x39 else (0x40 : UInt8) ∈ v
  respected := { roles := ["AMF"], product := "KAMF", facts := [("the SUPI is an IMSI", true)], values := [("identity of the subscriber", [0x31, 0x32, 0x33, 0x34, 0x35, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x31])] }
  broken := { roles := ["AMF"], product := "KAMF", facts := [("the SUPI is an IMSI", true)], values := [("identity of the subscriber", [0x21, 0x43, 0x05, 0, 0, 0, 0, 0x10])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityIsACharacterString.watch : Watch identityIsACharacterString where read := derivations "identity as characters"

/-- The identity of the algorithm is in the four low bits of its octet, and the four high bits are zero. -/
abbrev algorithmIdentityIsInTheLowBits : Rule (KeyDerivation "octet of the algorithm identity") where
  sources := [⟨"33.501", "A.8"⟩]
  strength := .must
  actors := ["UE", "AMF", "gNB"]
  applies x := x.product ∈ ["KNASenc", "KNASint", "KRRCenc", "KRRCint", "KUPenc", "KUPint"] ∧ (x.values.lookup "algorithm identity").isSome = true
  demands x := ∀ v ∈ x.values.lookup "algorithm identity", (∀ b ∈ v, b < 16) ∧ ∀ i ∈ x.values.lookup "identifier of the selected algorithm", v = i
  respected := { roles := ["AMF"], product := "KNASenc", values := [("algorithm identity", [2]), ("identifier of the selected algorithm", [2])] }
  broken := { roles := ["AMF"], product := "KNASenc", values := [("algorithm identity", [0x20]), ("identifier of the selected algorithm", [2])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def algorithmIdentityIsInTheLowBits.watch : Watch algorithmIdentityIsInTheLowBits where read := derivations "octet of the algorithm identity"

/-! ## The output -/

/-- How many octets at the end of the output are used: 16 for RES*, XRES*, HRES*, HXRES* and the codes of the home network; as many as the algorithm needs for its key; all 32 for KIAB. -/
def usedOctets {a : String} (x : KeyDerivation a) : Option Nat :=
  if ["RES*", "XRES*", "HRES*", "HXRES*", "SoR-MAC-IAUSF", "SoR-MAC-IAUSF without steering data", "SoR-MAC-IUE", "SoR-XMAC-IUE", "UPU-MAC-IAUSF", "UPU-MAC-IUE", "UPU-XMAC-IUE"].contains x.product then some 16
  else if ["KNASenc", "KNASint", "KRRCenc", "KRRCint", "KUPenc", "KUPint"].contains x.product then (x.values.lookup "length in octets of the key of the algorithm").bind fun v => v.head?.map (·.toNat)
  else if ["KIAB", "KIAB-CU-CP", "KIAB-CU-UP"].contains x.product then some 32 else none

/-- What is used is the end of the output: the 128 last bits for the responses, their hashes and the codes of the home network, as many of the last bits as the key of the algorithm has, and the whole output for KIAB. -/
abbrev endOfTheOutputIsUsed : Rule (KeyDerivation "part of the output that is used") where
  sources := [⟨"33.501", "A.4"⟩, ⟨"33.501", "A.5"⟩, ⟨"33.501", "A.8"⟩, ⟨"33.501", "A.17"⟩, ⟨"33.501", "A.18"⟩, ⟨"33.501", "A.19"⟩, ⟨"33.501", "A.20"⟩, ⟨"33.501", "A.23"⟩]
  strength := .must
  actors := ["any"]
  applies x := (usedOctets x).any (· ≤ 32) = true ∧ x.output.length = 32
  demands x := ∀ n ∈ usedOctets x, x.result = x.output.drop (32 - n)
  respected := { roles := ["UE"], product := "RES*", output := List.replicate 16 1 ++ List.replicate 16 2, result := List.replicate 16 2 }
  broken := { roles := ["UE"], product := "RES*", output := List.replicate 16 1 ++ List.replicate 16 2, result := List.replicate 16 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endOfTheOutputIsUsed.watch : Watch endOfTheOutputIsUsed where read := derivations "part of the output that is used"

/-! ## Together -/

def derivationInputSubject : Subject where
  title := "5G security: function, input string and input key of each derivation (33.501 annex A)"
  members := [⟨authenticationKeysHaveTheirInput.watch⟩, ⟨hierarchyKeysHaveTheirInput.watch⟩, ⟨mappedKeysHaveTheirInput.watch⟩, ⟨secondNodeKeysHaveTheirInput.watch⟩, ⟨homeCodesHaveTheirInput.watch⟩, ⟨derivationTakesTheRightKey.watch⟩, ⟨keyIsCkThenIk.watch⟩, ⟨derivationUsesItsFunction.watch⟩, ⟨fcIsAllocated.watch⟩, ⟨primeKeysTakeTheServingName.watch⟩, ⟨hashedResponseHasItsInput.watch⟩]
  scenario := derivationCourse 1 authenticationKeysHaveTheirInput.respected ++
    derivationCourse 2 hierarchyKeysHaveTheirInput.respected ++
    derivationCourse 3 mappedKeysHaveTheirInput.respected ++
    derivationCourse 4 secondNodeKeysHaveTheirInput.respected ++
    derivationCourse 5 homeCodesHaveTheirInput.respected ++
    derivationCourse 6 derivationTakesTheRightKey.respected ++
    derivationCourse 7 keyIsCkThenIk.respected ++
    derivationCourse 8 derivationUsesItsFunction.respected ++
    derivationCourse 9 fcIsAllocated.respected ++
    derivationCourse 10 primeKeysTakeTheServingName.respected ++
    derivationCourse 11 hashedResponseHasItsInput.respected
  together := Or.inr (by decide +kernel)

def derivationValuesSubject : Subject where
  title := "5G security: parameters and output of each derivation (33.501 annex A)"
  members := [⟨parametersHaveTheirLength.watch⟩, ⟨parametersHaveTheirValue.watch⟩, ⟨parametersComeFromTheirOrigin.watch⟩, ⟨steeringDataAreInTheCode.watch⟩, ⟨derivationHasTheServingName.watch⟩, ⟨sequenceIsHiddenByAk.watch⟩, ⟨identityIsACharacterString.watch⟩, ⟨algorithmIdentityIsInTheLowBits.watch⟩, ⟨endOfTheOutputIsUsed.watch⟩]
  scenario := derivationCourse 1 parametersHaveTheirLength.respected ++
    derivationCourse 2 parametersHaveTheirValue.respected ++
    derivationCourse 3 ({ parametersComeFromTheirOrigin.respected with values := [("SYNC-input", List.replicate 32 7), ("previous NH", List.replicate 32 7)] } : KeyDerivation "origin of the parameters") ++
    derivationCourse 4 steeringDataAreInTheCode.respected ++
    derivationCourse 5 derivationHasTheServingName.respected ++
    derivationCourse 6 sequenceIsHiddenByAk.respected ++
    derivationCourse 7 identityIsACharacterString.respected ++
    derivationCourse 8 algorithmIdentityIsInTheLowBits.respected ++
    derivationCourse 9 endOfTheOutputIsUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
