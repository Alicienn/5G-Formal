import FiveG.Security.Cryptography

/-! The values that the schemes of 33.501 annex C and the algorithms of annex D give, computed.
A node declares with `computes` what it computed: the scheme or the algorithm, each value under the name that the rules below give it, and the circumstances. The act `takesRoles` of `FiveG/Security/Events.lean` has told its roles before. It changes nothing in what is under way. A value that is not told is unknown, and a rule that needs it stays silent.
For a scheme, "scheme input" is the plain identity on both sides, and "it conceals" tells whether the SUPI is concealed, as at the UE, or revealed, as at home. "MSIN digits" has one digit in each octet. The outputs are octets, as in a SUCI for an IMSI; in the form of a NAI they are written in hexadecimal. For an algorithm, "MAC" is also the expected MAC of a receiver, and "LENGTH" is in bits. -/
namespace FiveG.Security
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part Said say)

/-- A computation of a scheme that conceals the SUPI, or of a ciphering or integrity algorithm.
From: 33.501 C.3.2, 33.501 D.2.1.1
Differs: FiveG.Security.DerivationAct, the derivation of a key of the hierarchy, with its input string -/
inductive ComputationAct where
  | computes (what : String) (values : List (String × Octets)) (circumstances : List (String × Bool))
deriving DecidableEq

def ComputationAct.words : ComputationAct → String
  | .computes .. => "security: computes a scheme or an algorithm"
def ComputationAct.data : ComputationAct → Octets
  | .computes w v c => join [pack w, pack v, pack c]
def ComputationAct.ofWords (words : String) (o : Octets) : Option ComputationAct :=
  let l := partsOf o
  match words with
  | "security: computes a scheme or an algorithm" => some (.computes (part l 0) (part l 1) (part l 2))
  | _ => none
instance : Said ComputationAct := ⟨ComputationAct.words, ComputationAct.data, ComputationAct.ofWords⟩

/-- A computation as the rules see it. `what`: the scheme or the algorithm. `values`: what went in and what came out, by name. `facts`: the circumstances known.
From: 33.501 C.3.2, 33.501 D.2.1.1
Differs: FiveG.Security.KeyDerivation, which has the function, the key and the input string of a key derivation -/
structure Computation (aspect : String) where
  roles : List String
  what : String
  values : List (String × Octets) := []
  facts : List (String × Bool) := []
deriving DecidableEq

namespace Computation
def value {a : String} (x : Computation a) (name : String) : Option Octets := x.values.lookup name
def get {a : String} (x : Computation a) (name : String) : Octets := (x.value name).getD []
def has {a : String} (x : Computation a) (names : List String) : Bool := names.all fun n => (x.value n).isSome
def conceals {a : String} (x : Computation a) : Bool := x.facts.lookup "it conceals" == some true
def isEcies {a : String} (x : Computation a) : Bool := ["Profile A", "Profile B"].contains x.what
def isCiphering {a : String} (x : Computation a) : Bool := ["NEA0", "128-NEA1", "128-NEA2", "128-NEA3"].contains x.what
def isIntegrity {a : String} (x : Computation a) : Bool := ["NIA0", "128-NIA1", "128-NIA2", "128-NIA3"].contains x.what
def isAlgorithm {a : String} (x : Computation a) : Bool := x.isCiphering || x.isIntegrity
end Computation

/-- The computations of a course of events, each with the roles that its node had then. -/
def computations (aspect : String) (es : List Event) : List (Nat × Computation aspect) :=
  (es.foldl (fun (m : Std.TreeMap String (List String) × List (Nat × Computation aspect)) e => match e with
    | .inside n _ node words o => match SecurityAct.ofWords words o with
      | some (.takesRoles l) => (m.1.insert node l, m.2)
      | _ => match ComputationAct.ofWords words o with
        | some (.computes w v c) => (m.1, (n, { roles := m.1.getD node [], what := w, values := v, facts := c }) :: m.2)
        | none => m
    | .packet _ => m) (∅, [])).2.reverse

/-- The course in which a node, the `i`th, makes this computation. -/
def computationCourse {a : String} (i : Nat) (x : Computation a) : List Event :=
  let node := "Node " ++ toString i
  [say (10 * i) (10 * i) node (SecurityAct.takesRoles x.roles), say (10 * i + 1) (10 * i + 1) node (ComputationAct.computes x.what x.values x.facts)]

/-! What is said is read back as it was said. -/
def spokenComputation : ComputationAct := .computes "NEA0" [("LENGTH", [24]), ("KEYSTREAM", [0, 0, 0])] [("it is uplink", true)]
example : ComputationAct.ofWords spokenComputation.words spokenComputation.data = some spokenComputation := by decide +kernel

/-- The scheme output of 33.501 C.4.3.1. -/
def exampleOutputA : Octets := ephemeralPublicA ++ [0xcb, 0x02, 0x35, 0x24, 0x10] ++ octetsOf 8 0xcddd9e730ef3fa87

/-! ## Schemes: identifier, size and input -/

/-- The scheme that this identifier names, if it is not reserved. -/
def schemeOf (n : Nat) : Option String := if n == 0 then some "null-scheme" else if n == 1 then some "Profile A" else if n == 2 then some "Profile B" else if 12 ≤ n && n ≤ 15 then some "proprietary scheme" else none

/-- Each scheme has its identifier: 0x0 the null scheme, 0x1 profile A, 0x2 profile B, and one of 0xC to 0xF a scheme of the home operator. The values between are reserved for schemes to come. -/
abbrev schemeHasItsIdentifier : Rule (Computation "identifier of a scheme") where
  sources := [⟨"33.501", "C.1"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF", "UDM"]
  applies x := x.value "Protection Scheme Identifier" ≠ none
  demands x := (x.value "Protection Scheme Identifier").map (fun o => schemeOf (bigEndian o)) = some (some x.what)
  respected := { roles := ["UE"], what := "Profile A", values := [("Protection Scheme Identifier", [1])] }
  broken := { roles := ["UE"], what := "Profile A", values := [("Protection Scheme Identifier", [3])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def schemeHasItsIdentifier.watch : Watch schemeHasItsIdentifier where read := computations "identifier of a scheme"

/-- How many octets each scheme adds to its input. -/
def addedOctets : List (String × Nat) := [("null-scheme", 0), ("Profile A", 32 + 8), ("Profile B", 33 + 8)]

/-- The output of the null scheme is as long as its input; that of profile A has 40 octets more, for the public key and the MAC, and that of profile B 41. -/
abbrev schemeOutputHasItsSize : Rule (Computation "size of a scheme output") where
  sources := [⟨"33.501", "C.1"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.has ["scheme input", "scheme output"] = true ∧ x.conceals = true ∧ (addedOctets.lookup x.what).isSome = true
  demands x := (addedOctets.lookup x.what).map (· + (x.get "scheme input").length) = some (x.get "scheme output").length
  respected := { roles := ["UE"], what := "Profile A", values := [("scheme input", exampleInput), ("scheme output", exampleOutputA)], facts := [("it conceals", true)] }
  broken := { roles := ["UE"], what := "Profile A", values := [("scheme input", exampleInput), ("scheme output", exampleOutputA.drop 1)], facts := [("it conceals", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def schemeOutputHasItsSize.watch : Watch schemeOutputHasItsSize where read := computations "size of a scheme output"

/-- A scheme of the home operator adds 3000 octets at most. -/
abbrev proprietaryOutputIsLimited : Rule (Computation "size of a proprietary scheme output") where
  sources := [⟨"33.501", "C.1"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.what = "proprietary scheme" ∧ x.conceals = true ∧ x.has ["scheme input", "scheme output"] = true
  demands x := (x.get "scheme output").length ≤ 3000 + (x.get "scheme input").length
  respected := { roles := ["UE"], what := "proprietary scheme", values := [("scheme input", exampleInput), ("scheme output", List.replicate 1100 7)], facts := [("it conceals", true)] }
  broken := { roles := ["UE"], what := "proprietary scheme", values := [("scheme input", exampleInput), ("scheme output", List.replicate 3006 7)], facts := [("it conceals", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proprietaryOutputIsLimited.watch : Watch proprietaryOutputIsLimited where read := computations "size of a proprietary scheme output"

/-- The null scheme gives back what it gets, both when it conceals and when it reveals. -/
abbrev nullSchemeReturnsItsInput : Rule (Computation "output of the null scheme") where
  sources := [⟨"33.501", "C.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF", "UDM"]
  applies x := x.what = "null-scheme" ∧ x.has ["scheme input", "scheme output"] = true
  demands x := x.get "scheme output" = x.get "scheme input"
  respected := { roles := ["UE"], what := "null-scheme", values := [("scheme input", exampleInput), ("scheme output", exampleInput)] }
  broken := { roles := ["UE"], what := "null-scheme", values := [("scheme input", exampleInput), ("scheme output", exampleInput.reverse)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullSchemeReturnsItsInput.watch : Watch nullSchemeReturnsItsInput where read := computations "output of the null scheme"

/-- Digits in packed BCD, in the order of the MSIN in 24.501. -/
def packedBcd : Octets → Octets
  | a :: b :: r => (a + 16 * b) :: packedBcd r
  | [a] => [a + 0xf0]
  | [] => []

/-- The digits of an MSIN are packed two in an octet, the first of them in bits 1 to 4; with an odd number, bits 5 to 8 of the last octet are 1111. -/
abbrev msinIsInPackedBcd : Rule (Computation "coding of an MSIN") where
  sources := [⟨"33.501", "C.3.1"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.conceals = true ∧ x.has ["MSIN digits", "scheme input"] = true
  demands x := x.get "scheme input" = packedBcd (x.get "MSIN digits")
  respected := { roles := ["UE"], what := "Profile A", values := [("MSIN digits", [0, 0, 1, 0, 0, 2, 0, 8, 6]), ("scheme input", exampleInput)], facts := [("it conceals", true)] }
  broken := { roles := ["UE"], what := "Profile A", values := [("MSIN digits", [0, 0, 1, 0, 0, 2, 0, 8, 6]), ("scheme input", [0x00, 0x10, 0x02, 0x08, 0x6F])], facts := [("it conceals", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def msinIsInPackedBcd.watch : Watch msinIsInPackedBcd where read := computations "coding of an MSIN"

/-! ## Schemes: the keys of ECIES -/

/-- The public key of this private key, as the profile writes it. -/
def publicKeyOf (profile : String) (secret : Octets) : Option Octets := if profile == "Profile A" then some (x25519 secret basePoint25519) else (multiple256 (bigEndian secret) base256).map compressed256

/-- The ephemeral public key is that of the ephemeral private key: for profile A by X25519 with the base point of Curve25519, and for profile B on secp256r1, with point compression. -/
abbrev ephemeralKeyBelongsToItsPair : Rule (Computation "ephemeral public key") where
  sources := [⟨"33.501", "C.3.2"⟩, ⟨"33.501", "C.3.4.0"⟩, ⟨"33.501", "C.3.4.1"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.isEcies = true ∧ x.conceals = true ∧ x.has ["ephemeral private key", "ephemeral public key"] = true
  demands x := publicKeyOf x.what (x.get "ephemeral private key") = some (x.get "ephemeral public key")
  respected := { roles := ["UE"], what := "Profile A", values := [("ephemeral private key", ephemeralPrivateA), ("ephemeral public key", ephemeralPublicA)], facts := [("it conceals", true)] }
  broken := { roles := ["UE"], what := "Profile A", values := [("ephemeral private key", ephemeralPrivateA), ("ephemeral public key", homePublicA)], facts := [("it conceals", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ephemeralKeyBelongsToItsPair.watch : Watch ephemeralKeyBelongsToItsPair where read := computations "ephemeral public key"

/-- The ephemeral public key of profile A has 32 octets and no prefix. That of profile B is compressed: 33 octets, of which the first is 2 or 3. -/
abbrev ephemeralKeyHasItsForm : Rule (Computation "form of the ephemeral public key") where
  sources := [⟨"33.501", "C.3.4.0"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.isEcies = true ∧ x.conceals = true ∧ x.has ["ephemeral public key"] = true
  demands x := if x.what = "Profile A" then (x.get "ephemeral public key").length = 32 else (x.get "ephemeral public key").length = 33 ∧ (x.get "ephemeral public key").headD 0 ∈ [2, 3]
  respected := { roles := ["UE"], what := "Profile B", values := [("ephemeral public key", ephemeralPublicB)], facts := [("it conceals", true)] }
  broken := { roles := ["UE"], what := "Profile B", values := [("ephemeral public key", 4 :: ephemeralPublicB.drop 1)], facts := [("it conceals", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ephemeralKeyHasItsForm.watch : Watch ephemeralKeyHasItsForm where read := computations "form of the ephemeral public key"

/-- The names of the private key that this side has and of the public key that it got. -/
def Computation.ownAndOther {a : String} (x : Computation a) : List String := if x.conceals then ["ephemeral private key", "home network public key"] else ["home network private key", "ephemeral public key"]
/-- It is told whether the SUPI is concealed or revealed. -/
def Computation.sideKnown {a : String} (x : Computation a) : Bool := (x.facts.lookup "it conceals").isSome
/-- The shared secret of this profile; `none` if the public key is no point of the curve. -/
def sharedSecretOf (profile : String) (secret other : Octets) : Option Octets := if profile == "Profile A" then some (x25519 secret other) else ((point256 other).bind (multiple256 (bigEndian secret))).map fun q => inBigEndian 32 q.1

/-- The shared secret comes from the private key of one side and the public key of the other: at the UE its ephemeral private key and the public key of the home network, at home the private key of the home network and the ephemeral public key. Profile A takes X25519; profile B the cofactor Diffie-Hellman primitive, where the cofactor of the curve is 1. -/
abbrev sharedSecretIsComputed : Rule (Computation "shared secret of ECIES") where
  sources := [⟨"33.501", "C.3.2"⟩, ⟨"33.501", "C.3.3"⟩, ⟨"33.501", "C.3.4.0"⟩, ⟨"33.501", "C.3.4.1"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF", "UDM"]
  applies x := x.isEcies = true ∧ x.has (x.ownAndOther ++ ["shared secret"]) = true ∧ x.sideKnown = true
  demands x := sharedSecretOf x.what (x.get (x.ownAndOther.headD "")) (x.get (x.ownAndOther.getD 1 "")) = some (x.get "shared secret")
  respected := { roles := ["UE"], what := "Profile A", values := [("ephemeral private key", ephemeralPrivateA), ("home network public key", homePublicA), ("shared secret", sharedA)], facts := [("it conceals", true)] }
  broken := { roles := ["UE"], what := "Profile A", values := [("ephemeral private key", ephemeralPrivateA), ("home network public key", homePublicA), ("shared secret", sharedB)], facts := [("it conceals", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedSecretIsComputed.watch : Watch sharedSecretIsComputed where read := computations "shared secret of ECIES"

/-- The keying data are 64 octets: 16 for the encryption key, 16 for the first counter block and 32 for the MAC key. The key derivation of ANSI X9.63 with SHA-256 makes them from the shared secret, and the ephemeral public key is the shared information. -/
abbrev keyingDataAreDerived : Rule (Computation "keying data of ECIES") where
  sources := [⟨"33.501", "C.3.2"⟩, ⟨"33.501", "C.3.3"⟩, ⟨"33.501", "C.3.4.0"⟩, ⟨"33.501", "C.3.4.1"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF", "UDM"]
  applies x := x.isEcies = true ∧ x.has ["shared secret", "ephemeral public key", "keying data"] = true
  demands x := x.get "keying data" = x963Kdf (x.get "shared secret") (x.get "ephemeral public key") 64
  respected := { roles := ["UE"], what := "Profile A", values := [("shared secret", sharedA), ("ephemeral public key", ephemeralPublicA), ("keying data", keyingA)] }
  broken := { roles := ["UE"], what := "Profile A", values := [("shared secret", sharedA), ("ephemeral public key", ephemeralPublicA), ("keying data", keyingA.take 48)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyingDataAreDerived.watch : Watch keyingDataAreDerived where read := computations "keying data of ECIES"

/-- From left to right, these octets are the encryption key, the counter block and the MAC key. -/
abbrev keyingDataAreSplit : Rule (Computation "parts of the keying data") where
  sources := [⟨"33.501", "C.3.2"⟩, ⟨"33.501", "C.3.3"⟩, ⟨"33.501", "C.3.4.1"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF", "UDM"]
  applies x := x.isEcies = true ∧ x.has ["keying data", "encryption key", "ICB", "MAC key"] = true
  demands x := (x.get "encryption key" = (x.get "keying data").take 16 ∧ x.get "ICB" = ((x.get "keying data").drop 16).take 16) ∧ x.get "MAC key" = ((x.get "keying data").drop 32).take 32 ∧ (x.get "MAC key").length = 32
  respected := { roles := ["UE"], what := "Profile A", values := [("keying data", keyingA), ("encryption key", keyingA.take 16), ("ICB", (keyingA.drop 16).take 16), ("MAC key", keyingA.drop 32)] }
  broken := { roles := ["UE"], what := "Profile A", values := [("keying data", keyingA), ("encryption key", (keyingA.drop 16).take 16), ("ICB", keyingA.take 16), ("MAC key", keyingA.drop 32)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyingDataAreSplit.watch : Watch keyingDataAreSplit where read := computations "parts of the keying data"

/-! ## Schemes: what ECIES gives -/

/-- The ciphertext, or the plaintext at home, comes from AES-128 in counter mode: the ICB is the first counter block, and the last 32 bits of the block go up by one for each of the next. -/
abbrev textIsCiphered : Rule (Computation "ciphertext of ECIES") where
  sources := [⟨"33.501", "C.3.4.0"⟩, ⟨"33.501", "C.3.4.1"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF", "UDM"]
  applies x := x.isEcies = true ∧ x.has ["encryption key", "ICB", "scheme input", "ciphertext"] = true
  demands x := x.get "ciphertext" = aes128Ctr (x.get "encryption key") (x.get "ICB") (x.get "scheme input")
  respected := { roles := ["UE"], what := "Profile A", values := [("encryption key", keyingA.take 16), ("ICB", (keyingA.drop 16).take 16), ("scheme input", exampleInput), ("ciphertext", [0xcb, 0x02, 0x35, 0x24, 0x10])] }
  broken := { roles := ["UE"], what := "Profile A", values := [("encryption key", keyingA.take 16), ("ICB", (keyingA.drop 16).take 16), ("scheme input", exampleInput), ("ciphertext", exampleInput)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def textIsCiphered.watch : Watch textIsCiphered where read := computations "ciphertext of ECIES"

/-- The MAC tag is the first 8 octets of HMAC with SHA-256 over the ciphertext, with nothing behind it since the second shared information is empty. -/
abbrev tagIsTheMac : Rule (Computation "MAC tag of ECIES") where
  sources := [⟨"33.501", "C.3.4.0"⟩, ⟨"33.501", "C.3.4.1"⟩, ⟨"33.501", "C.3.4.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM", "SIDF", "UDM"]
  applies x := x.isEcies = true ∧ x.has ["MAC key", "ciphertext", "MAC tag"] = true
  demands x := x.get "MAC tag" = (hmacSha256 (x.get "MAC key") (x.get "ciphertext")).take 8
  respected := { roles := ["UE"], what := "Profile A", values := [("MAC key", keyingA.drop 32), ("ciphertext", [0xcb, 0x02, 0x35, 0x24, 0x10]), ("MAC tag", exampleOutputA.drop 37)] }
  broken := { roles := ["UE"], what := "Profile A", values := [("MAC key", keyingA.drop 32), ("ciphertext", [0xcb, 0x02, 0x35, 0x24, 0x10]), ("MAC tag", [0, 0, 0, 0, 0, 0, 0, 0])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tagIsTheMac.watch : Watch tagIsTheMac where read := computations "MAC tag of ECIES"

/-- The scheme output is the ephemeral public key, the ciphertext and the MAC tag, one behind the other. Another parameter may follow in a scheme that needs it, which the two profiles do not. -/
abbrev outputIsPutTogether : Rule (Computation "parts of a scheme output") where
  sources := [⟨"33.501", "C.3.2"⟩]
  strength := .must
  actors := ["UE", "ME", "USIM"]
  applies x := x.isEcies = true ∧ x.conceals = true ∧ x.has ["ephemeral public key", "ciphertext", "MAC tag", "scheme output"] = true
  demands x := x.get "scheme output" = x.get "ephemeral public key" ++ x.get "ciphertext" ++ x.get "MAC tag"
  respected := { roles := ["UE"], what := "Profile A", values := [("ephemeral public key", ephemeralPublicA), ("ciphertext", [0xcb, 0x02, 0x35, 0x24, 0x10]), ("MAC tag", exampleOutputA.drop 37), ("scheme output", exampleOutputA)], facts := [("it conceals", true)] }
  broken := { roles := ["UE"], what := "Profile A", values := [("ephemeral public key", ephemeralPublicA), ("ciphertext", [0xcb, 0x02, 0x35, 0x24, 0x10]), ("MAC tag", exampleOutputA.drop 37), ("scheme output", exampleOutputA.reverse)], facts := [("it conceals", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def outputIsPutTogether.watch : Watch outputIsPutTogether where read := computations "parts of a scheme output"

/-! ## Algorithms -/

/-- The key of a ciphering or integrity algorithm has 128 bits, COUNT 32, BEARER 5 and DIRECTION 1. -/
abbrev inputsHaveTheirSize : Rule (Computation "inputs of an algorithm") where
  sources := [⟨"33.501", "D.2.1.1"⟩, ⟨"33.501", "D.3.1.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.isAlgorithm = true ∧ x.has ["KEY", "COUNT", "BEARER", "DIRECTION"] = true
  demands x := ((x.get "KEY").length = 16 ∧ (x.get "COUNT").length = 4) ∧ bigEndian (x.get "BEARER") < 32 ∧ bigEndian (x.get "DIRECTION") < 2
  respected := { roles := ["AMF"], what := "128-NEA2", values := [("KEY", octetsOf 16 0xd3c5d592327fb11c4035c6680af8c6d1), ("COUNT", octetsOf 4 0x398a59b4), ("BEARER", [0x15]), ("DIRECTION", [1])] }
  broken := { roles := ["AMF"], what := "128-NEA2", values := [("KEY", octetsOf 32 0xd3c5d592327fb11c4035c6680af8c6d1), ("COUNT", octetsOf 4 0x398a59b4), ("BEARER", [0x15]), ("DIRECTION", [1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inputsHaveTheirSize.watch : Watch inputsHaveTheirSize where read := computations "inputs of an algorithm"

/-- DIRECTION is 0 for uplink and 1 for downlink, for NAS as for the radio bearers. -/
abbrev directionTellsTheWay : Rule (Computation "DIRECTION of an algorithm") where
  sources := [⟨"33.501", "D.2.1.1"⟩, ⟨"33.501", "D.3.1.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.isAlgorithm = true ∧ x.has ["DIRECTION"] = true ∧ (x.facts.lookup "it is uplink").isSome = true
  demands x := bigEndian (x.get "DIRECTION") = if x.facts.lookup "it is uplink" = some true then 0 else 1
  respected := { roles := ["AMF"], what := "128-NIA2", values := [("DIRECTION", [1])], facts := [("it is uplink", false)] }
  broken := { roles := ["AMF"], what := "128-NIA2", values := [("DIRECTION", [0])], facts := [("it is uplink", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def directionTellsTheWay.watch : Watch directionTellsTheWay where read := computations "DIRECTION of an algorithm"

/-- The ciphertext is the plaintext with the keystream added to it bit per bit, and the keystream is as long as they are. NEA0 is no exception. Judged for whole octets. -/
abbrev keystreamIsAdded : Rule (Computation "use of a keystream") where
  sources := [⟨"33.501", "D.2.1.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.isCiphering = true ∧ x.has ["PLAINTEXT", "KEYSTREAM", "CIPHERTEXT"] = true
  demands x := (x.get "KEYSTREAM").length = (x.get "PLAINTEXT").length ∧ x.get "CIPHERTEXT" = (x.get "PLAINTEXT").zipWith (· ^^^ ·) (x.get "KEYSTREAM")
  respected := { roles := ["UE"], what := "128-NEA1", values := [("PLAINTEXT", [1, 2, 3]), ("KEYSTREAM", [4, 4, 1]), ("CIPHERTEXT", [5, 6, 2])] }
  broken := { roles := ["UE"], what := "128-NEA1", values := [("PLAINTEXT", [1, 2, 3]), ("KEYSTREAM", [4, 4, 1]), ("CIPHERTEXT", [1, 2, 3])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keystreamIsAdded.watch : Watch keystreamIsAdded where read := computations "use of a keystream"

/-- LENGTH says how long the keystream is and changes none of its bits: with all other inputs the same, a shorter keystream is the beginning of a longer one. Judged for whole octets. -/
abbrev lengthChangesNoBit : Rule (Computation "keystreams of two lengths") where
  sources := [⟨"33.501", "D.2.1.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.isCiphering = true ∧ x.has ["KEYSTREAM", "KEYSTREAM for a greater LENGTH"] = true
  demands x := x.get "KEYSTREAM" = (x.get "KEYSTREAM for a greater LENGTH").take (x.get "KEYSTREAM").length
  respected := { roles := ["UE"], what := "128-NEA1", values := [("KEYSTREAM", [4, 4]), ("KEYSTREAM for a greater LENGTH", [4, 4, 1])] }
  broken := { roles := ["UE"], what := "128-NEA1", values := [("KEYSTREAM", [4, 5]), ("KEYSTREAM for a greater LENGTH", [4, 4, 1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lengthChangesNoBit.watch : Watch lengthChangesNoBit where read := computations "keystreams of two lengths"

/-- The keystream of NEA0 is all zeroes, and has the length that LENGTH gives in bits; the last octet is filled up. -/
abbrev nullKeystreamIsZero : Rule (Computation "keystream of NEA0") where
  sources := [⟨"33.501", "D.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.what = "NEA0" ∧ x.has ["LENGTH", "KEYSTREAM"] = true
  demands x := x.get "KEYSTREAM" = List.replicate ((bigEndian (x.get "LENGTH") + 7) / 8) 0
  respected := { roles := ["UE"], what := "NEA0", values := [("LENGTH", [24]), ("KEYSTREAM", [0, 0, 0])] }
  broken := { roles := ["UE"], what := "NEA0", values := [("LENGTH", [24]), ("KEYSTREAM", [0, 0, 1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullKeystreamIsZero.watch : Watch nullKeystreamIsZero where read := computations "keystream of NEA0"

/-- The code that an integrity algorithm gives has 32 bits. Those of NIA0, MAC and expected MAC alike, are all zeroes. -/
abbrev integrityCodeHasItsSize : Rule (Computation "code of an integrity algorithm") where
  sources := [⟨"33.501", "D.1"⟩, ⟨"33.501", "D.3.1.1"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.isIntegrity = true ∧ x.has ["MAC"] = true
  demands x := (x.get "MAC").length = 4 ∧ (x.what = "NIA0" → x.get "MAC" = [0, 0, 0, 0])
  respected := { roles := ["UE"], what := "NIA0", values := [("MAC", [0, 0, 0, 0])] }
  broken := { roles := ["UE"], what := "NIA0", values := [("MAC", [0, 0, 0, 1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def integrityCodeHasItsSize.watch : Watch integrityCodeHasItsSize where read := computations "code of an integrity algorithm"

/-- COUNT, BEARER and DIRECTION in 38 bits, then 26 zeroes: how 33.401 B.1.3 and B.2.3 begin. -/
def Computation.firstBlock {a : String} (x : Computation a) : Octets := x.get "COUNT" ++ inBigEndian 4 ((bigEndian (x.get "BEARER") * 2 + bigEndian (x.get "DIRECTION")) * 2 ^ 26)

/-- 128-NEA2 is 128-EEA2: AES-128 in counter mode, from a block with COUNT, BEARER, DIRECTION and zeroes. Judged for whole octets, of fewer than 2^36. -/
abbrev secondCipheringIsAes : Rule (Computation "keystream of 128-NEA2") where
  sources := [⟨"33.501", "D.2.1.3"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.what = "128-NEA2" ∧ x.has ["KEY", "COUNT", "BEARER", "DIRECTION", "KEYSTREAM"] = true
  demands x := x.get "KEYSTREAM" = aes128Ctr (x.get "KEY") (x.firstBlock ++ List.replicate 8 0) (List.replicate (x.get "KEYSTREAM").length 0)
  respected := { roles := ["AMF"], what := "128-NEA2", values := [("KEY", octetsOf 16 0xd3c5d592327fb11c4035c6680af8c6d1), ("COUNT", octetsOf 4 0x398a59b4), ("BEARER", [0x15]), ("DIRECTION", [1]), ("KEYSTREAM", octetsOf 16 0x71e57e24710ea81e6398b52bda5f3f94)] }
  broken := { roles := ["AMF"], what := "128-NEA2", values := [("KEY", octetsOf 16 0xd3c5d592327fb11c4035c6680af8c6d1), ("COUNT", octetsOf 4 0x398a59b4), ("BEARER", [0x15]), ("DIRECTION", [0]), ("KEYSTREAM", octetsOf 16 0x71e57e24710ea81e6398b52bda5f3f94)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondCipheringIsAes.watch : Watch secondCipheringIsAes where read := computations "keystream of 128-NEA2"

/-- 128-NIA2 is 128-EIA2: the first 32 bits of CMAC with AES-128 over COUNT, BEARER, DIRECTION, zeroes and the message. Judged for a message of whole octets. -/
abbrev secondIntegrityIsAes : Rule (Computation "code of 128-NIA2") where
  sources := [⟨"33.501", "D.3.1.3"⟩]
  strength := .must
  actors := ["UE", "gNB", "ng-eNB", "AMF"]
  applies x := x.what = "128-NIA2" ∧ x.has ["KEY", "COUNT", "BEARER", "DIRECTION", "MESSAGE", "MAC"] = true
  demands x := x.get "MAC" = (aesCmac (x.get "KEY") (x.firstBlock ++ x.get "MESSAGE")).take 4
  respected := { roles := ["AMF"], what := "128-NIA2", values := [("KEY", octetsOf 16 0xd3c5d592327fb11c4035c6680af8c6d1), ("COUNT", octetsOf 4 0x398a59b4), ("BEARER", [0x1a]), ("DIRECTION", [1]), ("MESSAGE", octetsOf 8 0x484583d5afe082ae), ("MAC", [0xb9, 0x37, 0x87, 0xe6])] }
  broken := { roles := ["AMF"], what := "128-NIA2", values := [("KEY", octetsOf 16 0xd3c5d592327fb11c4035c6680af8c6d1), ("COUNT", octetsOf 4 0x398a59b4), ("BEARER", [0x1a]), ("DIRECTION", [1]), ("MESSAGE", octetsOf 8 0x484583d5afe082af), ("MAC", [0xb9, 0x37, 0x87, 0xe6])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondIntegrityIsAes.watch : Watch secondIntegrityIsAes where read := computations "code of 128-NIA2"

/-! Profile B, and the side of the home network, on the same predicates. -/
example : sharedSecretIsComputed.demands { roles := ["SIDF"], what := "Profile B", values := [("home network private key", homePrivateB), ("ephemeral public key", ephemeralPublicB), ("shared secret", sharedB)], facts := [("it conceals", false)] } := by decide +kernel
example : ephemeralKeyBelongsToItsPair.demands { roles := ["UE"], what := "Profile B", values := [("ephemeral private key", ephemeralPrivateB), ("ephemeral public key", ephemeralPublicB)], facts := [("it conceals", true)] } := by decide +kernel

def computationSubject1 : Subject where
  title := "5G security: schemes: identifier, size and input (33.501 annex C)"
  members := [⟨schemeHasItsIdentifier.watch⟩, ⟨schemeOutputHasItsSize.watch⟩, ⟨proprietaryOutputIsLimited.watch⟩, ⟨nullSchemeReturnsItsInput.watch⟩, ⟨msinIsInPackedBcd.watch⟩]
  scenario := computationCourse 1 schemeHasItsIdentifier.respected ++
    computationCourse 2 schemeOutputHasItsSize.respected ++
    computationCourse 3 proprietaryOutputIsLimited.respected ++
    computationCourse 4 nullSchemeReturnsItsInput.respected ++
    computationCourse 5 msinIsInPackedBcd.respected
  together := Or.inr (by decide +kernel)

def computationSubject2 : Subject where
  title := "5G security: schemes: the keys of ECIES (33.501 annex C)"
  members := [⟨ephemeralKeyBelongsToItsPair.watch⟩, ⟨ephemeralKeyHasItsForm.watch⟩, ⟨sharedSecretIsComputed.watch⟩, ⟨keyingDataAreDerived.watch⟩, ⟨keyingDataAreSplit.watch⟩]
  scenario := computationCourse 1 ephemeralKeyBelongsToItsPair.respected ++
    computationCourse 2 ephemeralKeyHasItsForm.respected ++
    computationCourse 3 sharedSecretIsComputed.respected ++
    computationCourse 4 keyingDataAreDerived.respected ++
    computationCourse 5 keyingDataAreSplit.respected
  together := Or.inr (by decide +kernel)

def computationSubject3 : Subject where
  title := "5G security: schemes: what ECIES gives (33.501 annex C)"
  members := [⟨textIsCiphered.watch⟩, ⟨tagIsTheMac.watch⟩, ⟨outputIsPutTogether.watch⟩]
  scenario := computationCourse 1 textIsCiphered.respected ++
    computationCourse 2 tagIsTheMac.respected ++
    computationCourse 3 outputIsPutTogether.respected
  together := Or.inr (by decide +kernel)

def computationSubject4 : Subject where
  title := "5G security: algorithms (33.501 annex D)"
  members := [⟨inputsHaveTheirSize.watch⟩, ⟨directionTellsTheWay.watch⟩, ⟨keystreamIsAdded.watch⟩, ⟨lengthChangesNoBit.watch⟩, ⟨nullKeystreamIsZero.watch⟩, ⟨integrityCodeHasItsSize.watch⟩, ⟨secondCipheringIsAes.watch⟩, ⟨secondIntegrityIsAes.watch⟩]
  scenario := computationCourse 1 inputsHaveTheirSize.respected ++
    computationCourse 2 directionTellsTheWay.respected ++
    computationCourse 3 keystreamIsAdded.respected ++
    computationCourse 4 lengthChangesNoBit.respected ++
    computationCourse 5 nullKeystreamIsZero.respected ++
    computationCourse 6 integrityCodeHasItsSize.respected ++
    computationCourse 7 secondCipheringIsAes.respected ++
    computationCourse 8 secondIntegrityIsAes.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
