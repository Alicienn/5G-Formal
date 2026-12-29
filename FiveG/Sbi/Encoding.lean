import FiveG.Sbi.Connections

/-! Percent-encoding of the components of URIs and of form bodies (29.500 5.2.10). -/
namespace FiveG.Sbi

/-- Texts that a node writes as a part of a URI or of a form body: one text, or those of an array.
From: 29.500 5.2.10.2, 29.500 5.2.10.3
Also: URL encoding -/
structure UriPartWritten where
  place : UriPlace
  meant : List String
  written : String
deriving DecidableEq

/-- The characters that 5.2.10.2 lists: the reserved ones of RFC 3986, then four others. -/
def encodedInUris : List Char := "!#$&'()*+,/:;=?@[]".toList ++ ['\x22', '%', '{', '}']
/-- The characters that 5.2.10.3 lists: the reserved ones of RFC 1738, then seven others. -/
def encodedInForms : List Char := "&/:;=?@".toList ++ ['\x22', '%', ',', '[', ']', '{', '}']

/-- The octets of `meant`, written one after the other in `written`: each one percent-encoded, or as it is if it is an ASCII character that `encoded` does not have; a space as "+", or as %20 if `spaceAsPercent`. -/
def writes (encoded : List Char) (spaceAsPercent : Bool) : (meant : List UInt8) → (written : List Char) → Bool
  | [], w => w.isEmpty
  | o :: r, '%' :: a :: b :: w => (match hexDigit a, hexDigit b with | some m, some n => m * 16 + n == o.toNat | _, _ => false) && (o != 32 || spaceAsPercent) && writes encoded spaceAsPercent r w
  | o :: r, c :: w => (if o == 32 then c == '+' else o < 128 && c.toNat == o.toNat && !encoded.contains c) && writes encoded spaceAsPercent r w
  | _ :: _, [] => false
/-- The pieces of what is written that stand for the texts: for an array, what is between the commas. -/
def UriPartWritten.pieces (x : UriPartWritten) : List String := if x.place == .arrayInQuery then Http.pieces ',' x.written.toList [] else [x.written]
def writesAll (encoded : List Char) (spaceAsPercent : Bool) : List String → List String → Bool
  | [], [] => true
  | m :: r, w :: s => writes encoded spaceAsPercent (utf8Of m) w.toList && writesAll encoded spaceAsPercent r s
  | _, _ => false

/-- In a component of a URI, such as a path segment or the value of a query parameter, the characters of `encodedInUris` are percent-encoded, and a space is written %20 or "+". This holds too for URIs in JSON attributes, and in header parameters defined as a URI or an absolute path. In the value of a query parameter that is an array of strings, the commas of the strings are encoded, and a comma stands between two strings. -/
abbrev uriComponentsAreEncoded : Rule UriPartWritten where
  sources := [⟨"29.500", "5.2.10.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.place ≠ .formBody
  demands x := writesAll encodedInUris true x.meant x.pieces = true
  respected := ⟨.component, ["a/b c-d"], "a%2Fb+c%2Dd"⟩
  broken := ⟨.component, ["a/b"], "a/b"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uriComponentsAreEncoded.watch : Watch uriComponentsAreEncoded where read := inActs fun _ a => match a with | .writes p m w => [⟨p, m, w⟩] | _ => []

/-- In a body of type "application/x-www-form-urlencoded", the characters of `encodedInForms` are percent-encoded, and a space is written "+". -/
abbrev formBodiesAreEncoded : Rule UriPartWritten where
  sources := [⟨"29.500", "5.2.10.1"⟩, ⟨"29.500", "5.2.10.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.place = .formBody
  demands x := writesAll encodedInForms false x.meant x.pieces = true
  respected := ⟨.formBody, ["a/b c(d"], "a%2Fb+c%28d"⟩
  broken := ⟨.formBody, ["a b"], "a%20b"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def formBodiesAreEncoded.watch : Watch formBodiesAreEncoded where read := inActs fun _ a => match a with | .writes p m w => [⟨p, m, w⟩] | _ => []

/-- Other characters may be percent-encoded in a component of a URI. In a form body, any character of `encodedInUris` may be. -/
abbrev otherCharactersMayBeEncoded : Rule UriPartWritten where
  sources := [⟨"29.500", "5.2.10.2"⟩, ⟨"29.500", "5.2.10.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := ∃ l ∈ decodeMarked x.written.toList, ∃ p ∈ l, p.2 = true ∧ if x.place = .formBody then p.1 ∉ encodedInForms ∧ p.1 ∈ encodedInUris else p.1 ∉ encodedInUris ∧ p.1 ≠ ' '
  respected := ⟨.component, ["a/b c-d"], "a%2Fb+c%2Dd"⟩
  broken := ⟨.component, ["abc"], "abc"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherCharactersMayBeEncoded.watch : Watch otherCharactersMayBeEncoded where read := inActs fun _ a => match a with | .writes p m w => [⟨p, m, w⟩] | _ => []

/-- In the parts of a URI that convey generic data, such as a path segment or the value of a query parameter, the characters that RFC 3986 reserves are not used as they are, but for the "+" that stands for a space. -/
abbrev reservedCharactersStayDelimiters : Rule UriPartWritten where
  sources := [⟨"29.500", "5.2.10.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.place = .component
  demands x := ∀ c ∈ x.written.toList, c ∈ "!#$&'()*,/:;=?@[]".toList → False
  respected := ⟨.component, ["a/b c-d"], "a%2Fb+c%2Dd"⟩
  broken := ⟨.component, ["a:b"], "a:b"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservedCharactersStayDelimiters.watch : Watch reservedCharactersStayDelimiters where read := inActs fun _ a => match a with | .writes p m w => [⟨p, m, w⟩] | _ => []

/-- A part of a URI that a node received, and the text that it takes it to mean.
From: 29.500 5.2.10.2 -/
structure UriPartRead where
  written : String
  understood : String
deriving DecidableEq
/-- The receiver of a URI percent-decodes it. A "+" may stand for a space. -/
abbrev receivedUriIsDecoded : Rule UriPartRead where
  sources := [⟨"29.500", "5.2.10.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := x.understood = percentDecode x.written ∨ x.understood = percentDecode (String.ofList (x.written.toList.map fun c => if c = '+' then ' ' else c))
  respected := ⟨"a%2Fb+c", "a/b c"⟩
  broken := ⟨"a%2Fb", "a%2Fb"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedUriIsDecoded.watch : Watch receivedUriIsDecoded where read := inActs fun _ a => match a with | .readsUri w u => [⟨w, u⟩] | _ => []

end FiveG.Sbi
