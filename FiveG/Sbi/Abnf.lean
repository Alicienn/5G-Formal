import FiveG.Http

/-! Grammars written as the RFCs write them (RFC 5234), the characters of HTTP and URIs, percent-encoding, and how the value of a header is cut into its parameters. -/
namespace FiveG.Sbi
open FiveG.Http (lower trim)

/-! ## Grammars -/

/-- A grammar in Augmented Backus-Naur Form. `text`: these characters, in any case. `run least most p`: the longest row of characters that satisfy `p`, up to `most` of them if there is a limit, and at least `least`.
`seq`: one after the other, written `a ++ b`. `alt`: one or the other, written `a / b`. `opt`: it may be left out. `star`: any number of times.
From: none, IETF RFC 5234 defines it
Also: ABNF -/
inductive Abnf where
  | text (s : String)
  | run (least : Nat) (most : Option Nat) (p : Char → Bool)
  | seq (a b : Abnf)
  | alt (a b : Abnf)
  | opt (a : Abnf)
  | star (a : Abnf)

instance : Coe String Abnf := ⟨.text⟩
instance : Append Abnf := ⟨.seq⟩
instance : Div Abnf := ⟨.alt⟩

/-- What is left of a text after these characters, read without regard to case. -/
def afterText : List Char → List Char → Option (List Char)
  | [], s => some s
  | c :: w, d :: s => if c.toLower == d.toLower then afterText w s else none
  | _ :: _, [] => none

/-- The number of characters at the start that satisfy `p`, and what follows them. `most` bounds the number. -/
def splitRun (p : Char → Bool) : Option Nat → List Char → (count : Nat) → Nat × List Char
  | some 0, s, n => (n, s)
  | _, [], n => (n, [])
  | m, c :: s, n => if p c then splitRun p (m.map (· - 1)) s (n + 1) else (n, c :: s)

/-- Both lists of ends, each end once: they are ends of the same text, so their length identifies them. -/
def joinEnds (a b : List (List Char)) : List (List Char) := a ++ b.filter fun x => a.all fun y => y.length != x.length

def repeatEnds (f : List Char → List (List Char)) : (fuel : Nat) → List Char → List (List Char)
  | 0, s => [s]
  | n + 1, s => ((f s).filter fun r => r.length < s.length).foldl (fun l r => joinEnds l (repeatEnds f n r)) [s]

/-- All that can be left of a text after something that follows the grammar. -/
def Abnf.rests : Abnf → List Char → List (List Char)
  | .text w, s => (afterText w.toList s).toList
  | .run least most p, s => let (n, r) := splitRun p most s 0; if least ≤ n then [r] else []
  | .seq a b, s => (a.rests s).foldl (fun l r => joinEnds l (b.rests r)) []
  | .alt a b, s => joinEnds (a.rests s) (b.rests s)
  | .opt a, s => joinEnds (a.rests s) [s]
  | .star a, s => repeatEnds a.rests s.length s

/-- The whole text follows the grammar. -/
def Abnf.accepts (g : Abnf) (s : String) : Bool := (g.rests s.toList).any List.isEmpty

/-! ## Characters and rules of RFC 5234, RFC 9110 and RFC 3986 -/

def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isHex (c : Char) : Bool := (hexDigit c).isSome
/-- A character of a `token`: a letter, a digit, or one of these. The delimiters listed in 29.500 5.2.3.1 are not among them. -/
def isTchar (c : Char) : Bool := isLetter c || c.isDigit || "!#$%&'*+-.^_`|~".toList.contains c

/-- So many characters of this sort. -/
def exactly (n : Nat) (p : Char → Bool) : Abnf := .run n (some n) p
/-- At least one character of this sort. -/
def some1 (p : Char → Bool) : Abnf := .run 1 none p
def ows : Abnf := .run 0 none fun c => c == ' ' || c == '\t'
def rws : Abnf := some1 fun c => c == ' ' || c == '\t'
def dquote : Abnf := exactly 1 (· == '\x22')
def quoted (a : Abnf) : Abnf := dquote ++ a ++ dquote
def token : Abnf := some1 isTchar
def digits : Abnf := some1 Char.isDigit
/-- `1#( a )`: one or more, separated by commas. -/
def listOf (a : Abnf) : Abnf := a ++ .star (ows ++ "," ++ ows ++ a)
/-- 0 to 100 without a leading zero: `DIGIT / %x31-39 DIGIT / "100"`. -/
def upTo100 : Abnf := exactly 1 Char.isDigit / (exactly 1 (fun c => c.isDigit && c != '0') ++ exactly 1 Char.isDigit) / "100"

def uuid : Abnf := exactly 8 isHex ++ "-" ++ exactly 4 isHex ++ "-" ++ exactly 4 isHex ++ "-" ++ exactly 4 isHex ++ "-" ++ exactly 12 isHex
/-- A fully qualified domain name: labels of letters, digits and hyphens, separated by dots. -/
def fqdn : Abnf := some1 (fun c => isLetter c || c.isDigit || c == '-') ++ .star ("." ++ some1 fun c => isLetter c || c.isDigit || c == '-')

def dayName : Abnf := "Mon" / "Tue" / "Wed" / "Thu" / "Fri" / "Sat" / "Sun"
def date1 : Abnf := exactly 2 Char.isDigit ++ " " ++ ("Jan" / "Feb" / "Mar" / "Apr" / "May" / "Jun" / "Jul" / "Aug" / "Sep" / "Oct" / "Nov" / "Dec") ++ " " ++ exactly 4 Char.isDigit
def timeOfDay : Abnf := exactly 2 Char.isDigit ++ ":" ++ exactly 2 Char.isDigit ++ ":" ++ exactly 2 Char.isDigit
/-- The date-time that RFC 9110 5.6.7 has senders generate: `Tue, 04 Feb 2020 08:49:37 GMT`. -/
def dateTime : Abnf := dayName ++ ", " ++ date1 ++ " " ++ timeOfDay ++ " GMT"

/-- A character of a path segment, percent signs included. -/
def isPchar (c : Char) : Bool := isLetter c || c.isDigit || "-._~%!$&'()*+,;=:@".toList.contains c
/-- `path-absolute` of RFC 3986 3.3: a slash, then segments of which the first is not empty. -/
def pathAbsolute : Abnf := "/" ++ .opt (some1 isPchar ++ .star ("/" ++ .run 0 none isPchar))
def host : Abnf := some1 (fun c => isLetter c || c.isDigit || "-._~%!$&'()*+,;=".toList.contains c) / ("[" ++ some1 (fun c => isHex c || c == ':' || c == '.') ++ "]")
/-- `URI` of RFC 3986 Appendix A, with a scheme followed by any of the characters of a URI. -/
def uri : Abnf := exactly 1 isLetter ++ .run 0 none (fun c => isLetter c || c.isDigit || c == '+' || c == '-' || c == '.') ++ ":" ++ some1 fun c => isPchar c || "/?#[]".toList.contains c
/-- `sbi-scheme "://" sbi-authority [ prefix ]`: an apiRoot. -/
def apiRoot : Abnf := ("https" / "http") ++ "://" ++ host ++ .opt (":" ++ .run 0 none Char.isDigit) ++ .opt pathAbsolute

/-! ## Percent-encoding -/

/-- The characters of a text percent-decoded, each with whether it was encoded. `none` if a percent sign is not followed by two hexadecimal digits. -/
def decodeMarked : List Char → Option (List (Char × Bool))
  | '%' :: a :: b :: r => match hexDigit a, hexDigit b with
    | some x, some y => (decodeMarked r).map ((Char.ofNat (x * 16 + y), true) :: ·)
    | _, _ => none
  | c :: r => if c == '%' then none else (decodeMarked r).map ((c, false) :: ·)
  | [] => some []

/-- The text percent-decoded as RFC 3986 says: octets above 127 are put together as UTF-8. A text that is not well encoded is left as it is. -/
def percentDecode (s : String) : String := match decodeMarked s.toList with
  | some l => if l.all fun (c, _) => c.toNat < 128 then String.ofList (l.map (·.1)) else String.ofList (utf8 (l.map fun (c, _) => c.toNat.toUInt8) 0 0)
  | none => s

/-! ## Parameters of a header -/

/-- The pieces of a text between the separators that are not between quotes or parentheses. -/
def cutOutside (sep : Char) : List Char → (within : Bool) → (piece : List Char) → List (List Char)
  | [], _, piece => [piece.reverse]
  | c :: r, within, piece =>
    if c == sep && !within then piece.reverse :: cutOutside sep r false []
    else cutOutside sep r (if c == '\x22' then !within else if c == '(' then true else if c == ')' then false else within) (c :: piece)

/-- Without the quotes that surround it. -/
def unquote (cs : List Char) : List Char := match cs with
  | '\x22' :: r => match r.reverse with | '\x22' :: m => m.reverse | _ => cs
  | _ => cs

/-- A parameter of a header: its name in lower case, and its value without spaces around nor quotes. What has neither `=` nor `:` is a name with an empty value.
From: 29.500 5.2.3.1 -/
abbrev Parameter := String × String

def parameterOf (cs : List Char) : Parameter :=
  let name := cs.takeWhile fun c => c != '=' && c != ':'
  (String.ofList (lower (trim name)), String.ofList (unquote (trim (cs.drop (name.length + 1)))))

/-- The elements of a header that is a list, each with its parameters in order. -/
def elementsOf (value : String) : List (List Parameter) :=
  (cutOutside ',' value.toList false []).map fun e => (cutOutside ';' e false []).map parameterOf

/-- The values that these parameters give to this name. -/
def valuesOf (ps : List Parameter) (name : String) : List String := (ps.filter (·.1 == name)).map (·.2)
def has (ps : List Parameter) (name : String) : Bool := ps.any (·.1 == name)

/-- The pieces of a list separated by `&`, as in `DNN: a & b`. -/
def ampersands (value : String) : List String := (cutOutside '&' value.toList false []).map fun p => String.ofList (unquote (trim p))

/-- Two texts are the same without regard to case. -/
def sameText (a b : String) : Bool := lower a.toList == lower b.toList
/-- The text begins with this one, without regard to case. -/
def startsWith (s start : String) : Bool := (afterText start.toList s.toList).isSome
/-- `part` stands somewhere in the text, without regard to case. -/
def mentions (s part : String) : Bool := go s.toList where
  go : List Char → Bool
    | [] => part.isEmpty
    | c :: r => (afterText part.toList (c :: r)).isSome || go r

/-! ## Base64url, for JSON Web Tokens -/

def sextet (c : Char) : Nat :=
  if 'A' ≤ c && c ≤ 'Z' then c.toNat - 65 else if 'a' ≤ c && c ≤ 'z' then c.toNat - 71 else if c.isDigit then c.toNat + 4 else if c == '-' then 62 else 63

/-- The octets written by these characters of the base64url alphabet, without padding. -/
def unbase64 : List Char → List UInt8
  | a :: b :: c :: d :: r => let n := ((sextet a * 64 + sextet b) * 64 + sextet c) * 64 + sextet d; (n / 65536).toUInt8 :: (n / 256).toUInt8 :: n.toUInt8 :: unbase64 r
  | [a, b, c] => let n := (sextet a * 64 + sextet b) * 64 + sextet c; [(n / 1024).toUInt8, (n / 4).toUInt8]
  | [a, b] => [((sextet a * 64 + sextet b) / 16).toUInt8]
  | _ => []

/-- `jwt` of 29.500 5.2.3.2.11: three rows of base64url characters separated by dots. -/
def jwt : Abnf := let row := some1 fun c => isLetter c || c.isDigit || c == '-' || c == '_'; row ++ "." ++ row ++ "." ++ row

example : apiRoot.accepts "https://example.com/a/b/c" = true ∧ apiRoot.accepts "https://example.com:80a" = false ∧ apiRoot.accepts "example.com" = false := by decide +kernel
example : dateTime.accepts "Tue, 04 Feb 2020 08:49:37 GMT" = true ∧ upTo100.accepts "100" = true ∧ upTo100.accepts "101" = false ∧ upTo100.accepts "07" = false := by decide +kernel
example : percentDecode "%7B%22sst%22%3A%201%7D" = "{\"sst\": 1}" ∧ textOf (unbase64 "eyJhIjoxfQ".toList) = "{\"a\":1}" := by decide +kernel
example : elementsOf "bl=nf-set; nfset=a, bl=nf-instance;nr=\"x;y\"" = [[("bl", "nf-set"), ("nfset", "a")], [("bl", "nf-instance"), ("nr", "x;y")]] := by decide +kernel

end FiveG.Sbi
