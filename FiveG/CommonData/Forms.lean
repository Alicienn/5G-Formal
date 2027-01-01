import FiveG.Sbi.Headers

/-! How the common data types of the services of the 5G core are written down (29.571 5): the form of a value, the attributes of a structured type, and the patterns of the strings. The types themselves are in the tables of `SimpleTypes.lean`, `Enumerations.lean`, `GenericTypes.lean`, `NetworkTypes.lean`, and for 29.571 5.5 to 5.12 in `QosTypes.lean`, `TraceTypes.lean`, `ServiceTypes.lean`, `MbsTypes.lean` and `ImsTypes.lean`.

To add types for another specification: write new tables with the same structures, and append them to the lists at the end of `Tables.lean`. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-! ## The vocabulary of the tables -/

/-- What a JSON value has to be.
From: 29.571 5.2.2, 29.571 5.3.2, 29.571 5.4.2 -/
inductive CommonForm where
  /-- Any JSON value, null included. -/
  | anyJson
  | flagValue
  /-- The value true, and no other. -/
  | onlyTrue
  /-- A number, with or without a fraction. -/
  | numeral
  /-- An integer between these bounds, where there are any. -/
  | whole (least most : Option Int)
  /-- A string that passes this test. -/
  | such (test : String → Bool)
  | oneOf (values : List String)
  | onlyNull
  | emptyObject
  /-- An object that another specification defines. -/
  | anyObject
  /-- A value of the common data type with this name. -/
  | ofType (type : String)
  | either (a b : CommonForm)
  /-- An array of at least `least` elements, and at most `most` if it is given. -/
  | listFrom (least : Nat) (most : Option Nat) (item : CommonForm)
  /-- A map with one entry or more: the form of the keys, and the form of the values. -/
  | mapFrom (key item : CommonForm)

/-- An attribute of a structured data type. `says`: what its value gives, in our words; what a sender knows is told under this name. `mandatory`: the presence is M. `optional`: the presence is O.
Each case is a list of circumstances that hold together. `needed`: the cases in which it shall be there; `wanted`: those in which it should; `offered`: those in which it may, and outside which it has no place; `barred`: circumstances, and whether they hold, that shut it out.
From: 29.571 5.2.4, 29.571 5.3.4, 29.571 5.4.4 -/
structure CommonAttribute where
  name : String
  form : CommonForm
  says : String
  mandatory : Bool := false
  optional : Bool := false
  needed : List (List String) := []
  wanted : List (List String) := []
  offered : List (List String) := []
  barred : List (String × Bool) := []

/-- What the attributes of an object ask of each other.
From: 29.571 5.2.4, 29.571 5.3.4, 29.571 5.4.4, 29.571 5.4.5 -/
inductive CommonBond where
  /-- At least one of these is there. -/
  | someOf (names : List String)
  /-- One of these is there, and no other one. -/
  | oneOnly (names : List String)
  /-- Something of the one group is there or something of the other one, and not of both. -/
  | oneGroup (a b : List String)
  /-- They are not both there. -/
  | neverBoth (a b : String)
  /-- Both are there, or neither. -/
  | bothOrNone (a b : String)
  /-- The attribute is there only with one of these at least. -/
  | onlyWith (name : String) (others : List String)
  /-- When the attribute has one of these values, the others are there. An empty text among the values: when the attribute is absent. -/
  | calls (name : String) (values others : List String)
  /-- When it has one of these values, at least one of the others is there. -/
  | callsOne (name : String) (values others : List String)
  /-- When it has this value, another one is there with that value. -/
  | settles (name value other itsValue : String)
  /-- When the attribute has one of these values, the others are not there. -/
  | shuts (name : String) (values others : List String)

/-- A structured data type. `clause`: where 29.571 defines it.
From: 29.571 5.2.4, 29.571 5.3.4, 29.571 5.4.4 -/
structure CommonType where
  name : String
  clause : String
  attributes : List CommonAttribute
  bonds : List CommonBond := []

/-- What a value of an attribute means. `field`: the attribute, empty when it is the value of the type itself. `written`: the value as a text, empty for an absent attribute. `says`: the meaning, in our words.
From: 29.571 5.2.3, 29.571 5.4.3 -/
structure CommonMeaning where
  type : String
  field : String := ""
  written : String
  says : String

/-- A circumstance that settles the value of an attribute. `field`: the attribute, empty when it is the value of the type itself. `values`: as texts.
From: 29.571 5.2.4, 29.571 5.4.3, 29.571 5.4.4 -/
structure CommonCase where
  type : String
  field : String := ""
  occasion : List String
  values : List String

/-! Short ways to write the rows of the tables. -/

/-- Presence M. -/
def need (name : String) (form : CommonForm) (says : String) : CommonAttribute := { name := name, form := form, says := says, mandatory := true }
/-- Presence O, with no condition. -/
def free (name : String) (form : CommonForm) (says : String) : CommonAttribute := { name := name, form := form, says := says, optional := true }
/-- Presence O, and a case in which it may be there. -/
def offer (name : String) (form : CommonForm) (says : String) (cases : List (List String)) : CommonAttribute := { name := name, form := form, says := says, optional := true, offered := cases }
/-- Presence C, where the text gives no condition but those of a note. -/
def loose (name : String) (form : CommonForm) (says : String) : CommonAttribute := { name := name, form := form, says := says }
/-- It shall be there in these cases. -/
def cond (name : String) (form : CommonForm) (says : String) (cases : List (List String)) : CommonAttribute := { name := name, form := form, says := says, needed := cases }
/-- The circumstance that the sender has what the attribute gives. -/
def isAvailable (name : String) : String := name ++ " is available"
/-- It shall be there when the sender has what it gives. -/
def held (name : String) (form : CommonForm) (says : String) : CommonAttribute := cond name form says [[isAvailable name]]

/-- A value of this type. -/
def one (type : String) : CommonForm := .ofType type
/-- An array of one value or more of this type. -/
def many (type : String) : CommonForm := .listFrom 1 none (.ofType type)
def words : CommonForm := .such fun _ => true

/-! ## Tests on strings -/

/-- So many characters at least, and at most, all of this sort. -/
def charsIn (p : Char → Bool) (least most : Nat) (cs : List Char) : Bool := least ≤ cs.length && cs.length ≤ most && cs.all p
def digitsIn (least most : Nat) (s : String) : Bool := charsIn Char.isDigit least most s.toList
def hexIn (least most : Nat) (s : String) : Bool := charsIn isHex least most s.toList
def notEmpty (s : String) : Bool := !s.toList.isEmpty
/-- The text after this beginning, which is compared letter for letter. -/
def after (start s : String) : Option (List Char) := if s.toList.take start.toList.length == start.toList then some (s.toList.drop start.toList.length) else none
def cut (c : Char) (s : String) : List String := Http.pieces c s.toList []
def isAlnum (c : Char) : Bool := isLetter c || c.isDigit
/-- A label: letters, digits and hyphens, with a letter or a digit at both ends. -/
def isLabel (s : String) : Bool := charsIn (fun c => isAlnum c || c == '-') 1 63 s.toList && s.toList.head?.any isAlnum && s.toList.getLast?.any isAlnum
/-- Labels separated by dots. -/
def isDotted (s : String) : Bool := (cut '.' s).all isLabel
/-- A domain name of two labels or more, the last one of letters, with a dot behind it or not, from 4 to 253 characters. -/
def isFullName (s : String) : Bool :=
  let l := cut '.' s; let l := if l.getLast? == some "" then l.dropLast else l
  4 ≤ s.toList.length && s.toList.length ≤ 253 && 2 ≤ l.length && l.all isLabel && l.getLast?.any fun t => charsIn isLetter 2 63 t.toList

/-- A decimal number without useless zero, up to `most`. -/
def decimalTo (most : Nat) (s : String) : Bool := (s.toList.length == 1 || s.toList.head? != some '0') && (decimalNumber s.toList).any (· ≤ most)
/-- Dotted decimal notation. -/
def isIpv4 (s : String) : Bool := let l := cut '.' s; l.length == 4 && l.all (decimalTo 255)
/-- An IPv4 address, a slash and a length of 0 to 32. -/
def isIpv4Masked (s : String) : Bool := match cut '/' s with | [a, n] => isIpv4 a && decimalTo 32 n | _ => false

/-- The text before the first double colon, and the one after it. -/
def atDoubleColon : List Char → (before : List Char) → Option (List Char × List Char)
  | ':' :: ':' :: r, b => some (b.reverse, r)
  | c :: r, b => atDoubleColon r (c :: b)
  | [], _ => none
/-- The groups of 16 bits between single colons. `none` if one is not written with one to four hexadecimal digits; `strict`: lower case, and no useless zero. -/
def groupsIn (strict : Bool) (cs : List Char) : Option (List Nat) :=
  if cs.isEmpty then some [] else (Http.pieces ':' cs []).foldr (fun p l => do
    let g := p.toList
    if charsIn isHex 1 4 g && (!strict || ((g.length == 1 || g.head? != some '0') && g.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))) then return (← hexNumber g) :: (← l) else none) (some [])
/-- The eight groups of an IPv6 address, and where its double colon stands: its first group and how many it replaces. -/
def readIpv6 (strict : Bool) (s : String) : Option (List Nat × Option (Nat × Nat)) := match atDoubleColon s.toList [] with
  | none => match groupsIn strict s.toList with | some l => if l.length == 8 then some (l, none) else none | none => none
  | some (a, b) => match groupsIn strict a, groupsIn strict b with
    | some x, some y => if x.length + y.length < 8 then some (x ++ List.replicate (8 - x.length - y.length) 0 ++ y, some (x.length, 8 - x.length - y.length)) else none
    | _, _ => none
/-- The longest row of zero groups: its first group and its length. The first one counts among equals. -/
def zeroRun : List Nat → (place start length : Nat) → (best : Nat × Nat) → Nat × Nat
  | [], _, _, _, best => best
  | g :: r, i, start, n, best => if g == 0 then
      let start := if n == 0 then i else start; let n := n + 1
      zeroRun r (i + 1) start n (if best.2 < n then (start, n) else best)
    else zeroRun r (i + 1) 0 0 best
/-- An IPv6 address in the only form that RFC 5952 4 leaves: lower case, no useless zero, and a double colon for the longest row of two zero groups or more. The notation with an IPv4 address inside is not one. -/
def isIpv6 (s : String) : Bool := match readIpv6 true s with
  | some (l, colon) => let z := zeroRun l 0 0 0 (0, 0); if 2 ≤ z.2 then colon == some z else colon == none
  | none => false
/-- The length of a prefix: one or two digits, or from 100 to 128. -/
def isPrefixLength (s : String) : Bool := charsIn Char.isDigit 1 3 s.toList && (s.toList.length < 3 || s.toList.head? != some '0') && (decimalNumber s.toList).any (· ≤ 128)
def isIpv6Prefix (s : String) : Bool := match cut '/' s with | [a, n] => isIpv6 a && isPrefixLength n | _ => false
/-- So many pairs of hexadecimal digits, separated by hyphens. -/
def isHexPairs (n : Nat) (l : List String) : Bool := l.length == n && l.all (hexIn 2 2)

/-- Base64: characters of its alphabet in groups of four, the last one filled with `=`. -/
def isBase64 (s : String) : Bool :=
  let cs := s.toList; let fill := (cs.reverse.takeWhile (· == '=')).length
  cs.length % 4 == 0 && fill ≤ 2 && (cs.take (cs.length - fill)).all fun c => isAlnum c || c == '+' || c == '/'
def twoDigits (least most : Nat) (s : String) : Bool := digitsIn 2 2 s && (decimalNumber s.toList).any fun n => least ≤ n && n ≤ most
/-- A full-date of RFC 3339. -/
def isDate (s : String) : Bool := match cut '-' s with | [y, m, d] => digitsIn 4 4 y && twoDigits 1 12 m && twoDigits 1 31 d | _ => false
/-- A numeric offset from UTC: a sign, hours and minutes. -/
def isOffset (cs : List Char) : Bool := match cs with
  | c :: r => (c == '+' || c == '-') && match cut ':' (String.ofList r) with | [h, m] => twoDigits 0 23 h && twoDigits 0 59 m | _ => false
  | [] => false
/-- An offset from UTC, followed by +1 or +2 if daylight saving time is included. -/
def isTimeZone (s : String) : Bool := isOffset (s.toList.take 6) && ["", "+1", "+2"].contains (String.ofList (s.toList.drop 6))
/-- A time of RFC 3339: hours, minutes and seconds, a fraction if there is one, and the zone if it is there. -/
def isTime (s : String) : Bool :=
  let zone := match s.toList.drop 8 with
    | '.' :: r => if (r.takeWhile Char.isDigit).isEmpty then ['?'] else r.dropWhile Char.isDigit
    | r => r
  (match cut ':' (String.ofList (s.toList.take 8)) with | [h, m, t] => twoDigits 0 23 h && twoDigits 0 59 m && twoDigits 0 60 t | _ => false) && (zone == [] || zone == ['Z'] || isOffset zone)
/-- Characters of a URI, percent signs followed by two hexadecimal digits: an absolute URI, or a reference relative to one. -/
def isUriReference (s : String) : Bool := s.toList.all (fun c => isPchar c || "/?#[]".toList.contains c) && (decodeMarked s.toList).isSome
def isUri (s : String) : Bool := uri.accepts s && isUriReference s

/-- A UUID. -/
def isUuid (s : String) : Bool := uuid.accepts s
/-- A UUID of version 4: the digit of the version is 4, and the one of the variant is 8, 9, a or b. -/
def isUuid4 (s : String) : Bool := isUuid s && s.toList[14]? == some '4' && (s.toList[19]?).any fun c => "89abAB".toList.contains c

/-! ## Identities with a prefix -/

/-- What follows the identity of the home network in a SUCI: routing indicator, protection scheme, key and output. With the null scheme, 0, the key is 0. -/
def isSuciEnd : List String → Bool
  | routing :: "0" :: "0" :: _ :: _ => digitsIn 1 4 routing
  | [routing, scheme, key, out] => digitsIn 1 4 routing && hexIn 1 1 scheme && scheme != "0" && decimalTo 255 key && key != "0" && hexIn 1 1000000 out
  | _ => false
def isSuci (s : String) : Bool := match cut '-' s with
  | "suci" :: "0" :: mcc :: mnc :: r => digitsIn 3 3 mcc && digitsIn 2 3 mnc && isSuciEnd r
  | "suci" :: t :: first :: r => ["1", "2", "3", "4", "5", "6", "7"].contains t && (first != "" || !r.isEmpty) && (List.range (r.length + 1)).any fun i => isSuciEnd (r.drop i)
  | _ => false

/-- The identities that the strings of the common types carry, each with the form of the string: the prefix of the identity, then its digits or its name.
From: 29.571 5.3.2, 29.571 5.4.2 -/
structure CommonIdentity where
  kind : String
  form : String → Bool
def identities : List CommonIdentity := [
  ⟨"IMSI", fun s => (after "imsi-" s).any (charsIn Char.isDigit 5 15)⟩, ⟨"network specific identifier", fun s => (after "nai-" s).any (!·.isEmpty)⟩,
  ⟨"GCI", fun s => (after "gci-" s).any (!·.isEmpty)⟩, ⟨"GLI", fun s => (after "gli-" s).any (!·.isEmpty)⟩,
  ⟨"MSISDN", fun s => (after "msisdn-" s).any (charsIn Char.isDigit 5 15)⟩,
  ⟨"External Identifier", fun s => (after "extid-" s).any fun r => match cut '@' (String.ofList r) with | [a, b] => a != "" && b != "" | _ => false⟩,
  ⟨"External Group Identifier", fun s => (after "extgroupid-" s).any fun r => match cut '@' (String.ofList r) with | [a, b] => a != "" && b != "" | _ => false⟩,
  ⟨"SUCI", isSuci⟩, ⟨"IMEI", fun s => (after "imei-" s).any (charsIn Char.isDigit 15 15)⟩, ⟨"IMEISV", fun s => (after "imeisv-" s).any (charsIn Char.isDigit 16 16)⟩,
  ⟨"MAC address", fun s => match cut '-' s with | "mac" :: r => isHexPairs 6 r | _ => false⟩,
  ⟨"MAC address not trusted as an equipment identity", fun s => match cut '-' s with | "mac" :: r => isHexPairs 6 r.dropLast && r.getLast? == some "untrusted" | _ => false⟩,
  ⟨"EUI-64", fun s => match cut '-' s with | "eui" :: r => isHexPairs 8 r | _ => false⟩,
  ⟨"Macro NG-eNB ID", fun s => (after "MacroNGeNB-" s).any (charsIn isHex 5 5)⟩, ⟨"Long Macro NG-eNB ID", fun s => (after "LMacroNGeNB-" s).any (charsIn isHex 6 6)⟩,
  ⟨"Short Macro NG-eNB ID", fun s => (after "SMacroNGeNB-" s).any (charsIn isHex 5 5)⟩,
  ⟨"Macro eNB ID", fun s => (after "MacroeNB-" s).any (charsIn isHex 5 5)⟩, ⟨"Long Macro eNB ID", fun s => (after "LMacroeNB-" s).any (charsIn isHex 6 6)⟩,
  ⟨"Short Macro eNB ID", fun s => (after "SMacroeNB-" s).any (charsIn isHex 5 5)⟩, ⟨"Home eNB ID", fun s => (after "HomeeNB-" s).any (charsIn isHex 7 7)⟩]
/-- The text is an identity of one of these kinds. -/
def isIdentity (kinds : List String) (s : String) : Bool := identities.any fun i => kinds.contains i.kind && i.form s

/-! ## Names built from parts -/

/-- The identity of a set inside its operator: letters, digits and hyphens, a letter or a digit at the end. -/
def isSetPart (s : String) : Bool := (after "set" s).any fun r => r.all (fun c => isAlnum c || c == '-') && r.getLast?.any isAlnum
/-- The network at the end of the name of a set: the network identifier of an SNPN if there is one, three digits of MNC and three of MCC. -/
def isSetNetwork : List String → Bool
  | [nid, mnc, mcc] => (after "nid" nid).any (charsIn isHex 11 11) && isSetNetwork [mnc, mcc]
  | [mnc, mcc] => (after "mnc" mnc).any (charsIn Char.isDigit 3 3) && (after "mcc" mcc).any (charsIn Char.isDigit 3 3)
  | _ => false
/-- The name of an NF set: set, NF type in lower case with "set" behind it, "5gc", network. -/
def isNfSet (s : String) : Bool := match cut '.' s with
  | set :: type :: "5gc" :: r => isSetPart set && type.endsWith "set" && 3 < type.toList.length && type.toList.all (fun c => !c.isUpper && (isAlnum c || c == '_' || c == '-')) && isSetNetwork r
  | _ => false
/-- The name of an NF service set: set, service, NF instance, "5gc", network. -/
def isNfServiceSet (s : String) : Bool := match cut '.' s with
  | set :: service :: instance_ :: "5gc" :: r => isSetPart set && (after "sn" service).any (charsIn (fun c => isAlnum c || c == '-') 1 1000) && (after "nfi" instance_).any (fun u => isUuid (String.ofList u)) && isSetNetwork r
  | _ => false
/-- MCC, MNC, eight hexadecimal digits, and "v" with one or two digits if a version is given, separated by hyphens. -/
def isOffloadIdentifier (s : String) : Bool := match cut '-' s with
  | mcc :: mnc :: id :: r => digitsIn 3 3 mcc && digitsIn 2 3 mnc && hexIn 8 8 id && match r with | [] => true | [v] => (after "v" v).any (charsIn Char.isDigit 1 2) | _ => false
  | _ => false
/-- The CP-PRUK ID as a network access identifier: routing indicator and key identity before the at sign, and the realm of the home network for ProSe behind it. -/
def isPrukId (s : String) : Bool := match cut '@' s with
  | [user, realm] => (match cut '.' user with | [r, p] => (after "rid" r).any (charsIn Char.isDigit 1 4) && (after "pid" p).any (charsIn isHex 1 1000) | _ => false) && match cut '.' realm with
    | ["prose-cp", "5gc", mnc, mcc, "3gppnetwork", "org"] => (after "mnc" mnc).any (charsIn Char.isDigit 2 3) && (after "mcc" mcc).any (charsIn Char.isDigit 3 3)
    | _ => false
  | _ => false
/-- The identity of a group: eight hexadecimal digits for the service, MCC, MNC, and one to ten pairs of hexadecimal digits, separated by hyphens. -/
def isGroupId (s : String) : Bool := match cut '-' s with
  | [service, mcc, mnc, group] => hexIn 8 8 service && digitsIn 3 3 mcc && digitsIn 2 3 mnc && hexIn 2 20 group && group.toList.length % 2 == 0
  | _ => false
/-- S-NSSAI as a text: the SST in decimal digits without useless zero, and a hyphen and the SD if there is one. -/
def isSnssaiText (s : String) : Bool := match cut '-' s with | [sst] => decimalTo 255 sst | [sst, sd] => decimalTo 255 sst && hexIn 6 6 sd | _ => false
def isPlmnText (s : String) : Bool := match cut '-' s with | [mcc, mnc] => digitsIn 3 3 mcc && digitsIn 2 3 mnc | _ => false
def isPlmnNidText (s : String) : Bool := match cut '-' s with | [mcc, mnc, nid] => digitsIn 3 3 mcc && digitsIn 2 3 mnc && hexIn 11 11 nid | _ => false
/-- A pointer of RFC 6901: nothing, or parts that each begin with a slash; a tilde stands only before 0 or 1. -/
def isPointer (s : String) : Bool := (s == "" || s.toList.head? == some '/') && tildes s.toList where
  tildes : List Char → Bool
    | '~' :: c :: r => (c == '0' || c == '1') && tildes r
    | ['~'] => false
    | _ :: r => tildes r
    | [] => true
/-- The value of a header of 29.500, without its name. -/
def isHeaderValue (header s : String) : Bool := (grammarOf header).any (·.accepts s)

example : (["2001:db8::1", "::", "::1", "1:0:0:2::", "fe80:0:0:1::1", "1:2:3:4:5:6:7:8", "1::3:4:5:6:7:8", "2001:DB8::1", "2001:0db8::1", "2001:db8:0:0:0:0:0:1", "::ffff:1.2.3.4", "1:0:3:4:5:6:7:8"].map isIpv6)
  = [true, true, true, true, true, true, false, false, false, false, false, true] := by decide +kernel
example : isSuci "suci-0-123-45-012-0-0-0999999999" = true ∧ isSuci "suci-1-my-realm.org-17-1-27-abcd" = true ∧ isSuci "suci-0-123-45-012-1-0-ab" = false ∧ isTimeZone "-08:00+1" = true ∧ isTimeZone "-08:00+3" = false := by decide +kernel
example : isNfSet "setxyz.smfset.5gc.mnc012.mcc345" = true ∧ isNfSet "setxyz.SMFset.5gc.mnc012.mcc345" = false ∧ isFullName "a.b.org." = true ∧ isFullName "org" = false ∧ isTime "20:15:00-08:00" = true ∧ isTime "20:15" = false := by decide +kernel

end FiveG.CommonData
