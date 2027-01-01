import FiveG.Nas.CommonReading
import FiveG.Ausf.Node

/-! What can happen to the nodes of the 5G system as far as security goes, how it is written down, and how it is read (33.501).
Most of what 33.501 asks happens inside a node: a key derived, stored, deleted or handed over, a check made, a message discarded. So each node says what it meets and what it does.

## Writing a course of events

An event is an act of one node, `say number time node act`, or several in a row, `story first node acts`. `about` says which UE, key, message or connection is concerned, in any words; `""` is the node itself. A node can have several things under way, one for each `about`.

    story 1 "AUSF1" [takesRoles ["AUSF"],
      meets "UE7" "receives the RES* of the UE" [("the RES* equals the stored XRES*", true), ("the 5G AV has expired", false)],
      does "UE7" "considers the authentication successful",
      omits "UE7" "gives the SUPI to the serving network",
      settles "UE7"]

What each act changes in what is already there:
* `takesRoles`: the node has these roles from now on, **in place of** those that it had. A node without role is never judged. What it had met before keeps the roles of that moment.
* `learns`: each circumstance told replaces what was known of the same one for this `about`; the others stay. What is under way keeps the circumstances that it started with.
* `meets`: an occasion comes. It ends what was under way for the same `about`, as unfinished: nothing is concluded from what was not said there. The circumstances told here hold for this occasion only, and come before those learnt for this `about`, which come before those learnt for the node (`""`).
* `does`, `omits`: the node does this because of the occasion under way for this `about`, or somebody checked that it does not. It changes no role and no circumstance. Without an occasion under way it says nothing.
* `settles`: the node has done all that it will do for this occasion, and all of it is written: **what was not said was not done**. The occasion is over. This is how a rule sees a node that stays silent.

A circumstance that nobody told is unknown, and a rule that needs it stays silent. So a node that uses one of two authentication methods says of each whether it is used: `("5G AKA is used", true), ("EAP-AKA' is used", false)`. Occasions, circumstances and deeds are the words in the tables of the rules, to the letter.

## Roles

The names of the text: "UE", "ME", "USIM", "gNB", "ng-eNB", "AMF", "SEAF", "AUSF", "UDM", "ARPF", "SIDF", "UDR", "NRF", "NEF", "SCP", "SEPP", "NSSAAF", "IPUPS", "N3IWF", "NF", "O&M system", "Roaming Hub", "MME", "STM Data Producer"... Some roles hold others (`heldRoles`): a UE acts as its ME, a 5G-RG as a UE, an AMF as the SEAF that stands with it, a UDM as its ARPF and its SIDF, and each function of the core as an NF. The USIM is a node of its own.

## Messages

A plain NAS message in a packet of protocol `nas-5gs` or `nas-5gs-n3gpp` tells by itself an occasion of its sender, with the circumstances and the deeds that can be read in it (`toldByNas`); nobody has to write them again. It touches nothing that is under way. The messages of the AUSF and of the UDM are read by `FiveG/Security/Messages.lean`, as `FiveG/Ausf/Node.lean` reads them. -/
namespace FiveG.Security
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs pack unpack join partsOf part Said say story)
open FiveG.Nas (octetAt bitOf)

/-- What a node says of itself, of an occasion and of what it does then. The header of this file says what each act changes.
From: none, it is how the rules on 33.501 are told what happens inside a node
Differs: FiveG.Ausf.AusfAct, decisions of a closed list around one service -/
inductive SecurityAct where
  | takesRoles (roles : List String)
  | learns (about : String) (circumstances : List (String × Bool))
  | meets (about occasion : String) (circumstances : List (String × Bool))
  | does (about deed : String)
  | omits (about deed : String)
  | settles (about : String)
deriving DecidableEq

/-! ## As lines of a capture -/

def SecurityAct.words : SecurityAct → String
  | .takesRoles .. => "security: takes roles"
  | .learns .. => "security: learns"
  | .meets .. => "security: meets"
  | .does .. => "security: does"
  | .omits .. => "security: omits"
  | .settles .. => "security: settles"
def SecurityAct.data : SecurityAct → Octets
  | .takesRoles l => pack l
  | .learns a l => join [pack a, pack l]
  | .meets a o l => join [pack a, pack o, pack l]
  | .does a d => join [pack a, pack d]
  | .omits a d => join [pack a, pack d]
  | .settles a => pack a
def SecurityAct.ofWords (words : String) (o : Octets) : Option SecurityAct :=
  let l := partsOf o
  match words with
  | "security: takes roles" => some (.takesRoles (unpack o))
  | "security: learns" => some (.learns (part l 0) (part l 1))
  | "security: meets" => some (.meets (part l 0) (part l 1) (part l 2))
  | "security: does" => some (.does (part l 0) (part l 1))
  | "security: omits" => some (.omits (part l 0) (part l 1))
  | "security: settles" => some (.settles (unpack o))
  | _ => none
instance : Said SecurityAct := ⟨SecurityAct.words, SecurityAct.data, SecurityAct.ofWords⟩

/-! What is said is read back as it was said. -/
example : ∀ a ∈ ([.takesRoles ["AMF", "NF"], .learns "" [("a", true), ("b", false)], .meets "UE7" "c" [("KNASint", true)], .does "UE7" "d*", .omits "" "e", .settles "UE7"] : List SecurityAct), SecurityAct.ofWords a.words a.data = some a := by decide +kernel

/-! ## Situations -/

/-- The functions of the core: each of them is an NF. -/
def coreFunctions : List String := ["AMF", "SMF", "AUSF", "UDM", "UDR", "NRF", "NEF", "NSSAAF", "AAnF"]
/-- The roles that a node has with this one: the UE acts as its ME, a 5G-RG as a UE, the AMF as the SEAF, the UDM as the ARPF and the SIDF, the gNB and the ng-eNB as NG-RAN, and each function of the core as an NF. -/
def heldRoles (role : String) : List String :=
  role :: (if role == "UE" then ["ME"] else if role == "5G-RG" then ["UE", "ME"] else if role == "AMF" then ["SEAF"] else if role == "UDM" then ["ARPF", "SIDF"] else if role == "gNB" || role == "ng-eNB" then ["NG-RAN"] else []) ++ if coreFunctions.contains role then ["NF"] else []

/-- On this occasion, one thing that a node does, or does not (`done`). `roles`: those of the node. `facts`: the circumstances known, each with whether it holds; what is not there is not known, and the first entry about a circumstance counts.
From: none, it is the common form of "if this happens, the node shall do that"
Differs: FiveG.Nas.Step, the same for a cause written as an act of NAS, with the access and the reason of a de-registration -/
structure SecurityStep (occasion : String) where
  roles : List String
  facts : List (String × Bool) := []
  deed : String
  done : Bool
deriving DecidableEq

/-- One case of a rule that states several: who is concerned, the circumstances that hold, those that are known not to hold, and the deeds that the case is about.
From: none, it is how a rule over a list of cases is written -/
structure SecurityCase where
  who : List String
  so : List String := []
  no : List String := []
  deeds : List String
deriving DecidableEq

abbrev SecurityStep.is {o : String} (x : SecurityStep o) (f : String) : Prop := x.facts.lookup f = some true
abbrev SecurityStep.isNot {o : String} (x : SecurityStep o) (f : String) : Prop := x.facts.lookup f = some false
/-- The node has this role, or one that holds it. -/
abbrev SecurityStep.hasRole {o : String} (x : SecurityStep o) (role : String) : Prop := role ∈ x.roles.flatMap heldRoles
/-- The situation is one of these cases, and the deed is one of its deeds. -/
abbrev SecurityStep.inCase {o : String} (x : SecurityStep o) (cases : List SecurityCase) : Prop :=
  ∃ r ∈ cases, x.deed ∈ r.deeds ∧ (∃ w ∈ r.who, x.hasRole w) ∧ (∀ f ∈ r.so, x.is f) ∧ ∀ f ∈ r.no, x.isNot f

/-! ## From a course of events to situations -/

/-- An occasion of a node, with what it did then. `deeds`: each with the number of its event. `settled`: what was not said was not done.
From: none, it says how a course of events is cut into pieces -/
structure Occurrence where
  number : Nat
  roles : List String
  occasion : String
  facts : List (String × Bool) := []
  deeds : List (Nat × String × Bool) := []
  settled : Bool := false

/-- What is remembered of the nodes: the roles of each, the circumstances learnt and the occasion under way for each node and `about`; and the occasions that are over, the last one first.
From: none, it is the memory of the reader of a course of events -/
structure SecurityMemory where
  roles : Std.TreeMap String (List String) := ∅
  learnt : Std.TreeMap String (List (String × Bool)) := ∅
  now : Std.TreeMap String Occurrence := ∅
  over : List Occurrence := []

/-- A node and what it is about, as one key. -/
def placeOf (node about : String) : String := node ++ "\n" ++ about

def SecurityMemory.add (m : SecurityMemory) (k : String) (d : Nat × String × Bool) : SecurityMemory := match m.now.get? k with
  | some p => { m with now := m.now.insert k { p with deeds := d :: p.deeds } }
  | none => m
def SecurityMemory.hear (m : SecurityMemory) (number : Nat) (node : String) : SecurityAct → SecurityMemory
  | .takesRoles l => { m with roles := m.roles.insert node l }
  | .learns a l => let k := placeOf node a; { m with learnt := m.learnt.insert k (l ++ (m.learnt.getD k []).filter fun (f, _) => !l.any (·.1 == f)) }
  | .meets a o l =>
    let k := placeOf node a; let known := l ++ m.learnt.getD k [] ++ if a == "" then [] else m.learnt.getD (placeOf node "") []
    { m with over := (m.now.get? k).toList ++ m.over, now := m.now.insert k { number := number, roles := m.roles.getD node [], occasion := o, facts := known } }
  | .does a d => m.add (placeOf node a) (number, d, true)
  | .omits a d => m.add (placeOf node a) (number, d, false)
  | .settles a => let k := placeOf node a; match m.now.get? k with
    | some p => { m with over := { p with settled := true } :: m.over, now := m.now.erase k }
    | none => m

/-! ### What a NAS message tells -/

/-- The algorithms that the first two octets of a UE security capability IE tell, one bit for each (24.501 9.11.3.54), as deeds. -/
def capabilityDeeds (o : Octets) : List (String × Bool) :=
  [("NEA0", 0, 8), ("128-NEA1", 0, 7), ("128-NEA2", 0, 6), ("128-NEA3", 0, 5), ("NIA0", 1, 8), ("128-NIA1", 1, 7), ("128-NIA2", 1, 6), ("128-NIA3", 1, 5)].map fun (a, i, b) => ("implements " ++ a, bitOf (o.drop i) b)

/-- What the sender of this plain NAS message meets and does, as far as the message shows it.
* REGISTRATION REQUEST: the identity of the UE (type 1 SUCI, type 2 5G-GUTI; the fact says whether it is an emergency registration), and the algorithms of its security capability.
* AUTHENTICATION REQUEST, AUTHENTICATION RESULT, and SECURITY MODE COMMAND with an EAP-Success: the ngKSI, the ABBA parameter, RAND and AUTN.
* AUTHENTICATION RESPONSE: RES*. AUTHENTICATION FAILURE with cause 20 or 21: the cause, and AUTS. -/
def toldByNas (number : Nat) (m : Nas.Message) : List Occurrence :=
  let piece (role occasion : String) (facts deeds : List (String × Bool)) : Occurrence := { number := number, roles := [role], occasion := occasion, facts := facts, deeds := deeds.map fun (d, b) => (number, d, b) }
  let ies := m.commonIes; let has (i : Nat) : Bool := ies.any (·.1 == i); let eap := m.eap
  let success := eap.any (octetAt · 0 == 3); let whole : Nas.Message := m.entire
  match m.type with
  | some 0x41 => piece "UE" "registers" [("the registration is for emergency services", octetAt m 3 % 8 == 4)] [("identifies itself with its SUCI or its 5G-GUTI", [1, 2].contains (octetAt whole.identity 0 % 8))] ::
      match whole.ie 0x2e with | some o => [piece "UE" "tells its algorithms" [] (capabilityDeeds o)] | none => []
  | some 0x56 => [piece "AMF" "asks the UE to authenticate" [("5G AKA is used", eap.isNone), ("an EAP method is used", eap.isSome)]
      [("gives the ngKSI", octetAt m 3 % 8 != 7), ("gives the ABBA parameter", octetAt m 4 != 0), ("sets the ABBA parameter to 0x0000", (m.drop 4).take 3 == [2, 0, 0]), ("gives RAND and AUTN", has 0x21 && has 0x20)]]
  | some 0x5a => if success then [piece "AMF" "sends an EAP-Success to the UE" [] [("gives the ngKSI", octetAt m 3 % 8 != 7), ("gives the ABBA parameter", has 0x38), ("sets the ABBA parameter to 0x0000", ies.lookup 0x38 == some [0, 0])]] else []
  | some 0x5d => if success then [piece "AMF" "sends an EAP-Success to the UE" [] [("gives the ngKSI", octetAt m 4 % 8 != 7), ("gives the ABBA parameter", has 0x38), ("sets the ABBA parameter to 0x0000", ies.lookup 0x38 == some [0, 0])]] else []
  | some 0x57 => if eap.isSome then [] else [piece "UE" "answers a challenge that its USIM accepted" [("5G AKA is used", true)] [("returns RES* to the SEAF in an Authentication Response", has 0x2d)]]
  | some 0x59 => let c := octetAt m 3; if c != 20 && c != 21 then [] else
      [piece "UE" "has a challenge that its USIM refused" [("5G AKA is used", true), ("it is a synchronisation failure", c == 21)] [("sends an Authentication Failure with the cause", true), ("gives AUTS in the Authentication Failure", has 0x30)]]
  | _ => []

/-- All the occasions of a course of events. -/
def occurrences (es : List Event) : List Occurrence :=
  let m := es.foldl (fun (m : SecurityMemory) e => match e with
    | .inside n _ node words o => match SecurityAct.ofWords words o with | some a => m.hear n node a | none => m
    | .packet p => if p.proto == "nas-5gs" || p.proto == "nas-5gs-n3gpp" then { m with over := toldByNas p.number (p.plain.getD p.data) ++ m.over } else m) {}
  (m.now.toList.map (·.2) ++ m.over).reverse

/-- The situations of this occasion, one for each of these deeds that the node is known to do or not. -/
def onOccasion (occasion : String) (cases : List SecurityCase) (es : List Event) : List (Nat × SecurityStep occasion) :=
  let deeds := (cases.flatMap (·.deeds)).eraseDups
  (occurrences es).flatMap fun p => if p.occasion != occasion then [] else
    (p.deeds.filterMap fun (n, d, b) => if deeds.contains d then some (n, { roles := p.roles, facts := p.facts, deed := d, done := b }) else none) ++
    if p.settled then (deeds.filter fun d => !p.deeds.any (·.2.1 == d)).map fun d => (p.number, { roles := p.roles, facts := p.facts, deed := d, done := false }) else []

/-! ## Situations as courses of events -/

/-- The course in which a node, the `i`th, is in this situation. -/
def securityCourse {o : String} (i : Nat) (x : SecurityStep o) : List Event :=
  story (10 * i) ("Node " ++ toString i) [SecurityAct.takesRoles x.roles, .meets "" o x.facts, if x.done then .does "" x.deed else .omits "" x.deed]

/-! A node that stays silent is seen once it settles, and not before; a new occasion for the same thing leaves the first one open; each UE has its own. The occasions come in the order in which they end. -/
def silentCourse : List Event := story 1 "AMF1" [SecurityAct.takesRoles ["AMF"], .learns "" [("f", true)], .meets "UE1" "o" [("g", true)], .meets "UE2" "o" [("f", false)], .does "UE1" "d", .settles "UE2", .meets "UE1" "o" [], .settles "UE1", .meets "UE1" "o" []]
example : onOccasion "o" [⟨["AMF"], [], [], ["d"]⟩] silentCourse =
  [(4, ⟨["AMF"], [("f", false), ("f", true)], "d", false⟩), (5, ⟨["AMF"], [("g", true), ("f", true)], "d", true⟩), (7, ⟨["AMF"], [("f", true)], "d", false⟩)] := by decide +kernel

end FiveG.Security
