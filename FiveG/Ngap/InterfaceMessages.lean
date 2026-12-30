import FiveG.Ngap.InterfaceActions
import FiveG.Ngap.Mobility

/-! The NG-C interface (38.413 8.7, 8.8, 8.15 and 8.16): what the two nodes know of each other after a procedure, in which order procedures come, what an answer has to say, the TNL associations, overload, and what an AMF passes on. The number of the events stands for the interface: see the vocabulary. -/
namespace FiveG.Ngap

/-! ## Configuration data and UE contexts -/

/-- What a node holds of the application level configuration data of the other one, under one name, after a procedure, named by the message that ends it. `before`: what it had; `received`: what the procedure gave it. `leftOut`: the text lets the node do without this IE: it is ignored, supported or not, or only a name to be read by humans.
From: 38.413 8.7.1.1, 38.413 8.7.2.2, 38.413 8.7.3.2, 38.413 8.7.4.1, 38.413 8.7.9.1 -/
structure ConfigurationData where
  procedure : String
  ie : String
  before : Option Ie
  received : Option Ie
  leftOut : Bool
  after_ : Option Ie
deriving DecidableEq

def updated : List (String × String) := [(ranUpdate, "RAN CONFIGURATION UPDATE ACKNOWLEDGE"), (amfUpdate, "AMF CONFIGURATION UPDATE ACKNOWLEDGE")]

/-- An NG Setup erases what the two nodes had of each other and replaces it by what each received. An NG Removal that succeeds erases it. After a configuration update, what the message did not include is as before; an NG Reset changes nothing. -/
abbrev configurationAfterProcedure : Rule ConfigurationData where
  sources := [⟨"38.413", "8.7.1.1"⟩, ⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.7.3.2"⟩, ⟨"38.413", "8.7.4.1"⟩, ⟨"38.413", "8.7.9.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.procedure ∈ [ngSetUp, "NG REMOVAL RESPONSE", resetAcknowledge] ∨ (x.procedure ∈ updated.map (·.2) ∧ x.received = none)
  demands x := if x.procedure = ngSetUp then x.after_ = x.received ∨ (x.leftOut = true ∧ x.after_ = none) else if x.procedure = "NG REMOVAL RESPONSE" then x.after_ = none else x.after_ = x.before
  respected := ⟨ngSetUp, "PLMN Support List", some (list "PLMN Support List" []), some (list "PLMN Support List" [[num "PLMN Identity" 1]]), false, some (list "PLMN Support List" [[num "PLMN Identity" 1]])⟩
  broken := ⟨"AMF CONFIGURATION UPDATE ACKNOWLEDGE", "PLMN Support List", some (list "PLMN Support List" []), none, false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The IEs that are application level configuration data. -/
def configurationIes : List String := ["RAN Node Name", "Extended RAN Node Name", "Global RAN Node ID", "Supported TA List", "Default Paging DRX", "NB-IoT Default Paging DRX", "Additional ULI", "A-IoT Support",
  "AMF Name", "Extended AMF Name", "Served GUAMI List", "Relative AMF Capacity", "PLMN Support List", "IAB Supported", "Mobile IAB Supported", "AIOTF Name", "AIOTF Identifier"]
/-- The messages by which this node receives configuration data. -/
def configures : List String := [setupNg, ngSetUp, ranUpdate, amfUpdate]
def configurationAfterProcedure.watch : Watch configurationAfterProcedure where
  read := observe fun m => match m.telling "holds", m.was.lastOf [ngSetUp, "NG REMOVAL RESPONSE", resetAcknowledge, "RAN CONFIGURATION UPDATE ACKNOWLEDGE", "AMF CONFIGURATION UPDATE ACKNOWLEDGE"] with
    | some (n, a), some s => match a.ies.head?, a.session with
      | some i, none =>
        let u := m.was; let to (x : String) := (u.sent x).filter (·.target == n)
        let request := if s.message.name == ngSetUp then (if s.target == n then some s else to setupNg) else (updated.find? (·.2 == s.message.name)).bind fun (q, _) => to q
        if !configurationIes.contains i.name || (updated.any (·.2 == s.message.name)) && request.isNone || configures.any (s.number < u.sentAt ·) then [] else
        let received := request.bind fun q => get q.message.ies i.name
        let start := (request.getD s).number
        let heard := (each configures to).filterMap fun q => if q.number < start then (get q.message.ies i.name).map fun j => (q.number, some j) else none
        let told := (u.told.filter fun (_, b) => b.what == "holds" && b.ies.head?.any (·.name == i.name)).map fun (k, b) => (k, if b.yes then b.ies.head? else none)
        let last := (heard ++ told).foldl (fun b x => match b with | some y => if y.1 < x.1 then some x else b | none => some x) none
        let aiot := [s.source, s.target].any (fun x => (m.node x).kind == "AIOTF") || (u.sent setupNg).any fun q => wordIn q.message.ies "A-IoT Support" == some "A-IoT only"
        let extended := i.name == "AMF Name" && request.any fun q => has q.message.ies "Extended AMF Name"
        match last, received with
          | none, none => if s.message.name == ngSetUp then [⟨s.message.name, i.name, none, none, false, if a.yes then some i else none⟩] else []
          | b, r => [⟨s.message.name, i.name, b.bind (·.2), r, aiot || extended || ["RAN Node Name", "Extended RAN Node Name", "Extended AMF Name"].contains i.name || (supportable.any (·.2.contains i.name) && !m.supports n i.name), if a.yes then some i else none⟩]
      | _, _ => []
    | _, _ => []

def forgetsContexts : String := "re-initialises the NGAP UE-related contexts and erases the related signalling connections"
def contextCases : List ActionCase := ngSetUp :: updated.map (·.2) |>.map (⟨·, [], forgetsContexts, [.given (.lacks ["UE Retention Information"])], []⟩)

/-- If the two nodes do not agree on retaining the UE contexts, which the UE Retention Information IE of the NG SETUP RESPONSE says, an NG Setup re-initialises the UE contexts in both and erases the signalling connections, as an NG Reset would; if they agree, it does not. An update of the configuration of either node never does. -/
abbrev contextsFollowRetention : Rule Doing where
  sources := [⟨"38.413", "8.7.1.1"⟩, ⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.2.1"⟩, ⟨"38.413", "8.7.3.1"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.action = forgetsContexts ∧ ∃ c ∈ contextCases, c.message = x.message
  demands x := x.done = decide (x.message = ngSetUp ∧ Occasion.given (.lacks ["UE Retention Information"]) ∈ x.holds)
  respected := ⟨ngSetUp, [], none, [.given (.lacks ["UE Retention Information"])], forgetsContexts, true⟩
  broken := ⟨"RAN CONFIGURATION UPDATE ACKNOWLEDGE", [], none, [.given (.lacks ["UE Retention Information"])], forgetsContexts, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextsFollowRetention.watch : Watch contextsFollowRetention where read := doingsOf contextCases

/-- An NG SETUP RESPONSE. `proposed`: the request has the UE Retention Information IE set to "ues-retained"; `accepted`: the response has it.
From: 38.413 8.7.1.2 -/
structure Retention where
  proposed : Bool
  accepted : Bool
deriving DecidableEq

/-- The UE Retention Information IE in the NG SETUP RESPONSE accepts a proposal of the request: without it there is none to accept. -/
abbrev acceptsOnlyWhatIsProposed : Rule Retention where
  sources := [⟨"38.413", "8.7.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.proposed = false
  demands x := x.accepted = false
  respected := ⟨false, false⟩
  broken := ⟨false, true⟩
  respected_ok := by decide
  broken_ok := by decide
def retentions (m : Moment) : List Retention :=
  let asks (s : SentMessage) := wordIn s.message.ies "UE Retention Information" == some "ues-retained"
  match m.sending ngSetUp, m.was.sent setupNg with | some r, some q => if (m.node r.source).kind == "AMF" then [⟨asks q, asks r⟩] else [] | _, _ => []
def acceptsOnlyWhatIsProposed.watch : Watch acceptsOnlyWhatIsProposed where read := observe retentions

/-- The AMF may accept the proposal to retain the UE contexts and the signalling connections. -/
abbrev mayRetainContexts : Rule Retention where
  sources := [⟨"38.413", "8.7.1.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.proposed = true
  demands x := x.accepted = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide
  broken_ok := by decide
def mayRetainContexts.watch : Watch mayRetainContexts where read := observe retentions

/-! ## The order of the procedures -/

/-- The first message on the interface after the first TNL association has become operational.
From: 38.413 8.7.1.1 -/
structure FirstMessage where
  message : String
deriving DecidableEq

/-- NG Setup is the first NGAP procedure once the TNL association is operational. -/
abbrev ngSetupComesFirst : Rule FirstMessage where
  sources := [⟨"38.413", "8.7.1.1"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies _ := True
  demands x := x.message = setupNg
  respected := ⟨setupNg⟩
  broken := ⟨ranUpdate⟩
  respected_ok := by decide
  broken_ok := by decide
def ngSetupComesFirst.watch : Watch ngSetupComesFirst where
  read := observe fun m => match m.anySending, m.was.act "is so" none none "the first TNL association has become operational" with
    | some s, some (k, a) => if a.yes && m.was.last.all (·.2.number < k) then [⟨s.message.name⟩] else []
    | _, _ => []

/-- A request sent again after a failure message with the Time to Wait IE. `elapsed`: the time indicated has passed.
From: 38.413 8.7.1.3, 38.413 8.7.2.3, 38.413 8.7.3.3 -/
structure SentAgain where
  request : String
  elapsed : Bool
deriving DecidableEq

/-- After a failure with the Time to Wait IE, the node waits at least for this time before it starts the same procedure again towards the same node. -/
abbrev waitsBeforeReinitiating : Rule SentAgain where
  sources := [⟨"38.413", "8.7.1.3"⟩, ⟨"38.413", "8.7.2.3"⟩, ⟨"38.413", "8.7.3.3"⟩, ⟨"38.413", "9.3.1.56"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.request ∈ [setupNg, ranUpdate, amfUpdate]
  demands x := x.elapsed = true
  respected := ⟨setupNg, true⟩
  broken := ⟨amfUpdate, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsBeforeReinitiating.watch : Watch waitsBeforeReinitiating where
  read := observe fun m => each [(setupNg, "NG SETUP FAILURE"), (ranUpdate, "RAN CONFIGURATION UPDATE FAILURE"), (amfUpdate, "AMF CONFIGURATION UPDATE FAILURE")] fun (request, failure) => match m.sending request, m.was.sent failure with
    | some _, some f => if m.was.sentAt request < f.number && has f.message.ies "Time to Wait" then (m.was.isSo f.number "the time to wait has elapsed").map (⟨request, ·⟩) else none
    | _, _ => none

/-- A configuration update to which neither the acknowledgement nor the failure came. `again`: the content of the next one, `none` if the node does not send one.
From: 38.413 8.7.2.4, 38.413 8.7.3.4 -/
structure Unanswered where
  message : String
  content : List Ie
  again : Option (List Ie)
deriving DecidableEq

/-- The update that is sent again because no answer came has the same content. -/
abbrev repeatsTheSameUpdate : Rule Unanswered where
  sources := [⟨"38.413", "8.7.2.4"⟩, ⟨"38.413", "8.7.3.4"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ [ranUpdate, amfUpdate] ∧ x.again.isSome = true
  demands x := x.again = some x.content
  respected := ⟨ranUpdate, [word "RAN Node Name" "A"], some [word "RAN Node Name" "A"]⟩
  broken := ⟨amfUpdate, [word "AMF Name" "A"], some [word "AMF Name" "B"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The node may start the update again if neither answer came. -/
abbrev mayRepeatTheUpdate : Rule Unanswered where
  sources := [⟨"38.413", "8.7.2.4"⟩, ⟨"38.413", "8.7.3.4"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node"]
  applies x := x.message ∈ [ranUpdate, amfUpdate]
  demands x := x.again = some x.content
  respected := ⟨ranUpdate, [word "RAN Node Name" "A"], some [word "RAN Node Name" "A"]⟩
  broken := ⟨ranUpdate, [word "RAN Node Name" "A"], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unanswered (m : Moment) : List Unanswered := updated.flatMap fun (request, ok) =>
  match m.was.waiting request [ok, if request == ranUpdate then "RAN CONFIGURATION UPDATE FAILURE" else "AMF CONFIGURATION UPDATE FAILURE"] with
    | some q => if m.was.isSo q.number "neither the acknowledgement nor the failure of the update came" != some true then [] else match m.sending request, m.telling "settled" with
      | some s, _ => [⟨request, q.message.ies, some s.message.ies⟩]
      | none, some (n, _) => if n == q.source then [⟨request, q.message.ies, none⟩] else []
      | none, none => []
    | none => []
def repeatsTheSameUpdate.watch : Watch repeatsTheSameUpdate where read := observe unanswered
def mayRepeatTheUpdate.watch : Watch mayRepeatTheUpdate where read := observe unanswered

/-! ## Answers -/

/-- What an AMF, or an AIOTF, answers to an NG SETUP REQUEST, `none` if nothing though it had the time. `accepts`: it can accept the setup; `knownPlmn`: it identifies at least one of the PLMNs and SNPNs indicated; `knownRat`: it supports at least one of the RATs indicated. `fitting`: the Cause IE is one of those that fit, `none` if these are not known.
From: 38.413 8.7.1.2, 38.413 8.7.1.3, 38.413 8.7.1.4 -/
structure NgSetupAnswer where
  accepts : Bool
  knownPlmn : Bool
  knownRat : Bool
  answer : Option String
  fitting : Option Bool
deriving DecidableEq

/-- The AMF, or the AIOTF, answers with NG SETUP RESPONSE if it accepts the setup. If it identifies none of the PLMNs and SNPNs, or supports none of the RATs, it answers with NG SETUP FAILURE and an appropriate cause. -/
abbrev answersNgSetup : Rule NgSetupAnswer where
  sources := [⟨"38.413", "8.7.1.2"⟩, ⟨"38.413", "8.7.1.4"⟩]
  strength := .must
  actors := ["AMF", "AIOTF"]
  applies x := x.accepts = true ∨ x.knownPlmn = false ∨ x.knownRat = false
  demands x := if x.knownPlmn = true ∧ x.knownRat = true then x.answer = some ngSetUp else x.answer = some "NG SETUP FAILURE" ∧ x.fitting ≠ some false
  respected := ⟨true, true, true, some ngSetUp, none⟩
  broken := ⟨false, false, true, some "NG SETUP FAILURE", some false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- If it cannot accept the setup for another reason, it should answer with NG SETUP FAILURE and an appropriate cause. -/
abbrev shouldRefuseNgSetup : Rule NgSetupAnswer where
  sources := [⟨"38.413", "8.7.1.3"⟩]
  strength := .should
  actors := ["AMF", "AIOTF"]
  applies x := x.accepts = false ∧ x.knownPlmn = true ∧ x.knownRat = true
  demands x := x.answer = some "NG SETUP FAILURE" ∧ x.fitting ≠ some false
  respected := ⟨false, true, true, some "NG SETUP FAILURE", some true⟩
  broken := ⟨false, true, true, none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngSetupAnswers (m : Moment) : List NgSetupAnswer := match m.was.waiting setupNg [ngSetUp, "NG SETUP FAILURE"] with
  | none => []
  | some q =>
    let u := m.was; let none_ (fact : String) := u.isSo q.number fact == some true
    let plmn := !none_ "it identifies none of the PLMNs and SNPNs indicated"; let rat := !none_ "it supports none of the RATs indicated"
    let able := if plmn && rat then u.says q.number "can do what is asked" none none setupNg else some false
    let answered (r : Option SentMessage) := each [able] (·.map fun b => ⟨b, plmn, rat, r.map (·.message.name),
      r.bind fun r => (u.since q.number "causes that fit").map fun a => (wordIn r.message.ies "Cause").any fun c => a.ies.any (·.word? == some c)⟩)
    match (m.sending ngSetUp).orElse fun _ => m.sending "NG SETUP FAILURE", m.telling "settled" with
      | some r, _ => answered (some r)
      | none, some (n, _) => if n == q.target then answered none else []
      | none, none => []
def answersNgSetup.watch : Watch answersNgSetup where read := observe ngSetupAnswers
def shouldRefuseNgSetup.watch : Watch shouldRefuseNgSetup where read := observe ngSetupAnswers

/-- The UE-associated Logical NG-connection List IE of an NG RESET, and what the NG RESET ACKNOWLEDGE returns: the AMF UE NGAP ID and the RAN UE NGAP ID of each item.
From: 38.413 8.7.4.2.1, 38.413 8.7.4.2.2 -/
structure ResetAnswer where
  asked : List (Option Nat × Option Nat)
  returned : List (Option Nat × Option Nat)
deriving DecidableEq

def named (l : List (Option Nat × Option Nat)) : List (Option Nat × Option Nat) := l.filter (· != (none, none))
/-- The items of `l`, in this order, some of them left out, are those of the first list. -/
def isSelection : List (Option Nat × Option Nat) → List (Option Nat × Option Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: l => if a == b then isSelection r l else isSelection (a :: r) l

/-- The NG RESET ACKNOWLEDGE returns the items of the NG RESET, for connections known or unknown, in the same order and each with the identifiers that it had; only an empty item may be left out. -/
abbrev acknowledgesEachConnection : Rule ResetAnswer where
  sources := [⟨"38.413", "8.7.4.2.1"⟩, ⟨"38.413", "8.7.4.2.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.asked ≠ []
  demands x := named x.returned = named x.asked ∧ isSelection x.returned x.asked = true
  respected := ⟨[(some 1, none), (none, none), (none, some 2)], [(some 1, none), (none, some 2)]⟩
  broken := ⟨[(some 1, none), (none, some 2)], [(none, some 2), (some 1, none)]⟩
  respected_ok := by decide
  broken_ok := by decide
/-- An empty item of the NG RESET may be returned. -/
abbrev mayReturnEmptyItems : Rule ResetAnswer where
  sources := [⟨"38.413", "8.7.4.4.1"⟩, ⟨"38.413", "8.7.4.4.2"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node"]
  applies x := (none, none) ∈ x.asked
  demands x := (none, none) ∈ x.returned
  respected := ⟨[(some 1, none), (none, none)], [(some 1, none), (none, none)]⟩
  broken := ⟨[(some 1, none), (none, none)], [(some 1, none)]⟩
  respected_ok := by decide
  broken_ok := by decide
/-- Empty items of the NG RESET, one or more, may be left out. -/
abbrev mayOmitEmptyItems : Rule ResetAnswer where
  sources := [⟨"38.413", "8.7.4.2.1"⟩, ⟨"38.413", "8.7.4.2.2"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node"]
  applies x := (none, none) ∈ x.asked
  demands x := x.returned.count (none, none) < x.asked.count (none, none)
  respected := ⟨[(some 1, none), (none, none)], [(some 1, none)]⟩
  broken := ⟨[(some 1, none), (none, none)], [(some 1, none), (none, none)]⟩
  respected_ok := by decide
  broken_ok := by decide
def connectionItems (l : List Ie) : List (Option Nat × Option Nat) := (itemsIn l "UE-associated Logical NG-connection List").map fun i => (numberIn i "AMF UE NGAP ID", numberIn i "RAN UE NGAP ID")
def resetAnswers (m : Moment) : List ResetAnswer := match m.sending resetAcknowledge, m.was.waiting resetNg [resetAcknowledge] with
  | some r, some q => [⟨connectionItems (partsIn q.message.ies "Part of NG interface"), connectionItems r.message.ies⟩]
  | _, _ => []
def acknowledgesEachConnection.watch : Watch acknowledgesEachConnection where read := observe resetAnswers
def mayReturnEmptyItems.watch : Watch mayReturnEmptyItems where read := observe resetAnswers
def mayOmitEmptyItems.watch : Watch mayOmitEmptyItems where read := observe resetAnswers

/-- A response that says that something is released. `released`: that this is done when the response is sent; `radioReleased`: that the release of radio resources is completed too, if it was said.
From: 38.413 8.7.4.2.1, 38.413 8.7.4.2.2, 38.413 8.18.2.2 -/
structure ReleaseAnswer where
  response : String
  released : Option Bool
  radioReleased : Option Bool
deriving DecidableEq

def releasedBefore : List (String × String × String) := [(resetNg, resetAcknowledge, "the resources and identifiers on NG are released"), ("DISTRIBUTION RELEASE REQUEST", "DISTRIBUTION RELEASE RESPONSE", "the NG-U resource of the MBS session is removed")]
/-- The NG RESET ACKNOWLEDGE is sent once the NG resources and the UE NGAP IDs, or for the AIOTF all NG resources, are released; the DISTRIBUTION RELEASE RESPONSE, once the NG-U resource of the MBS session is removed. -/
abbrev answersOnceReleased : Rule ReleaseAnswer where
  sources := [⟨"38.413", "8.7.4.2.1"⟩, ⟨"38.413", "8.7.4.2.2"⟩, ⟨"38.413", "8.18.2.2"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies x := x.response ∈ releasedBefore.map (·.2.1) ∧ x.released.isSome = true
  demands x := x.released = some true
  respected := ⟨resetAcknowledge, some true, some false⟩
  broken := ⟨"DISTRIBUTION RELEASE RESPONSE", some false, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The NG-RAN node does not need to wait for the release of the radio resources before it returns the NG RESET ACKNOWLEDGE. -/
abbrev mayAnswerBeforeRadioRelease : Rule ReleaseAnswer where
  sources := [⟨"38.413", "8.7.4.2.1"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := x.response = resetAcknowledge ∧ x.radioReleased.isSome = true
  demands x := x.radioReleased = some false
  respected := ⟨resetAcknowledge, some true, some false⟩
  broken := ⟨resetAcknowledge, some true, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseAnswers (m : Moment) : List ReleaseAnswer := each releasedBefore fun (request, response, fact) => match m.sending response, m.was.waiting request [response] with
  | some _, some q => some ⟨response, m.was.isSo q.number fact, m.was.isSo q.number "the release of radio resources is completed"⟩
  | _, _ => none
def answersOnceReleased.watch : Watch answersOnceReleased where read := observe releaseAnswers
def mayAnswerBeforeRadioRelease.watch : Watch mayAnswerBeforeRadioRelease where read := observe releaseAnswers

/-- An IE that the answer has to give with the value of the request.
From: 38.413 8.9.2.2, 38.413 8.18.1.2, 38.413 8.18.2.2, 38.413 8.18.3.2, 38.413 8.18.4.2, 38.413 8.18.5.2 -/
structure CopiedIe where
  answer : String
  asked : Ie
  answered : Option Ie
deriving DecidableEq

/-- The IEs that name an A-IoT session. -/
def aiotSession : List String := ["AIOTF Identifier", "A-IoT Correlation Identifier"]
/-- The request that a message answers, or for an INVENTORY REPORT, the last INVENTORY REQUEST that its sender received. -/
def UeView.askedBy (u : UeView) (request answer : String) (sender : String) : Option SentMessage :=
  if answer == "INVENTORY REPORT" then (u.sent request).filter (·.target == sender) else u.waiting request [answer]
def copied : List (String × String × List String) := [("PWS CANCEL REQUEST", "PWS CANCEL RESPONSE", ["Message Identifier", "Serial Number"]), ("DISTRIBUTION SETUP REQUEST", "DISTRIBUTION SETUP RESPONSE", ["MBS Area Session ID"]),
  ("DISTRIBUTION RELEASE REQUEST", "DISTRIBUTION RELEASE RESPONSE", ["MBS Area Session ID"]), ("MULTICAST SESSION ACTIVATION REQUEST", "MULTICAST SESSION ACTIVATION RESPONSE", ["MBS Session ID"]),
  ("MULTICAST SESSION DEACTIVATION REQUEST", "MULTICAST SESSION DEACTIVATION RESPONSE", ["MBS Session ID"]), (multicastUpdate, "MULTICAST SESSION UPDATE RESPONSE", ["MBS Area Session ID"]),
  ("INVENTORY REQUEST", "INVENTORY RESPONSE", aiotSession), ("INVENTORY REQUEST", "INVENTORY REPORT", aiotSession), ("COMMAND REQUEST", "COMMAND RESPONSE", aiotSession ++ ["RAN A-IoT Device NGAP ID"])]
/-- The answer says with the same values what it answers: the warning message for a PWS CANCEL, the MBS session for a multicast session activated or deactivated, and the MBS Area Session ID that a request for a location dependent multicast session has.
For A-IoT, the INVENTORY RESPONSE and each INVENTORY REPORT have the AIOTF Identifier and the A-IoT Correlation Identifier of the INVENTORY REQUEST, and the COMMAND RESPONSE these and the RAN A-IoT Device NGAP ID of the COMMAND REQUEST. -/
abbrev copiesFromRequest : Rule CopiedIe where
  sources := [⟨"38.413", "8.9.2.2"⟩, ⟨"38.413", "8.18.1.2"⟩, ⟨"38.413", "8.18.2.2"⟩, ⟨"38.413", "8.18.3.2"⟩, ⟨"38.413", "8.18.4.2"⟩, ⟨"38.413", "8.18.5.2"⟩, ⟨"38.413", "8.20.1.2"⟩, ⟨"38.413", "8.20.3.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ c ∈ copied, c.2.1 = x.answer ∧ x.asked.name ∈ c.2.2
  demands x := x.answered = some x.asked
  respected := ⟨"PWS CANCEL RESPONSE", num "Serial Number" 5, some (num "Serial Number" 5)⟩
  broken := ⟨"DISTRIBUTION SETUP RESPONSE", num "MBS Area Session ID" 5, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def copiesFromRequest.watch : Watch copiesFromRequest where
  read := observe fun m => copied.flatMap fun (request, answer, names) => match m.sending answer with
    | some r => match m.was.askedBy request answer r.source with
      | some q => each names fun x => (get q.message.ies x).map fun i => ⟨answer, i, get r.message.ies x⟩
      | none => []
    | none => []

/-! ## Error Indication -/

/-- An ERROR INDICATION. `cause`, `diagnostics`: it has the Cause IE, the Criticality Diagnostics IE. `ueAssociated`: the error is in a message with UE-associated signalling, if it is known. `amfId`, `ranId`, `tmsi`: it has these identifiers. `onlyTmsi`: only the 5G-S-TMSI identifies the UE, for NB-IoT with Control Plane CIoT 5GS Optimisation.
`wrongIds`: one or both of the UE NGAP IDs received are not correct; `fitting`: its cause is one of those that fit, if these are known.
From: 38.413 8.7.5.1, 38.413 8.7.5.2, 38.413 9.2.6.13 -/
structure ErrorReport where
  cause : Bool
  diagnostics : Bool
  ueAssociated : Option Bool
  amfId : Bool
  ranId : Bool
  tmsi : Bool
  onlyTmsi : Bool
  wrongIds : Bool
  fitting : Option Bool
deriving DecidableEq

/-- An ERROR INDICATION has the Cause IE or the Criticality Diagnostics IE. It has both UE NGAP IDs if the error is in a message with UE-associated signalling, and none if it is not; the 5G-S-TMSI if this alone identifies the UE; and an appropriate cause if an identifier received is not correct. -/
abbrev errorIndicationIdentifies : Rule ErrorReport where
  sources := [⟨"38.413", "8.7.5.1"⟩, ⟨"38.413", "8.7.5.2"⟩, ⟨"38.413", "9.2.6.13"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node"]
  applies _ := True
  demands x := (x.cause = true ∨ x.diagnostics = true) ∧ (x.ueAssociated = some true → x.onlyTmsi = false → x.amfId = true ∧ x.ranId = true) ∧ (x.ueAssociated = some false → x.amfId = false ∧ x.ranId = false) ∧
    (x.onlyTmsi = true → x.tmsi = true) ∧ (x.wrongIds = true → x.cause = true ∧ x.fitting ≠ some false)
  respected := ⟨true, false, some true, true, true, false, false, true, some true⟩
  broken := ⟨false, false, some true, true, true, false, false, false, none⟩
  respected_ok := by decide
  broken_ok := by decide
def errorIndicationIdentifies.watch : Watch errorIndicationIdentifies where
  read := observe fun m => match m.sending "ERROR INDICATION" with
    | none => []
    | some s =>
      let u := m.was; let i := s.message.ies; let start := u.sentAt "ERROR INDICATION"; let so (fact : String) := u.isSo start fact
      let fitting := (u.since start "causes that fit").map fun a => a.ies.any fun c => c.word? == wordIn i "Cause"
      [⟨has i "Cause", has i "Criticality Diagnostics", so "the error is in a message with UE-associated signalling", has i "AMF UE NGAP ID", has i "RAN UE NGAP ID", has i "5G-S-TMSI", so "only the 5G-S-TMSI is used to identify the UE" == some true,
        so "the AMF UE NGAP ID or the RAN UE NGAP ID received is not correct" == some true, fitting⟩]

def tmsiCase : UseCase := ⟨"ERROR INDICATION", ["5G-S-TMSI"], "identification of the UE", [.given (.so "the UE is an NB-IoT UE using Control Plane CIoT 5GS Optimisation")], none⟩
/-- The node that receives an ERROR INDICATION with the 5G-S-TMSI, for an NB-IoT UE that uses Control Plane CIoT 5GS Optimisation, identifies the UE by it. -/
abbrev identifiesUeByTmsi : Rule Use where
  sources := [⟨"38.413", "8.7.5.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := tmsiCase.covers x = true
  demands x := x.used = some x.received
  respected := ⟨"ERROR INDICATION", ["5G-S-TMSI"], tmsiCase.when_, num "5G-S-TMSI" 7, "identification of the UE", some (num "5G-S-TMSI" 7)⟩
  broken := ⟨"ERROR INDICATION", ["5G-S-TMSI"], tmsiCase.when_, num "5G-S-TMSI" 7, "identification of the UE", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiesUeByTmsi.watch : Watch identifiesUeByTmsi where read := usesOf [tmsiCase]

/-! ## TNL associations -/

/-- What the NG-RAN node, or the AMF, does with a TNL association that an item of a configuration update can mean. An endpoint is an IP address and a port. `ran`, `amf`: the endpoints of the association; `ranAsked`, `amfAsked`: those of the item, whose port, or which as a whole, can be missing.
From: 38.413 8.7.2.2, 38.413 8.7.3.2 -/
structure TnlAssociation where
  list : String
  ran : Nat × Nat
  amf : Nat × Nat
  ranAsked : Option (Nat × Option Nat)
  amfAsked : Option (Nat × Option Nat)
  done : Bool
deriving DecidableEq

/-- The endpoint is the one asked for: the same IP address, and the same port if one is given; any endpoint, if none is. -/
def isAsked (endpoint : Nat × Nat) (asked : Option (Nat × Option Nat)) : Bool := asked.all fun (a, p) => a == endpoint.1 && p.all (· == endpoint.2)
def ranRemovals : String := "NG-RAN TNL Association to Remove List"
def amfRemovals : String := "AMF TNL Association to Remove List"
def amfChanges : String := "AMF TNL Association to Update List"
/-- A node that supports it removes, or updates, each TNL association that the list indicates. An endpoint is indicated by its IP address and port, or without a port by its IP address, for any port. An item to remove indicates the associations of the endpoint of the sender with the endpoint of the receiver, if this is given, or else with any. An item to update indicates the endpoint at the AMF. -/
abbrev changesTnlAssociations : Rule TnlAssociation where
  sources := [⟨"38.413", "8.7.2.2"⟩, ⟨"38.413", "8.7.3.2"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.list ∈ [ranRemovals, amfRemovals, amfChanges] ∧ isAsked x.ran x.ranAsked = true ∧ isAsked x.amf x.amfAsked = true
  demands x := x.done = true
  respected := ⟨ranRemovals, (1, 5000), (2, 38412), some (1, none), none, true⟩
  broken := ⟨amfRemovals, (1, 5000), (2, 38412), some (1, some 5000), some (2, none), false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The endpoint in a CP Transport Layer Information: in one of its two alternatives. -/
def endpointIn (l : List Ie) (name : String) : Option (Nat × Option Nat) := let p := partsIn l name; let p := p ++ p.flatMap (·.parts); (numberIn p "Endpoint IP Address").map (·, numberIn p "Port Number")
def changesTnlAssociations.watch : Watch changesTnlAssociations where
  read := observe fun m =>
    let of (act message list ran amf : String) : List TnlAssociation := match m.telling act, m.was.sent message with
      | some (n, a), some s => if s.target != n || !m.supports n list then [] else
        let e := ((a.numbers.getD 0 0, a.numbers.getD 1 0), (a.numbers.getD 2 0, a.numbers.getD 3 0))
        ((itemsIn s.message.ies list).map fun i => ⟨list, e.1, e.2, endpointIn i ran, endpointIn i amf, a.yes⟩ : List TnlAssociation).filter fun x => isAsked x.ran x.ranAsked && isAsked x.amf x.amfAsked
      | _, _ => []
    of "removes a TNL association" ranUpdate ranRemovals "TNL Association Transport Layer Address" "TNL Association Transport Layer Address at AMF" ++
    of "removes a TNL association" amfUpdate amfRemovals "TNL Association Transport Layer Address NG-RAN" "AMF TNL Association Address" ++ of "updates a TNL association" amfUpdate amfChanges "" "AMF TNL Association Address"

/-- The port that the NG-RAN node takes for an endpoint of the AMF TNL Association to Add List. `given`: the Port Number IE.
From: 38.413 8.7.3.2 -/
structure PortTaken where
  given : Option Nat
  taken : Nat
deriving DecidableEq

/-- Without a Port Number IE, the port is 38412. -/
abbrev assumesDefaultPort : Rule PortTaken where
  sources := [⟨"38.413", "8.7.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.given = none
  demands x := x.taken = 38412
  respected := ⟨none, 38412⟩
  broken := ⟨none, 5000⟩
  respected_ok := by decide
  broken_ok := by decide
def addList : String := "AMF TNL Association to Add List"
def added (m : Moment) : List (Nat × Option Nat) := ((m.was.sent amfUpdate).map fun s => each (itemsIn s.message.ies addList) (endpointIn · "AMF TNL Association Address")).getD []
def assumesDefaultPort.watch : Watch assumesDefaultPort where
  read := observe fun m => match m.telling "takes a port" with | some (_, a) => each (added m) fun (i, p) => if a.numbers.head? == some i && p.isNone then some ⟨p, a.numbers.getD 1 0⟩ else none | none => []

/-- A TNL association that an AMF CONFIGURATION UPDATE asks to add, and where the acknowledgement lists it.
From: 38.413 8.7.3.2 -/
structure TnlSetup where
  established : Bool
  inSetup : Bool
  inFailed : Bool
deriving DecidableEq

/-- The AMF CONFIGURATION UPDATE ACKNOWLEDGE lists the TNL associations established in the AMF TNL Association Setup List IE, and those that failed to be established in the AMF TNL Association Failed to Setup List IE. -/
abbrev reportsTnlSetups : Rule TnlSetup where
  sources := [⟨"38.413", "8.7.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.inSetup = x.established ∧ x.inFailed = !x.established
  respected := ⟨false, false, true⟩
  broken := ⟨true, false, false⟩
  respected_ok := by decide
  broken_ok := by decide
def reportsTnlSetups.watch : Watch reportsTnlSetups where
  read := observe fun m => match m.sending "AMF CONFIGURATION UPDATE ACKNOWLEDGE" with
    | none => []
    | some r => if !m.supports r.source addList then [] else
      let listed (l name : String) := each (itemsIn r.message.ies l) (endpointIn · name)
      each (added m) fun (i, p) => (m.was.says (m.was.sentAt amfUpdate) "establishes a TNL association" none none (Act.keyOf [i, p.getD 0])).map fun b =>
        ⟨b, (listed "AMF TNL Association Setup List" "AMF TNL Association Address").contains (i, p), (listed "AMF TNL Association Failed to Setup List" "TNL Association Address").contains (i, p)⟩

/-! ## Overload -/

/-- The signalling of a UE that establishes its RRC connection, while an OVERLOAD START with these IEs holds. `sent`: the NG-RAN node sends it to the AMF. `guamiSupported`: it supports the GUAMI List IE; `guami`: the one for which the signalling is, if it is known.
From: 38.413 8.7.7.2 -/
structure OverloadedSignalling where
  overload : List Ie
  rat : String
  cause : String
  slices : List Ie
  guami : Option Ie
  guamiSupported : Bool
  sent : Bool
deriving DecidableEq

/-- The four values of the Overload Action IE, as 38.413 9.3.1.105 writes them: for each RAT, the RRC causes rejected or, if `only`, those that alone are permitted.
From: 38.413 8.7.7.2, 38.413 9.3.1.105 -/
structure OverloadAction where
  action : String
  only : Bool
  nr : List String
  eutra : List String
deriving DecidableEq

def overloadActions : List OverloadAction := [
  ⟨"Reject RRC connection establishments for non-emergency MO DT", false, ["mo-data", "mo-SMS", "mo-VideoCall", "mo-VoiceCall"], ["mo-data", "mo-VoiceCall"]⟩,
  ⟨"Reject RRC connection establishments for Signalling", false, ["mo-data", "mo-SMS", "mo-signalling", "mo-VideoCall", "mo-VoiceCall"], ["mo-data", "mo-signalling", "mo-VoiceCall"]⟩,
  ⟨"Permit Emergency Sessions and mobile terminated services only", true, ["emergency", "mt-Access"], ["emergency", "mt-Access"]⟩,
  ⟨"Permit High Priority Sessions and mobile terminated services only", true, ["highPriorityAccess", "mps-PriorityAccess", "mcs-PriorityAccess", "mt-Access"], ["highPriorityAccess", "mo-ExceptionData", "mt-Access"]⟩]
/-- This overload action has this RRC cause rejected. -/
def rejects (action rat cause : String) : Bool := overloadActions.any fun o => o.action == action && ((if rat == "E-UTRA" then o.eutra else o.nr).contains cause != o.only)
/-- The Overload Action in an Overload Response. -/
def actionIn (l : List Ie) (response : String) : Option String := wordIn (partsIn l response) "Overload Action"
/-- What the AMF Overload Response IE has rejected, if no percentage is given. -/
def OverloadedSignalling.rejectedByAction (x : OverloadedSignalling) : Bool := !has x.overload "AMF Traffic Load Reduction Indication" && (actionIn x.overload "AMF Overload Response").any (rejects · x.rat x.cause)
/-- What the Overload Start NSSAI List IE has rejected: all S-NSSAIs requested are in the list, and each item that has one of them gives no percentage, and no overload action or one that rejects the cause. -/
def OverloadedSignalling.rejectedBySlices (x : OverloadedSignalling) : Bool :=
  let items := (itemsIn x.overload "Overload Start NSSAI List").map fun i => (i, (itemsIn i "Slice Overload List").flatten)
  let mine := items.filter fun (_, l) => x.slices.any l.contains
  !x.slices.isEmpty && (x.slices.all fun s => items.any (·.2.contains s)) && mine.all fun (i, _) => !has i "Slice Traffic Load Reduction Indication" && (actionIn i "Slice Overload Response").all (rejects · x.rat x.cause)
/-- The traffic is one to which the overload applies: any, or with a GUAMI List IE, for a node that supports it, that for a GUAMI of the list. -/
def OverloadedSignalling.concerned (x : OverloadedSignalling) : Bool := !has x.overload "GUAMI List" || !x.guamiSupported || (itemsIn x.overload "GUAMI List").any fun i => x.guami.any i.contains

/-- As long as the AMF is overloaded and gives no percentage, the NG-RAN node does not send it the signalling traffic indicated as to be rejected: by the Overload Action IE of the AMF Overload Response IE, for the RRC cause; and by the Overload Start NSSAI List IE, for a UE whose requested NSSAI only has S-NSSAIs of the list, for the causes of the Slice Overload Response IE or, without it, for any.
With a percentage, the traffic is reduced by it: see `usesInterfaceIes`. -/
abbrev rejectsSignallingInOverload : Rule OverloadedSignalling where
  sources := [⟨"38.413", "8.7.7.2"⟩, ⟨"38.413", "9.3.1.105"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.concerned = true ∧ (x.rejectedByAction = true ∨ x.rejectedBySlices = true)
  demands x := x.sent = false
  respected := ⟨[group "AMF Overload Response" [word "Overload Action" "Permit Emergency Sessions and mobile terminated services only"]], "NR", "mo-data", [], none, false, false⟩
  broken := ⟨[list "Overload Start NSSAI List" [[list "Slice Overload List" [[slice1]]]]], "NR", "mt-Access", [slice1], none, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsSignallingInOverload.watch : Watch rejectsSignallingInOverload where
  read := observe fun m => match m.telling "sends signalling to the AMF", m.was.sent "OVERLOAD START" with
    | some (n, a), some s => if s.target != n || s.number < m.was.sentAt "OVERLOAD STOP" || s.number < m.was.sentAt ngSetUp then [] else
      [⟨s.message.ies, a.detail, (wordIn a.ies "RRC Establishment Cause").getD "", (itemsIn a.ies "Requested NSSAI").flatten, a.ies[2]?, m.supports n "GUAMI List", a.yes⟩]
    | _, _ => []

/-! ## What the AMF passes on -/

/-- An IE of a message of an NG-RAN node that the AMF is to transfer, towards `towards`. `sent`, `destination`: what it transfers and where, `none` if it did not though it had the time.
From: 38.413 8.8.1.2, 38.413 8.16.1.2, 38.413 8.17.3.2 -/
structure ForwardedIe where
  message : String
  received : Ie
  towards : Option Ie
  sent : Option Ie
  destination : Option Ie
deriving DecidableEq

def toForward : List (String × String) := [(uplinkSon, "SON Configuration Transfer"), (uplinkSon, "EN-DC SON Configuration Transfer"), (uplinkSon, "Inter-system SON Configuration Transfer"), ("UPLINK RIM INFORMATION TRANSFER", "RIM Information Transfer"),
  ("BROADCAST SESSION RELEASE RESPONSE", "MBS Session Release Response Transfer")]
/-- The AMF transfers these IEs unchanged, without interpreting them: a SON Configuration Transfer towards the target NG-RAN node, by its NR CGI if the AMF supports it and the IE is there; one for EN-DC, or for another system, towards an MME that serves the target eNB; RIM information towards the target NG-RAN node; and what an NG-RAN node says at the release of a broadcast session, to the MB-SMF. -/
abbrev forwardsTransparently : Rule ForwardedIe where
  sources := [⟨"38.413", "8.8.1.1"⟩, ⟨"38.413", "8.8.1.2"⟩, ⟨"38.413", "8.16.1.1"⟩, ⟨"38.413", "8.16.1.2"⟩, ⟨"38.413", "8.17.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := (x.message, x.received.name) ∈ toForward ∧ x.towards.isSome = true
  demands x := x.sent = some x.received ∧ x.destination = x.towards
  respected := ⟨"BROADCAST SESSION RELEASE RESPONSE", group "MBS Session Release Response Transfer" [], some (group "MB-SMF" []), some (group "MBS Session Release Response Transfer" []), some (group "MB-SMF" [])⟩
  broken := ⟨"UPLINK RIM INFORMATION TRANSFER", group "RIM Information Transfer" [num "RIM Information" 1], some (num "Global RAN Node ID" 2), none, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Where the IE is to go. -/
def destinationOf (cell : Bool) (i : Ie) : Option Ie :=
  let p := i.parts
  if i.name == "SON Configuration Transfer" then let t := partsIn p "Target RAN Node ID SON"
    (if cell && !anywhere "SON Information Reply" 2 p then get t "NR CGI" else none).orElse fun _ => get t "Global RAN Node ID"
  else if i.name == "EN-DC SON Configuration Transfer" then get p "Target eNB-ID"
  else if i.name == "Inter-system SON Configuration Transfer" then get (partsIn p "from NG-RAN to E-UTRAN") "Target eNB-ID"
  else if i.name == "RIM Information Transfer" then get (partsIn p "Target RAN Node ID RIM") "Global RAN Node ID"
  else some (group "MB-SMF" [])
def forwardsTransparently.watch : Watch forwardsTransparently where
  read := observe fun m => toForward.flatMap fun (message, ie) => match m.was.sent message with
    | none => []
    | some s => match get s.message.ies ie with
      | none => []
      | some i => let row := ForwardedIe.mk message i (destinationOf (m.supports s.target "NR CGI") i)
        match m.telling "forwards", m.telling "settled" with
          | some (n, a), _ => if n == s.target && a.detail == ie then [row a.ies.head? a.ies[1]?] else []
          | none, some (n, _) => if n == s.target && (m.was.since s.number "forwards" none none ie).isNone then [row none none] else []
          | none, none => []

/-! ## Traffic over Xn -/

/-- GTP or SCTP traffic that an NG-RAN node sends to a peer, whose item of the Xn Extended Transport Layer Addresses IE it received. `ipSec`: the IP-Sec Transport Layer Address of the item, `gtp`, `sctp`: the other addresses. `star`: the node uses one IPsec tunnel for all its NG and Xn traffic. `endpoint`: where the traffic is sent, and `tunnel`: the endpoint of the IP-Sec tunnel that it is in.
From: 38.413 8.8.2.2 -/
structure XnTraffic where
  protocol : String
  ipSec : Option Nat
  gtp : List Nat
  sctp : List Nat
  star : Bool
  endpoint : Option Nat
  tunnel : Option Nat
deriving DecidableEq

/-- With an IP-Sec Transport Layer Address, GTP traffic, if there are GTP addresses, and SCTP traffic, if there are SCTP addresses or no GTP address, is within an IP-Sec tunnel terminated at this address. Without it, GTP traffic is terminated at one of the GTP addresses. All this is for a node that does not use one IPsec tunnel for all its traffic. -/
abbrev xnTrafficFollowsAddresses : Rule XnTraffic where
  sources := [⟨"38.413", "8.8.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.star = false ∧ ((x.protocol = "GTP" ∧ x.gtp ≠ []) ∨ (x.protocol = "SCTP" ∧ x.ipSec.isSome = true ∧ (x.sctp ≠ [] ∨ x.gtp = [])))
  demands x := x.tunnel = x.ipSec ∧ (x.protocol = "GTP" → x.ipSec = none → ∃ e ∈ x.gtp, x.endpoint = some e)
  respected := ⟨"GTP", none, [4, 5], [], false, some 5, none⟩
  broken := ⟨"SCTP", some 3, [4], [6], false, some 6, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def xnTrafficFollowsAddresses.watch : Watch xnTrafficFollowsAddresses where
  read := observe fun m => match m.telling "sends Xn traffic" with
    | none => []
    | some (_, a) => let i := partsIn a.ies "Item"; let of (list : String) := (itemsIn i list).filterMap fun x => x.head?.bind (·.number?)
      [⟨a.detail, numberIn i "IP-Sec Transport Layer Address", of "Xn GTP Transport Layer Addresses", of "Xn SCTP Transport Layer Addresses", m.was.saysSo "it uses one IPsec tunnel for all NG and Xn traffic", numberIn a.ies "Endpoint", numberIn a.ies "Tunnel"⟩]

/-- The answer of an NG-RAN node to a SON Information Request for the "Xn TNL Configuration Info", with the Requested TNL Information IE, whose PLMN is `asked`. `target`, `source`: the PLMN of the Selected TAI of the Target RAN Node ID SON IE, and of the Source RAN Node ID IE. `supported`: the node supports the Requested TNL Information IE. `gives`: an UPLINK RAN CONFIGURATION TRANSFER with the Xn TNL configuration information came.
From: 38.413 8.8.2.2, 38.413 8.8.2.3 -/
structure XnRequest where
  asked : Nat
  target : Option Nat
  source : Option Nat
  supported : Bool
  gives : Bool
deriving DecidableEq

/-- An NG-RAN node that supports it answers with the Xn TNL configuration information in an UPLINK RAN CONFIGURATION TRANSFER, for the PLMN requested. If this PLMN is neither that of the target nor that of the source, the text leaves open what the node does. -/
abbrev givesXnConfiguration : Rule XnRequest where
  sources := [⟨"38.413", "8.8.2.2"⟩, ⟨"38.413", "8.8.2.3"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.supported = true ∧ (x.target = some x.asked ∨ x.source = some x.asked)
  demands x := x.gives = true
  respected := ⟨1, some 1, some 2, true, true⟩
  broken := ⟨1, some 1, some 2, true, false⟩
  respected_ok := by decide
  broken_ok := by decide
def givesXnConfiguration.watch : Watch givesXnConfiguration where
  read := observe fun m => match m.telling "settled", m.was.sent downlinkSon with
    | some (n, _), some s =>
      let t := partsIn s.message.ies "SON Configuration Transfer"; let plmn (x : String) := numberIn (partsIn (partsIn t x) "Selected TAI") "PLMN Identity"
      match numberIn t "Requested TNL Information" with
        | some p => if s.target != n || wordIn (partsIn t "SON Information") "SON Information Request" != some "Xn TNL Configuration Info" then [] else
          [⟨p, plmn "Target RAN Node ID SON", plmn "Source RAN Node ID", m.supports n "Requested TNL Information", (m.was.sent uplinkSon).any fun r => s.number < r.number && !(everywhere (inReply []) r.message.ies).isEmpty⟩]
        | none => []
    | _, _ => []

end FiveG.Ngap
