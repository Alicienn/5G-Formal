import FiveG.NrRrc.ReconfOther
import FiveG.NrRrc.ReconfComplete
import FiveG.NrRrc.MeasReportParts

/-! Words of the UE assistance information (38.331 5.7.4), which the files `Assist…` share.

* **A kind of assistance information** has the name of the field of UEAssistanceInformation that carries it. Two fields that the text treats together have the name of the first, such as `maxBW-Preference` for maxBW-PreferenceFR2-2 as well.
* **Starting the procedure.** Something happens about one kind: `happens (assistMeets kind occasion)`. The UE then starts the procedure, or not: `does (assistBegins kind)`.
* **The steps upon initiating it** have a cause of their own, `happens assistTurn`. The facts said before it are those on which the steps decide. For each kind that is due, the UE does `assistProvides kind`, and starts the timer of that kind; then it submits UEAssistanceInformation.
* **After a reconfiguration with sync** (5.3.5.3) the UE sends the information again: in that turn `assistProvides kind` is written too, for each kind sent again.
* **One message** answers all the `assistProvides` written since the previous UEAssistanceInformation of the same turn. Two cell groups have two messages.
* **The cell group** is the thing that a deed is about, as in `reconfOn (assistProvides "drx-Preference") "SCG"`; a deed on the MCG, or on no cell group, names none.
* **What the UE has to tell** is the fact `assistOwn kind group message`: the values that it prefers, or measures, each under the name of the field that is to carry it. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts)
open FiveG.Gtpu (pack unpack)

/-! ## Causes and deeds -/

/-- Cause: something happens about this kind of assistance information. -/
def assistMeets (kind occasion : String) : Act := meetsInRrc kind occasion
def assistConfigured := "configured to provide it"
def assistChange := "change of it"
/-- Cause: the UE has started the procedure, and now does its steps. -/
def assistTurn : Act := meetsInRrc "start of the UE assistance information procedure"
/-- Deed: the UE starts the procedure for this kind. -/
def assistBegins (kind : String) : Act := initiates "5.7.4" kind
/-- Deed: the UE starts the transmission of UEAssistanceInformation to provide this kind. -/
def assistProvides (kind : String) : Act := initiates "5.7.4.3" kind

/-! ## Facts -/

/-- Fact: the UE is configured with this field of otherConfig, for this cell group if it is one of a cell group. -/
def assistSet (config : String) (group : String := "") : Act := configuredWith (if group == "" then config else config ++ " for the " ++ group)
/-- Fact: since it was configured to provide this field of UEAssistanceInformation, the UE has sent one with it. -/
def assistSaid (field : String) (group : String := "") : Act := { verb := "has sent, since it was configured to, UEAssistanceInformation with", name := field, value := group }
/-- Fact: what the UE has to tell in this field is not what it told in the last message that had it. -/
def assistOther (field : String) (group : String := "") : Act := { verb := "has now something else to tell than it last told in", name := field, value := group }
/-- Fact: the UE has this preference, or this need. -/
def assistPrefers (what : String) (group : String := "") : Act := { verb := "has for its assistance information a preference on", name := what, value := group }
/-- Fact: this is what the UE has to tell of this kind, each value under the name of the field that is to carry it. -/
def assistOwn (kind group : String) (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act :=
  { verb := "has to tell in its assistance information", name := kind, value := group, about := pack ({ name := kind, fields := fields, numbers := numbers } : RrcMessage) }

/-- Fact: the UE is configured with a serving cell on this frequency range: FR1, FR2-1 or FR2-2. -/
def assistServes (range : String) : Act := configuredWith "serving cell on" range

/-! ## Reading a turn -/

/-- The UE does the steps of the procedure. -/
def assistActs {l : List Act} (x : RrcDeed l) : Bool := x.after assistTurn
/-- The deeds `assistProvides` that the message answers: those since the previous one of the turn. -/
def assistAsked {l : List Act} (x : RrcDeed l) : List Act :=
  (x.earlier.reverse.takeWhile fun a => !(a.verb == (submission "").verb && a.name == ueAssistanceInformation)).filter fun a => a.verb == (assistProvides "").verb && a.name == (assistProvides "").name && a.value != ""
def assistTells {l : List Act} (x : RrcDeed l) (kind : String) : Bool := (assistAsked x).any (·.value == kind)
/-- The cell group that the message is about. -/
def assistGroup {l : List Act} (x : RrcDeed l) (kind : String) : String := (((assistAsked x).find? (·.value == kind)).map fun a => if a.about.isEmpty then "MCG" else word a.about).getD "MCG"
/-- What the UE has to tell of this kind, for the cell group of the message. -/
def assistHeld {l : List Act} (x : RrcDeed l) (kind : String) : RrcMessage :=
  ((x.known.find? fun a => a.verb == (assistOwn "" "" []).verb && a.name == kind && (a.value == "" || a.value == assistGroup x kind)).map fun a => unpack a.about).getD {}
/-- The deeds `assistProvides` that the message answers, for a deed that follows the message. -/
def assistAskedBefore {l : List Act} (x : RrcDeed l) : List Act :=
  ((x.earlier.reverse.dropWhile fun a => a.verb == (submission "").verb && a.name == ueAssistanceInformation).takeWhile fun a => !(a.verb == (submission "").verb && a.name == ueAssistanceInformation)).filter fun a => a.verb == (assistProvides "").verb && a.name == (assistProvides "").name && a.value != ""
/-- The deed is the submission of UEAssistanceInformation. -/
def assistSends {l : List Act} (x : RrcDeed l) : Bool := x.submits ueAssistanceInformation && x.done

/-! ## Comparing a field with what the UE has to tell -/

/-- The field `f` of the message has the values that the UE has under the name `own`, be they words or numbers. -/
def assistSame (m own : RrcMessage) (f g : String) : Bool := m.all f == own.all g && m.number f == own.number g
/-- The parts of a field have what the UE has to tell of them, and are absent when it has nothing for them. -/
def assistCopies (m own : RrcMessage) (field : String) (parts : List String) : Bool := parts.all fun p => assistSame m own (resumeEntryOf p field) p
/-- A group of values that go together is there when the UE has a preference on it, with all its values, and absent otherwise. -/
def assistWhole (m own : RrcMessage) (field : String) (group : String × List String) : Bool :=
  let (g, parts) := group; let place := resumeEntryOf g field
  m.has place == own.has g && parts.all fun p => if own.has g then m.has (resumeEntryOf p place) && assistSame m own (resumeEntryOf p place) (resumeEntryOf p g) else !m.has (resumeEntryOf p place)

/-! ## Writing examples and scenarios -/

/-- To write a situation shortly: the UE submits this UEAssistanceInformation after it has started to provide these kinds. -/
def assistMsg {l : List Act} (asked : List Act) (known : List Act) (fields : List (String × String)) (numbers : List (String × Nat) := []) (values : List (String × String) := []) : RrcDeed l :=
  siWithValues (siAfterDeeds (upon assistTurn (submitsRrc { name := ueAssistanceInformation, fields := fields, numbers := numbers }) known) asked) values
/-- To write a rich situation: one message that tells all that these tell. -/
def assistJoined {l : List Act} (xs : List (RrcDeed l)) : RrcDeed l :=
  assistMsg (xs.flatMap (·.earlier)) (xs.flatMap (·.known)) (xs.flatMap (·.sent.fields)) (xs.flatMap (·.sent.numbers)) (xs.flatMap (·.values))
/-- For a scenario: what such a situation knows, its cause, the deeds before the message, and the message. -/
def assistSaying (x : RrcDeed []) : List (FiveG.Nas.Saying × Act) := siPlain x.cause x.known (x.earlier ++ [x.deed]) [] x.values

end FiveG.NrRrc
