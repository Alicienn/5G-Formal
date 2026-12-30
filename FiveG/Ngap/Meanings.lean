import FiveG.Ngap.TransferMeanings

/-! That the elements of the radio network layer are used with the meaning that 38.413 9.3.1 to 9.3.6 give them: the facts that their values stand for, the values that a case asks for, their units, the scales of priority, the order of the lists, and what the core passes on as it is. -/
namespace FiveG.Ngap

/-! ## Facts and values -/

def meaningsOf (element : String) : List Meaning := ((meanings ++ transferMeanings).lookup element).getD []
def clausesOf (elements_ : List String) : List Source := (everyElement.filter fun e => elements_.contains e.title).map fun e => ⟨"38.413", e.clause⟩

/-- A message has something written in an element, and a node says whether the fact that this means is so: the node that sends the message, before it, or the one that receives it, of what it takes the message to say.
From: 38.413 9.3.1 -/
structure Meant where
  element : String
  meaning : Meaning
  said : Bool
deriving DecidableEq

def Meaning.key (m : Meaning) (element : String) : String := (if m.ie == "" then element else m.ie) ++ ": " ++ m.fact
/-- The IEs with the name of the meaning, for each place of the element where they can be. -/
def Meaning.found (m : Meaning) (e : ElementSent) : List (List Ie) :=
  ((tableOf e).filter fun r => r.names.contains m.ie && (m.under == "" || r.place.contains m.under || (m.under == "." && r.place.isEmpty))).flatMap fun r => (insideAt r.place e.content).map fun k => k.filter (·.name == m.ie)
/-- The element has what the meaning is about. -/
def Meaning.isIn (m : Meaning) (e : ElementSent) : Bool := match m.written with
  | .whole => true
  | .any => (m.found e).any (!·.isEmpty)
  | .nothing => (m.found e).any (·.isEmpty)
  | .word w => (m.found e).any (·.any fun i => match i.value with | .word v => sameWord v w | _ => false)
  | .number n => (m.found e).any (·.any fun i => i.value == .number n)
  | .bit n one => (m.found e).any (·.any fun i => match i.value.bits? with | some b => b[n - 1]? == some one | none => false)
  | .noBit => (m.found e).any (·.any fun i => match i.value.bits? with | some b => !b.any id | none => false)

/-- What an element, an IE of it or a value stands for is so when it is sent, and the node that receives it takes it for this and for nothing else. For a value that says the contrary, the fact is not so. -/
abbrev valuesMeanWhatTheTextSays : Rule Meant where
  sources := ((elements.filter fun e => (meanings.map (·.1)).contains e.title).map fun e => ⟨"38.413", e.clause⟩) ++ transferMeaningClauses.map (⟨"38.413", ·⟩)
  strength := .must
  actors := ["AMF", "AIOTF", "MB-SMF", "NG-RAN node", "SMF"]
  applies x := x.meaning ∈ meaningsOf x.element
  demands x := x.said = x.meaning.so
  respected := ⟨"DAPS Response Information", { ie := "DAPS Response Indicator", written := .word "DAPS HO not accepted", fact := "the DAPS Handover requested is accepted for the DRB", so := false }, false⟩
  broken := ⟨"Enhanced Coverage Restriction", { ie := "Enhanced Coverage Restriction", written := .word "restricted", fact := "the UE is not allowed to use coverage enhancement" }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- What the node said last of a fact, for the QoS flow, then for the PDU session, then for the UE. -/
def UeView.saidOf (u : UeView) (what detail : String) (session flow : Option Nat) : Option Act :=
  (((u.act what session flow detail).orElse fun _ => u.act what session none detail).orElse fun _ => u.act what none none detail).map (·.2)
/-- Something of this kind was said about the UE. -/
def UeView.speaksOf (u : UeView) (what : String) : Bool := u.told.any (·.2.what == what) || u.sessions.toList.any fun (_, s) => s.told.any (·.2.what == what)
/-- A fact is compared with the message if it was said before it, for `means`, or after it, for `understands`. -/
def valuesMeanWhatTheTextSays.watch : Watch valuesMeanWhatTheTextSays where
  read := observe fun m => match m.anySending with
    | some s => if !m.was.speaksOf "means" then [] else s.message.placed.flatMap fun p => (meaningsOf p.sent.element).filterMap fun f =>
        (m.was.saidOf "means" (f.key p.sent.element) p.session p.flow).bind fun a => if f.isIn p.sent then some ⟨p.sent.element, f, a.yes⟩ else none
    | none => match m.telling "understands" with
      | none => []
      | some (n, a) =>
        let name := (a.ies.head?.map (·.name)).getD ""
        let mine (p : Placed) := (a.session.isNone || p.session == a.session) && (a.flow.isNone || p.flow == a.flow)
        let found := (m.was.last.filter (·.2.target == n)).map fun (_, s) => (s.number, (s.message.placed.filter mine).flatMap fun p =>
          ((meaningsOf p.sent.element).filter fun f => (f.ie == name || (f.ie == "" && p.sent.element == name)) && f.key p.sent.element == a.detail && f.isIn p.sent).map fun f => (⟨p.sent.element, f, a.yes⟩ : Meant))
        (found.foldl (fun b x => if !x.2.isEmpty && b.1 < x.1 then x else b) (0, [])).2

/-- What the text says that an element should be, or how a value should have been chosen.
From: 38.413 9.3.1 -/
def advice : List (String × List Meaning) := [
  ("E-UTRAN Cell Capacity Class Value", whole "there is a linear relation between the cell capacity and the value"),
  ("E-UTRAN Capacity Value", all [whole "it was measured and reported so that the minimum E-UTRAN resource usage of existing services is reserved according to implementation", whole "it was measured on a linear scale"]),
  ("Cause", all ((["Encryption and/or integrity protection algorithms not supported", "Not supported 5QI value", "Slice(s) not supported", "RedCap UE not supported", "eRedCap UE not supported", "2Rx XR UE not supported"].map fun w => if_ "Radio Network Layer Cause" w "the related capability is missing") ++
    (["Cell not available", "Radio resources not available", "Resources not available for the slice(s)", "N26 interface not available", "RSN not available for the UP"].map fun w => if_ "Radio Network Layer Cause" w "the related capability is present, but not enough resources were available for the action requested")))]
def adviceOn (element : String) : List Meaning := (advice.lookup element).getD []

/-- The E-UTRAN Cell Capacity Class Value should be in a linear relation with the cell capacity; the E-UTRAN Capacity Value should be measured on a linear scale, and so that the minimum resource usage of existing services is reserved.
In general, a cause "not supported" says that the related capability is missing, and a cause "not available" that it is present but that resources were insufficient. -/
abbrev valuesAreChosenAsAdvised : Rule Meant where
  sources := [⟨"38.413", "9.3.1.2"⟩, ⟨"38.413", "9.3.1.198"⟩, ⟨"38.413", "9.3.1.199"⟩]
  strength := .should
  actors := ["AMF", "AIOTF", "NG-RAN node", "SMF"]
  applies x := x.meaning ∈ adviceOn x.element
  demands x := x.said = true
  respected := ⟨"E-UTRAN Capacity Value", { ie := "", written := .whole, fact := "it was measured on a linear scale" }, true⟩
  broken := ⟨"E-UTRAN Capacity Value", { ie := "", written := .whole, fact := "it was measured on a linear scale" }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The facts said before the message, that a table gives for what the message has. -/
def meantIn (table : String → List Meaning) (m : Moment) : List Meant := match m.anySending with
  | none => []
  | some s => if !m.was.speaksOf "means" then [] else s.message.placed.flatMap fun p => (table p.sent.element).filterMap fun f =>
      (m.was.saidOf "means" (f.key p.sent.element) p.session p.flow).bind fun a => if f.isIn p.sent then some ⟨p.sent.element, f, a.yes⟩ else none
def valuesAreChosenAsAdvised.watch : Watch valuesAreChosenAsAdvised where read := observe (meantIn adviceOn)

/-- What an element is allowed to be.
From: 38.413 9.3.1 -/
def allowances : List (String × List Meaning) := [
  ("Source to Target Transparent Container", all [whole "it carries the Source NG-RAN Node to Target NG-RAN Node Transparent Container IE", whole "it carries the Source eNB to Target eNB Transparent Container IE of TS 36.413", whole "it carries the Source RNC to Target RNC Transparent Container IE of TS 25.413"]),
  ("Target to Source Transparent Container", all [whole "it carries the Target NG-RAN Node to Source NG-RAN Node Transparent Container IE", whole "it carries the Target eNB to Source eNB Transparent Container IE of TS 36.413", whole "it carries the Target RNC to Source RNC Transparent Container IE of TS 25.413"]),
  ("Target to Source Failure Transparent Container", whole "it carries the Target NG-RAN Node to Source NG-RAN Node Failure Transparent Container IE"),
  ("Emergency Area ID", whole "it consists of several cells"),
  ("Data Forwarding Response E-RAB List", whole "it has the same DL Forwarding UP TNL Information for several E-RABs"),
  ("MDT Configuration-NR", given "Geography Based" "it is used with an NTN deployment"),
  ("Last Visited Cell Information", whole "it contains cell specific information"), ("Last Visited PSCell Information", whole "it contains cell specific information"),
  ("E-UTRAN Capacity Value", whole "it is weighted according to the ratio of the cell capacity class values that are available"),
  ("UE Application Layer Measurement Configuration Information", all [given "NG-RAN CGI" "it is an NR CGI", given "NG-RAN CGI" "it is an E-UTRA CGI"]),
  ("AMF Name", whole "it is a name of the AMF that a human can read"), ("AIOTF Name", whole "it is a name of the AIOTF that a human can read")]
def allowedOf (element : String) : List Meaning := (allowances.lookup element).getD []

/-- What the text leaves open: the containers between two RAN nodes may carry the IE of 38.413, of TS 36.413 or of TS 25.413; an Emergency Area ID may consist of several cells; several E-RABs may have the same address for the forwarding of downlink data; the geographical area of an MDT configuration can be used with an NTN;
what is said of the last visited cells and PSCells may be specific to the cell; the E-UTRAN Capacity Value can be weighted; the cells of the area of a QoE measurement can be NR or E-UTRA cells; the name of an AMF or of an AIOTF can be one that a human reads. -/
abbrev valuesMayBe : Rule Meant where
  sources := [⟨"38.413", "9.3.1.20"⟩, ⟨"38.413", "9.3.1.21"⟩, ⟨"38.413", "9.3.1.48"⟩, ⟨"38.413", "9.3.1.96"⟩, ⟨"38.413", "9.3.1.121"⟩, ⟨"38.413", "9.3.1.169"⟩, ⟨"38.413", "9.3.1.186"⟩, ⟨"38.413", "9.3.1.199"⟩, ⟨"38.413", "9.3.1.224"⟩, ⟨"38.413", "9.3.1.235"⟩, ⟨"38.413", "9.3.3.21"⟩, ⟨"38.413", "9.3.3.76"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node", "SMF"]
  applies x := x.meaning ∈ allowedOf x.element
  demands x := x.said = true
  respected := ⟨"Data Forwarding Response E-RAB List", { ie := "", written := .whole, fact := "it has the same DL Forwarding UP TNL Information for several E-RABs" }, true⟩
  broken := ⟨"Data Forwarding Response E-RAB List", { ie := "", written := .whole, fact := "it has the same DL Forwarding UP TNL Information for several E-RABs" }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesMayBe.watch : Watch valuesMayBe where read := observe (meantIn allowedOf)

/-- A case for which the text fixes the value of an IE.
From: 38.413 9.3.1.45, 38.413 9.3.1.111, 38.413 9.3.1.153 -/
structure FixedValue where
  ie : String
  case : String
  value : IeValue
deriving DecidableEq

def fixedValues : List FixedValue := [⟨"Number of Broadcasts", "the number of broadcasts is not known or not available", .number 0⟩, ⟨"Number of Broadcasts", "the counter of broadcasts has overflowed", .number 65535⟩,
  ⟨"Alternative QoS Parameters Set Notify Index", "it cannot fulfil even the alternative QoS parameters set with the lowest priority", .number 0⟩,
  ⟨"RRC Establishment Cause", "the UE falls back from a re-establishment to an RRC connection establishment", .word "notAvailable"⟩, ⟨"RRC Establishment Cause", "the UE resumes with a cause that maps to no other value", .word "notAvailable"⟩]

/-- The Number of Broadcasts is 0 if valid results are not known or not available, and 65535 if the counter has overflowed. The Alternative QoS Parameters Set Notify Index is 0 when not even the set with the lowest priority can be fulfilled.
The RRC Establishment Cause is "notAvailable" for a re-establishment that falls back to an establishment, and for a resume whose cause maps to no other value. -/
abbrev setsTheValueOfTheCase : Rule FixedValue where
  sources := [⟨"38.413", "9.3.1.45"⟩, ⟨"38.413", "9.3.1.111"⟩, ⟨"38.413", "9.3.1.153"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ f ∈ fixedValues, f.ie = x.ie ∧ f.case = x.case
  demands x := x ∈ fixedValues
  respected := ⟨"Number of Broadcasts", "the counter of broadcasts has overflowed", .number 65535⟩
  broken := ⟨"Number of Broadcasts", "the number of broadcasts is not known or not available", .number 65535⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsTheValueOfTheCase.watch : Watch setsTheValueOfTheCase where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => s.message.placed.flatMap fun p => (fixedValues.filter (·.ie == p.sent.element)).flatMap fun f =>
        match m.was.saidOf "is so" f.case p.session p.flow with | some a => if a.yes then (p.sent.content.filter (·.name == f.ie)).map fun i => { f with value := i.value } else [] | none => []

/-! ## Units -/

/-- How an IE of an element gives an amount: `per` smallest units for each step of its value. `over`: above this many smallest units, the value is the one given with it. For a word such as "hf16" or "s5", the value is the number in it; "half" and "quarter" are parts of a step.
From: 38.413 9.3.1 -/
structure Scale where
  element : String
  ie : String
  unit : String
  per : Nat := 1
  over : Option (Nat × Nat) := none
deriving DecidableEq

def seconds (element : String) (ies : List String) (over : Option (Nat × Nat) := none) : List Scale := ies.map fun ie => { element, ie, unit := "s", over }
def tenths (element : String) (ies : List String) : List Scale := ies.map fun ie => { element, ie, unit := "0.1 s", over := some (40950, 40950) }
def scale (element unit : String) (per : Nat := 1) (ies : List String := [element]) : List Scale := ies.map fun ie => { element, ie, unit, per }
/-- The IEs that give an amount, with their smallest unit here. -/
def amounts : List Scale := [
  scale "Bit Rate" "bit/s", seconds "QoS Flow Level QoS Parameters" ["QoS Monitoring Reporting Frequency"], seconds "Repetition Period" ["Repetition Period"], seconds "Time to Wait" ["Time to Wait"],
  seconds "Recommended Cells for Paging" ["Time Stayed in Cell"] (some (4095, 4095)), seconds "Expected UE Behaviour" ["Time Stayed in Cell"] (some (4095, 4095)), scale "Packet Loss Rate" "0.1 %", scale "Packet Delay Budget" "0.01 ms" 50, scale "Averaging Window" "ms",
  scale "Maximum Data Burst Volume" "byte", scale "Paging DRX" "radio frame", seconds "Expected UE Behaviour" ["Expected HO Interval"], seconds "Expected UE Activity Behaviour" ["Expected Activity Period", "Expected Idle Period"] (some (180, 181)),
  seconds "Last Visited NG-RAN Cell Information" ["Time UE Stayed in Cell"] (some (4095, 4095)), tenths "Last Visited NG-RAN Cell Information" ["Time UE Stayed in Cell Enhanced Granularity"], scale "Traffic Load Reduction Indication" "%",
  scale "Volume Timed Report List" "octet" 1 ["Usage Count UL", "Usage Count DL"], scale "Periodicity" "us", scale "Extended Packet Delay Budget" "0.01 ms", scale "NB-IoT Default Paging DRX" "radio frame",
  scale "NB-IoT Paging eDRX Information" "hyperframe" 1 ["NB-IoT Paging eDRX Cycle"], scale "NB-IoT Paging eDRX Information" "0.01 s" 256 ["NB-IoT Paging Time Window"], scale "NB-IoT Paging DRX" "radio frame", scale "WUS Assistance Information" "%" 1 ["Paging Probability Information"],
  seconds "UE Differentiation Information" ["Periodic Time", "Time of Day Start", "Time of Day End"], scale "E-UTRA Paging eDRX Information" "0.5 hyperframe" 2 ["E-UTRA Paging eDRX Cycle"], scale "E-UTRA Paging eDRX Information" "0.01 s" 128 ["E-UTRA Paging Time Window"],
  scale "MDT Configuration-NR" "minute" 1 ["Logging Duration"], scale "M1 Configuration" "report" 1 ["Report Amount"], scale "M4 Configuration" "report" 1 ["M4 Report Amount"], scale "M5 Configuration" "report" 1 ["M5 Report Amount"], scale "M6 Configuration" "report" 1 ["M6 Report Amount"],
  scale "M7 Configuration" "report" 1 ["M7 Report Amount"], scale "M7 Configuration" "minute" 1 ["M7 Collection Period"], scale "Time Synchronisation Assistance Information" "ns" 1 ["Uu Time Synchronisation Error Budget"], scale "Survival Time" "us",
  scale "NR Paging eDRX Information" "0.25 hyperframe" 4 ["NR Paging eDRX Cycle"], scale "NR Paging eDRX Information" "0.01 s" 128 ["NR Paging Time Window"], tenths "Last Visited PSCell Information" ["Time Stay", "SCG Activation Time"],
  scale "Clock Quality Acceptance Criteria" "ns" 25 ["Clock Accuracy"], scale "Clock Accuracy" "ns" 25 ["Clock Accuracy Value"], scale "Burst Arrival Time Window" "us" 1 ["Burst Arrival Time Window Start", "Burst Arrival Time Window End"],
  scale "TSC Feedback Information" "us" 1 ["Burst Arrival Time Offset"], scale "N6 Jitter Information" "us" 500 ["N6 Jitter Lower Bound", "N6 Jitter Upper Bound"], scale "Available Bitrate Report Threshold List" "bit/s" 1000 ["Reporting Threshold"], scale "Altitude" "m",
  seconds "Extended Connected Time" ["Extended Connected Time"], scale "Paging Policy Differentiation" "byte" 1 ["DL Data Size"],
  scale "NR Paging Long eDRX Information for RRC INACTIVE" "hyperframe" 1 ["NR Paging Long eDRX Cycle for RRC INACTIVE"], scale "NR Paging Long eDRX Information for RRC INACTIVE" "0.01 s" 128 ["NR Paging Time Window for RRC_INACTIVE"],
  scale "Geographical Area" "m" 50 ["Distance Radius"], scale "Inventory Assistance Information" "byte" 1 ["Expected D2R Message Size"], scale "Inventory Assistance Information" "0.1 s" 1 ["Time Interval"],
  scale "Command Assistance Information" "byte" 1 ["Estimate of Expected D2R Message Size"]].flatMap id

/-- What a value stands for on a scale, in its smallest unit. -/
def Scale.worth (s : Scale) (v : IeValue) : Option Int := match v with
  | .word w => let l := w.toList; if l.head? == some '-' then v.int?.map (· * s.per) else match digitsOf l with | some n => some (n * s.per) | none => if w == "hfhalf" then some (s.per / 2 : Nat) else if w == "hfquarter" then some (s.per / 4 : Nat) else none
  | _ => v.int?.map (· * s.per)

/-- A node sends the amount `amount`, in the smallest unit of the scale of the IE, as `value`.
From: 38.413 9.3.1 -/
structure AmountSent where
  element : String
  ie : String
  amount : Int
  value : IeValue
deriving DecidableEq

def scaleOf (x : AmountSent) : Option Scale := amounts.find? fun s => s.element == x.element && s.ie == x.ie
/-- A value that the type of the IE allows gives exactly this amount. -/
def Scale.canGive (s : Scale) (a : Int) : Bool := (tableOf ⟨s.element, []⟩).any fun r => r.name == s.ie && match r.type with
  | .integer ranges => a % s.per == 0 && ranges.any fun (l, h) => decide (l ≤ a / s.per ∧ a / s.per ≤ h)
  | .words l => l.any fun w => s.worth (.word w) == some a
  | _ => false
/-- The value that goes with the amount: the last one if the amount is above the limit, otherwise the one that gives it. -/
def Scale.asks (s : Scale) (a : Int) : Option Int := match s.over with
  | some (limit, last) => if (limit : Int) < a then some (last * s.per : Nat) else if s.canGive a then some a else none
  | none => if s.canGive a then some a else none

/-- The value of an IE gives its amount in the unit of the text. Above the longest time that some of them can say, they have the value kept for this: 4095 s, 4095.0 s, or 181 for an expected period longer than 180 s. The text does not say how an amount between two values is rounded: it is not judged. -/
abbrev givesAmountsInTheirUnit : Rule AmountSent where
  sources := clausesOf (amounts.map (·.element))
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node", "SMF"]
  applies x := ∃ s ∈ scaleOf x, s.asks x.amount ≠ none ∧ s.worth x.value ≠ none
  demands x := ∃ s ∈ scaleOf x, s.worth x.value = s.asks x.amount
  respected := ⟨"Expected UE Activity Behaviour", "Expected Idle Period", 600, .number 181⟩
  broken := ⟨"Packet Delay Budget", "Packet Delay Budget", 1000, .number 10⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Read where the message has one such IE only for this session and flow: `amount` names the IE as the message does. -/
def givesAmountsInTheirUnit.watch : Watch givesAmountsInTheirUnit where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => if !m.was.speaksOf "amount" then [] else
      let found := s.message.placed.flatMap fun p => (amounts.filter (·.element == p.sent.element)).flatMap fun c => ((tableOf p.sent).filter (·.name == c.ie)).flatMap fun r => (insideAt r.place p.sent.content).flatMap fun k => (k.filter (·.name == c.ie)).map fun i =>
        (if (elementNamed c.element).any (·.once) then p.name else c.ie, p.session, p.flow, c, i.value)
      found.filterMap fun (name, session, flow, c, v) => if (found.filter fun x => x.1 == name && x.2.1 == session && x.2.2.1 == flow).length != 1 then none else
        (m.was.saidOf "amount" name session flow).map fun a => ⟨c.element, c.ie, if a.yes then a.numbers.headD 0 else -(a.numbers.headD 0 : Int), v⟩

/-- The two times of day of a UE Differentiation Information, in seconds since 00:00.
From: 38.413 9.3.1.144 -/
structure TimesOfDay where
  start : Nat
  stop : Nat
deriving DecidableEq

/-- The Time of Day End should be bigger than the Time of Day Start. -/
abbrev endsAfterItStarts : Rule TimesOfDay where
  sources := [⟨"38.413", "9.3.1.144"⟩]
  strength := .should
  actors := ["AMF"]
  applies _ := True
  demands x := x.start < x.stop
  respected := ⟨3600, 7200⟩
  broken := ⟨7200, 3600⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsAfterItStarts.watch : Watch endsAfterItStarts where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => s.message.placed.flatMap fun p => if p.sent.element != "UE Differentiation Information" then [] else (insideAt ["Scheduled Communication Time"] p.sent.content).filterMap fun k => match numberIn k "Time of Day Start", numberIn k "Time of Day End" with | some a, some b => some ⟨a, b⟩ | _, _ => none

/-! ## Priorities -/

/-- A node compares two values of an IE that gives a priority. `higher`: it treats the first one as of the higher priority.
From: 38.413 9.3.1.19, 38.413 9.3.1.78, 38.413 9.3.1.84, 38.413 9.3.1.145, 38.413 9.3.1.152, 38.413 9.3.1.224 -/
structure PriorityCompared where
  ie : String
  first : Nat
  second : Nat
  higher : Bool
deriving DecidableEq

/-- The IEs that give a priority. For the Paging Priority, the number is that of the level: 1 for PrioLevel1. -/
def priorities : List String := ["Priority Level", "Paging Priority", "NB-IoT UE Priority", "Alternative QoS Parameters Set Index", "Assistance Information for QoE Measurement", "RAN Paging Priority"]

/-- A lower value is a higher priority, for the Priority Level of the allocation and retention priority and of a QoS flow, the Paging Priority, the NB-IoT UE Priority, the index of an alternative QoS parameters set, the priority of a QoE measurement configuration and the RAN Paging Priority. -/
abbrev lowerValueIsHigherPriority : Rule PriorityCompared where
  sources := [⟨"38.413", "9.3.1.19"⟩, ⟨"38.413", "9.3.1.78"⟩, ⟨"38.413", "9.3.1.84"⟩, ⟨"38.413", "9.3.1.145"⟩, ⟨"38.413", "9.3.1.152"⟩, ⟨"38.413", "9.3.1.224"⟩, ⟨"38.413", "9.3.3.15"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node", "SMF"]
  applies x := x.ie ∈ priorities ∧ x.first ≠ x.second
  demands x := x.higher = decide (x.first < x.second)
  respected := ⟨"Priority Level", 1, 15, true⟩
  broken := ⟨"NB-IoT UE Priority", 255, 0, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerValueIsHigherPriority.watch : Watch lowerValueIsHigherPriority where
  read := observe fun m => match m.telling "prefers" with | some (_, a) => [⟨a.detail, a.numbers.getD 0 0, a.numbers.getD 1 0, a.yes⟩] | none => []

/-! ## The order of lists -/

/-- An item of a list of cells or nodes: whether the UE visited it, and the rank of the visit, 1 for the most recent one; for an item not visited, the rank of the visited one that it is associated with.
From: 38.413 9.3.1.71, 38.413 9.3.1.93, 38.413 9.3.1.101 -/
structure VisitItem where
  visited : Bool
  rank : Nat
deriving DecidableEq

/-- A list of cells or nodes that a node sends, with its name in the message.
From: 38.413 9.3.1.71, 38.413 9.3.1.93, 38.413 9.3.1.95, 38.413 9.3.1.97, 38.413 9.3.1.101 -/
structure VisitList where
  list : String
  items : List VisitItem
deriving DecidableEq

def visitLists : List String := ["Recommended Cells for Paging", "Expected UE Moving Trajectory", "UE History Information", "Last Visited PSCell List", "Recommended RAN Nodes for Paging"]
/-- Each visit is more recent than the next one in the list. -/
def recentFirst : List Nat → Bool
  | a :: b :: l => decide (a < b) && recentFirst (b :: l)
  | _ => true
/-- An item not visited comes after the visited one that it is associated with, if the list has it; `close`: with nothing between them but others associated with the same one. `last`: the visits so far, the latest first. -/
def afterTheirVisit (close : Bool) : List Nat → List VisitItem → Bool
  | _, [] => true
  | seen, i :: l => if i.visited then afterTheirVisit close (i.rank :: seen) l else (if close then seen.head? == some i.rank else seen.contains i.rank) && afterTheirVisit close seen l

/-- In these lists the most recent visit comes first. A cell that was not visited, which the recommended cells and the expected trajectory can have, comes immediately after the visited cell that it is associated with; an NG-RAN node that was not visited comes after the one that it is associated with. The two histories only have what the UE visited. -/
abbrev listsRecentVisitsFirst : Rule VisitList where
  sources := [⟨"38.413", "9.3.1.71"⟩, ⟨"38.413", "9.3.1.93"⟩, ⟨"38.413", "9.3.1.95"⟩, ⟨"38.413", "9.3.1.97"⟩, ⟨"38.413", "9.3.1.101"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.list ∈ visitLists
  demands x := recentFirst ((x.items.filter (·.visited)).map (·.rank)) = true ∧ afterTheirVisit (x.list ≠ "Recommended RAN Nodes for Paging") [] (x.items.filter fun i => i.visited || x.items.contains ⟨true, i.rank⟩) = true ∧
    (x.list = "UE History Information" ∨ x.list = "Last Visited PSCell List" → ∀ i ∈ x.items, i.visited = true)
  respected := ⟨"Recommended Cells for Paging", [⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 2⟩]⟩
  broken := ⟨"Recommended Cells for Paging", [⟨true, 1⟩, ⟨true, 2⟩, ⟨false, 1⟩]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitItems : List Nat → List VisitItem
  | v :: n :: l => ⟨v == 1, n⟩ :: visitItems l
  | _ => []
/-- The number of items of the lists with this name, one for each list. -/
def listLengths (name : String) (p : Placed) : List Nat := if p.name == name then [((p.sent.content.head?.map (·.parts.length)).getD 0)] else ((tableOf p.sent).filter fun r => r.name == name && r.copies.isSome).flatMap fun r => (insideAt r.place p.sent.content).flatMap fun k => (k.filter (·.name == name)).map (·.parts.length)
/-- Read when the message has one list with this name, with as many items as the act describes. -/
def listsRecentVisitsFirst.watch : Watch listsRecentVisitsFirst where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => if !m.was.speaksOf "visited" then [] else each visitLists fun list => (m.was.act "visited" none none list).bind fun (_, a) =>
        let items := visitItems a.numbers; if s.message.placed.flatMap (listLengths list) == [items.length] then some ⟨list, items⟩ else none

mutual
/-- The first IE with this name, anywhere in these. -/
def Ie.within (name : String) : Ie → Option Ie | .mk n v p => if n == name then some (.mk n v p) else firstWithin name p
def firstWithin (name : String) : List Ie → Option Ie | [] => none | i :: l => (i.within name).orElse fun _ => firstWithin name l
end

/-- An item of a list of cells to which the UE may go: whether the UE visited the cell, and whether the item says how long it stayed there.
From: 38.413 9.3.1.71, 38.413 9.3.1.93 -/
structure CellOfList where
  list : String
  visited : Bool
  timeStayed : Bool
deriving DecidableEq

/-- The Time Stayed in Cell IE is included for the cells that the UE visited, and not for the others. -/
abbrev timeStayedOfVisitedCells : Rule CellOfList where
  sources := [⟨"38.413", "9.3.1.71"⟩, ⟨"38.413", "9.3.1.93"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.list = "Recommended Cells for Paging" ∨ x.list = "Expected UE Moving Trajectory"
  demands x := x.timeStayed = x.visited
  respected := ⟨"Expected UE Moving Trajectory", true, true⟩
  broken := ⟨"Recommended Cells for Paging", false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Read when the message has the list, with as many items as the act `visited` describes. -/
def timeStayedOfVisitedCells.watch : Watch timeStayedOfVisitedCells where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => if !m.was.speaksOf "visited" then [] else [("Recommended Cells for Paging", "Recommended Cell List"), ("Expected UE Moving Trajectory", "Expected UE Moving Trajectory")].flatMap fun (list, name) =>
        match m.was.act "visited" none none list, firstWithin name s.message.ies with
        | some (_, a), some i => let visits := visitItems a.numbers; let cells := itemsIn [i] name
          if visits.length != cells.length then [] else (visits.zip cells).map fun (v, c) => ⟨list, v.visited, has c "Time Stayed in Cell"⟩
        | _, _ => []

/-! ## Identifiers of nodes and of their cells -/

/-- An NG-RAN node ID or eNB ID that a message has, and the identity of a cell that this node serves, as bits.
From: 38.413 9.3.1.6, 38.413 9.3.1.7, 38.413 9.3.1.8, 38.413 9.3.1.9, 38.413 9.3.1.25, 38.413 9.3.1.165 -/
structure NodeOfCell where
  id : String
  node : List Bool
  cell : List Bool
deriving DecidableEq

def nodeIds : List String := ["gNB ID", "Macro ng-eNB ID", "Short Macro ng-eNB ID", "Long Macro ng-eNB ID", "Macro eNB ID", "Home eNB ID", "Short Macro eNB ID", "Long Macro eNB ID"]

/-- The ID of a gNB, of an ng-eNB or of an eNB is the leftmost bits of the NR Cell Identity, or of the E-UTRA Cell Identity, of each cell that this node serves: as many as the ID has. A Home eNB ID is the whole of it. -/
abbrev nodeIdStartsItsCells : Rule NodeOfCell where
  sources := [⟨"38.413", "9.3.1.6"⟩, ⟨"38.413", "9.3.1.7"⟩, ⟨"38.413", "9.3.1.8"⟩, ⟨"38.413", "9.3.1.9"⟩, ⟨"38.413", "9.3.1.25"⟩, ⟨"38.413", "9.3.1.165"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := x.id ∈ nodeIds
  demands x := x.cell.take x.node.length = x.node ∧ (x.id = "Home eNB ID" → x.cell = x.node)
  respected := ⟨"gNB ID", [true, false], [true, false, true]⟩
  broken := ⟨"Macro ng-eNB ID", [true, false], [true, true, true]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Read when the message has the ID of `servesCells`, with the same bits. -/
def nodeIdStartsItsCells.watch : Watch nodeIdStartsItsCells where
  read := observe fun m => match m.anySending, m.was.act "serves cells" with
    | some s, some (_, a) => (match a.ies with
      | id :: cells => (match id.value.bits? with
        | none => []
        | some b => if s.message.placed.any fun p => (tableOf p.sent).any fun r => r.name == id.name && (insideAt r.place p.sent.content).any (·.any fun i => i.name == id.name && i.value.bits? == some b)
          then each cells fun c => c.value.bits?.map fun v => ⟨id.name, b, v⟩ else [])
      | [] => [])
    | _, _ => []

/-! ## What is passed on -/

/-- A node received an IE and sends it on.
From: 38.413 9.3.1 -/
structure PassedOn where
  ie : String
  received : Ie
  sent : Ie
deriving DecidableEq

/-- An IE that a node passes on: its name, the messages that bring it and the message that takes it further.
From: 38.413 9.3.1 -/
structure Relay where
  ie : String
  from_ : List String
  onward : String
deriving DecidableEq

def passages : List Relay := [⟨"Source to Target Transparent Container", [handoverRequired], handoverRequest⟩, ⟨"Target to Source Transparent Container", [handoverAcknowledge], handoverCommand⟩, ⟨"Target to Source Failure Transparent Container", [handoverFailure], preparationFailure⟩,
  ⟨"RAN Status Transfer Transparent Container", [uplinkStatus], downlinkStatus⟩, ⟨"Early Status Transfer Transparent Container", [uplinkEarlyStatus], downlinkEarlyStatus⟩, ⟨"Recommended Cells for Paging", [releaseComplete, suspendRequest], "PAGING"⟩,
  ⟨"Configured NSSAI", [rerouteNas], initialUe⟩, ⟨"Rejected NSSAI in PLMN", [rerouteNas], initialUe⟩, ⟨"Rejected NSSAI in TA", [rerouteNas], initialUe⟩]

/-- The core network passes on, as they are, the containers between the source and the target RAN node, which the one produces and the other receives, and the recommended cells for paging: these IEs are transparent to it.
The NG-RAN node passes on in the same way, from the REROUTE NAS REQUEST to the INITIAL UE MESSAGE, the NSSAIs that the source AMF gives to the target AMF. -/
abbrev passesTransparentIes : Rule PassedOn where
  sources := (["9.3.1.20", "9.3.1.21", "9.3.1.29", "9.3.1.30", "9.3.1.71", "9.3.1.108", "9.3.1.186", "9.3.1.187", "9.3.1.190", "9.3.3.27"]).map fun c => ⟨"38.413", c⟩
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := ∃ p ∈ passages, p.ie = x.ie
  demands x := x.sent = x.received
  respected := ⟨"RAN Status Transfer Transparent Container", raw "RAN Status Transfer Transparent Container" [1], raw "RAN Status Transfer Transparent Container" [1]⟩
  broken := ⟨"Source to Target Transparent Container", raw "Source to Target Transparent Container" [1], raw "Source to Target Transparent Container" [2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The last message that brought the IE to this node; for a handover within 5GS, where both sides use NGAP. -/
def passesTransparentIes.watch : Watch passesTransparentIes where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => each (passages.filter (·.onward == s.message.name)) fun p =>
        let before := (p.from_.filterMap m.was.sent).filter (·.target == s.source)
        match before.foldl (fun b x => match b with | some y => if y.number < x.number then some x else b | none => some x) none, firstWithin p.ie s.message.ies with
        | some r, some i => (firstWithin p.ie r.message.ies).map fun j => ⟨p.ie, j, i⟩
        | _, _ => none

/-- The UE Security Capabilities that a node has received for the UE, and those that it sends or stores.
From: 38.413 9.3.1.86 -/
structure CapabilitiesKept where
  received : Ie
  kept : Ie
deriving DecidableEq

/-- The UE Security Capabilities are neither modified nor truncated: the AMF forwards to the NG-RAN nodes those of the NAS signalling, and an NG-RAN node stores and sends the complete bitmaps. -/
abbrev keepsSecurityCapabilitiesWhole : Rule CapabilitiesKept where
  sources := [⟨"38.413", "9.3.1.86"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies _ := True
  demands x := x.kept = x.received
  respected := ⟨raw "NR Encryption Algorithms" [224, 0], raw "NR Encryption Algorithms" [224, 0]⟩
  broken := ⟨raw "NR Encryption Algorithms" [224, 0], raw "NR Encryption Algorithms" [192, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityCapabilities : String := "UE Security Capabilities"
/-- For the AMF, those that it says it received in NAS signalling, compared with what it sends. For an NG-RAN node, the last ones that a message brought to it, compared with what it sends and with what it says that it holds. -/
def keepsSecurityCapabilitiesWhole.watch : Watch keepsSecurityCapabilitiesWhole where
  read := observe fun m =>
    let brought (n : String) : List Ie := (((m.was.last.filter (·.2.target == n)).filterMap fun (_, s) => (get s.message.ies securityCapabilities).map (s.number, ·)).foldl (fun b x => match b with | some y => if y.1 < x.1 then some x else b | none => some x) none).toList.map (·.2)
    match m.said with
    | .message source _ x => (match get x.ies securityCapabilities with
      | none => []
      | some i => if (m.node source).kind == "AMF" then ((m.was.act "NAS security securityCapabilities").bind (·.2.ies.head?)).toList.map (⟨·, i⟩) else (brought source).map (⟨·, i⟩))
    | .act n a => if a.what != "holds" || !a.yes || !(m.node n).isRan then [] else (match a.ies.head? with | some i => if i.name == securityCapabilities then (brought n).map (⟨·, i⟩) else [] | none => [])

/-- A node that has an IE: its kind, and whether it interprets its content.
From: 38.413 9.3.1.262, 38.413 9.3.2.4, 38.413 9.3.3.4, 38.413 9.3.3.14, 38.413 9.3.4, 38.413 9.3.5, 38.413 9.3.6 -/
structure ContentRead where
  kind : String
  ie : String
  interpreted : Bool
deriving DecidableEq

/-- The IEs whose content a node of this kind keeps to as a whole, with the clause that says so. -/
def opaqueContents : List (String × String × String) :=
  [("NG-RAN node", "Associated Session ID", "9.3.1.262"), ("NG-RAN node", "NAS-PDU", "9.3.3.4"), ("AMF", "NRPPa-PDU", "9.3.3.14")] ++
    (smfTables ++ mbSmfTables ++ aiotfTables).map fun t => ("AMF", t.title, t.clause)

/-- A gNB does not interpret the content of the Associated Session ID IE: it only compares it, as a whole, with that of other MBS sessions. The text says it of the gNB, not of the ng-eNB.
The NG-RAN node transfers a NAS-PDU without interpreting it, and the AMF an NRPPa-PDU. The transfers between the NG-RAN node and the SMF, the MB-SMF or the AIOTF are transparent to the AMF; for those of the AIOTF the text says so in indirect communication, which is the only one where the AMF has them. -/
abbrev interpretsNoOpaqueContent : Rule ContentRead where
  sources := opaqueContents.map fun (_, _, c) => ⟨"38.413", c⟩
  strength := .must
  actors := ["AMF", "NG-RAN node"]
  applies x := opaqueContents.any fun (k, ie, _) => k == x.kind && ie == x.ie
  demands x := x.interpreted = false
  respected := ⟨"NG-RAN node", "Associated Session ID", false⟩
  broken := ⟨"AMF", "PDU Session Resource Setup Request Transfer", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interpretsNoOpaqueContent.watch : Watch interpretsNoOpaqueContent where
  read := observe fun m => match m.telling "interprets the content" with | some (n, a) => [⟨(m.node n).kind, a.detail, a.yes⟩] | none => []

/-- The radio network layer is not meant to interpret a transport layer address: it should leave this to the transport layer. -/
abbrev leavesAddressesToTransportLayer : Rule ContentRead where
  sources := [⟨"38.413", "9.3.2.4"⟩]
  strength := .should
  actors := ["AMF", "NG-RAN node"]
  applies x := x.ie = "Transport Layer Address"
  demands x := x.interpreted = false
  respected := ⟨"NG-RAN node", "Transport Layer Address", false⟩
  broken := ⟨"AMF", "Transport Layer Address", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Only what is said of a transport layer address. -/
def leavesAddressesToTransportLayer.watch : Watch leavesAddressesToTransportLayer where
  read := observe fun m => match m.telling "interprets the content" with | some (n, a) => if a.detail == "Transport Layer Address" then [⟨(m.node n).kind, a.detail, a.yes⟩] else [] | none => []

end FiveG.Ngap
