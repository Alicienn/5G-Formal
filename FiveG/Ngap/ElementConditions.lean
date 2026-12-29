import FiveG.Ngap.Elements

/-! When an IE of an element of the radio network layer is there, and when its receiver ignores it (38.413 9.3.1): the conditions of presence C, and what the semantics descriptions say of the presence of an IE and of its use. -/
namespace FiveG.Ngap

/-- What the presence, or the use, of an IE of an element depends on.
`value`: the IE with this name in the same place has one of these values; `bit`: this bit of it is set, the first one being 1; `beside`: it is there; `within`: there is something at this path in the element; `around`: the message has an IE with this name; `inMessages`: it is in one of these messages; `inIe`: it is somewhere in an IE with this name.
`gbr`: the QoS flow is a GBR QoS flow; `so`: this is said to be so, one of the `facts`; `both`, `either`, `not`: of others; `always`.
From: 38.413 9.3.1
Differs: FiveG.Ngap.Condition, which is about a message and the IEs at its paths, not about the place of an IE in an element, its bits or its QoS flow -/
inductive Given where
  | value (name : String) (values : List String)
  | bit (name : String) (n : Nat)
  | beside (name : String)
  | within (path : List String)
  | around (name : String)
  | inMessages (names : List String)
  | inIe (name : String)
  | gbr
  | so (fact : String)
  | both (a b : Given)
  | either (a b : Given)
  | not (a : Given)
  | always
deriving DecidableEq

/-- Whether it holds, if it is known, for an IE that is in the place `near` of this element. -/
def Given.holds (u : UeView) (s : SentMessage) (p : Placed) (near : List Ie) : Given → Option Bool
  | .value n l => match get near n with | none => some false | some i => i.word?.map fun w => l.any (sameWord w)
  | .bit n k => match get near n with | none => some false | some i => i.value.bits?.map fun b => b.getD (k - 1) false
  | .beside n => some (has near n)
  | .within path => some ((insideAt path.dropLast p.sent.content).any (has · (path.getLastD "")))
  | .around n => some (has s.message.ies n)
  | .inMessages l => some (l.contains s.message.name)
  | .inIe n => some (p.outer.contains n)
  | .gbr => ((u.act "is a GBR QoS flow" p.session p.flow).map (·.2.yes)).orElse fun _ => some (has p.sent.content "GBR QoS Flow Information")
  | .so f => ((u.act "is so" p.session p.flow f).orElse fun _ => u.act "is so" none none f).map (·.2.yes)
  | .both a b => match a.holds u s p near, b.holds u s p near with | some true, some true => some true | some false, _ | _, some false => some false | _, _ => none
  | .either a b => match a.holds u s p near, b.holds u s p near with | some false, some false => some false | some true, _ | _, some true => some true | _, _ => none
  | .not a => (a.holds u s p near).map (!·)
  | .always => some true

/-! ## When an IE is there -/

/-- What the text makes of the condition: the IE is there when it holds and not otherwise; it is there when it holds; it is there only when it holds.
From: 38.413 9.1, 38.413 9.3.1 -/
inductive Tie where
  | exactly
  | whenever
  | onlyIf
deriving DecidableEq

/-- An IE of an element whose presence depends on something.
From: 38.413 9.3.1 -/
structure PresenceCase where
  element : String
  place : List String
  ie : String
  given : Given
  tie : Tie
deriving DecidableEq

def flowQos : String := "QoS Flow Level QoS Parameters"
def dynamic : List String := ["Dynamic 5QI", "Dynamic 5QI Descriptor"]
def alternativeSets : List String := ["GBR QoS Flow Information", "Alternative QoS Parameters Set List"]
def pduSet (direction ie : String) : Given := .within ["PDU Set QoS Parameters", direction ++ " PDU Set QoS Information", ie]
def qmc : String := "UE Application Layer Measurement Configuration Information"
def firstQoe : Given := .so "the QoE measurement is configured for the first time"
def handoverQoe : Given := .so "the message is for an NG-based handover"
def signallingQoe : Given := .both handoverQoe (.so "the QoE measurement is signalling-based")
def sourceNodeContainer : String := "Source NG-RAN Node to Target NG-RAN Node Transparent Container"

/-- The requests that can have the Redundant PDU Session Information IE. -/
def pairRequests : List String := [setup.request, contextSetup.request, handoverRequest]
/-- What stands for the bits of the MDT Location Information that have no meaning yet. -/
def reservedLocationBits : String := "MDT Location Information, bits 2 to 8"

def presenceCases : List PresenceCase := [
  -- 9.3.1.3
  ⟨"Criticality Diagnostics", [], "Procedure Code", .inMessages ["ERROR INDICATION"], .onlyIf⟩, ⟨"Criticality Diagnostics", [], "Triggering Message", .inMessages ["ERROR INDICATION"], .onlyIf⟩,
  -- 9.3.1.10
  ⟨"GBR QoS Flow Information", ["Monitoring Request on Available Bitrate"], "DL Available Bitrate Report Thresholds", .value "Monitoring Request" ["dl", "both"], .exactly⟩,
  ⟨"GBR QoS Flow Information", ["Monitoring Request on Available Bitrate"], "UL Available Bitrate Report Thresholds", .value "Monitoring Request" ["ul", "both"], .exactly⟩,
  -- 9.3.1.12, 9.3.1.18, 9.3.1.151
  ⟨flowQos, [], "GBR QoS Flow Information", .gbr, .whenever⟩,
  ⟨flowQos, dynamic, "Delay Critical", .within ["GBR QoS Flow Information"], .exactly⟩, ⟨flowQos, dynamic, "Averaging Window", .within ["GBR QoS Flow Information"], .exactly⟩,
  ⟨flowQos, dynamic, "Maximum Data Burst Volume", .value "Delay Critical" ["delay critical"], .whenever⟩,
  ⟨flowQos, alternativeSets, "PDU Set Delay Budget Downlink", pduSet "DL" "PDU Set Packet Delay Budget", .whenever⟩, ⟨flowQos, alternativeSets, "PDU Set Delay Budget Uplink", pduSet "UL" "PDU Set Packet Delay Budget", .whenever⟩,
  ⟨flowQos, alternativeSets, "PDU Set Error Rate Downlink", pduSet "DL" "PDU Set Error Rate", .whenever⟩, ⟨flowQos, alternativeSets, "PDU Set Error Rate Uplink", pduSet "UL" "PDU Set Error Rate", .whenever⟩,
  -- 9.3.1.25, 9.3.1.124
  ⟨"Target ID", ["Target RNC-ID"], "Extended RNC-ID", .so "the RNC identity is larger than 4095", .exactly⟩,
  -- 9.3.1.27
  ⟨"Security Indication", [], "Maximum Integrity Protected Data Rate Uplink", .value "Integrity Protection Indication" ["required", "preferred"], .exactly⟩,
  -- 9.3.1.29
  ⟨sourceNodeContainer, [], "PDU Session Resource Information List", .not (.so "the handover is an inter-system handover to 5G"), .onlyIf⟩, ⟨sourceNodeContainer, [], "E-RAB Information List", .so "the handover is an inter-system handover to 5G", .onlyIf⟩,
  ⟨sourceNodeContainer, ["MBS Active Session Information Source to Target List"], "MBS Service Area", .so "the MBS Service Area is available in the source NG-RAN node", .whenever⟩,
  ⟨sourceNodeContainer, [], "Time Based Handover Information", .so "the handover is in an NTN", .onlyIf⟩,
  -- 9.3.1.65
  ⟨"Location Reporting Request Type", [], "Location Reporting Reference ID to be Cancelled", .value "Event Type" ["stop UE presence in the area of interest"], .exactly⟩,
  -- 9.3.1.169
  ⟨"MDT Configuration-NR", ["Immediate MDT"], "M1 Configuration", .bit "Measurements to Activate" 1, .exactly⟩, ⟨"MDT Configuration-NR", ["Immediate MDT"], "M4 Configuration", .bit "Measurements to Activate" 3, .exactly⟩,
  ⟨"MDT Configuration-NR", ["Immediate MDT"], "M5 Configuration", .bit "Measurements to Activate" 4, .exactly⟩, ⟨"MDT Configuration-NR", ["Immediate MDT"], "M6 Configuration", .bit "Measurements to Activate" 5, .exactly⟩,
  ⟨"MDT Configuration-NR", ["Immediate MDT"], "M7 Configuration", .bit "Measurements to Activate" 6, .exactly⟩,
  -- 9.3.1.171
  ⟨"M1 Configuration", [], "M1 Threshold Event A2", .value "M1 Reporting Trigger" ["A2event-triggered", "A2event-triggered periodic"], .exactly⟩, ⟨"M1 Configuration", [], "M1 Periodic Reporting", .value "M1 Reporting Trigger" ["periodic", "A2event-triggered periodic"], .exactly⟩,
  ⟨"M1 Configuration", [], "Beam Measurements Report Configuration", .value "Include Beam Measurements Indication" ["true"], .exactly⟩,
  -- 9.3.1.177, 9.3.1.178
  ⟨"Bluetooth Measurement Configuration", [], "Bluetooth Measurement Configuration Name List", .value "Bluetooth Measurement Configuration" ["Setup"], .whenever⟩, ⟨"WLAN Measurement Configuration", [], "WLAN Measurement Configuration Name List", .value "WLAN Measurement Configuration" ["Setup"], .whenever⟩,
  -- 9.3.1.220
  ⟨"Time Synchronisation Assistance Information", [], "Uu Time Synchronisation Error Budget", .value "Time Distribution Indication" ["enabled"], .exactly⟩,
  -- 9.3.1.224
  ⟨qmc, [], "Container for Application Layer Measurement Configuration", firstQoe, .whenever⟩, ⟨qmc, [], "Container for Application Layer Measurement Configuration", signallingQoe, .whenever⟩,
  ⟨qmc, [], "Measurement Configuration Application Layer ID", handoverQoe, .onlyIf⟩, ⟨qmc, [], "QoE Measurement Status", handoverQoe, .onlyIf⟩, ⟨qmc, [], "Available RAN Visible QoE Metrics", .either firstQoe signallingQoe, .onlyIf⟩,
  -- 9.3.1.235
  ⟨"Last Visited PSCell Information", [], "PSCell ID", .so "SCG resources are configured for the UE", .exactly⟩,
  -- 9.3.1.237
  ⟨"Reporting System", [], "No Reporting", .inIe "Inter-system Resource Status Reply", .onlyIf⟩,
  -- 9.3.1.258
  ⟨"TSC Feedback Information", [], "Adjusted Periodicity", .not (.so "the RAN feedback is reactive"), .onlyIf⟩]

/-- An IE of an element, in one place of a message: whether what its presence depends on holds, and whether it is there.
From: 38.413 9.3.1 -/
structure Presence where
  element : String
  place : List String
  ie : String
  given : Given
  holds : Bool
  present : Bool
deriving DecidableEq

def PresenceCase.covers (c : PresenceCase) (x : Presence) : Bool := c.element == x.element && c.place == x.place && c.ie == x.ie && c.given == x.given

/-- An IE with a condition of presence is there when the condition holds, and only then: that is what C says. The semantics descriptions tie others in the same way, or in one direction only: an IE that is to be there in some case, or one that applies only in some case. -/
abbrev presentOnItsCondition : Rule Presence where
  sources := (["9.3.1.3", "9.3.1.10", "9.3.1.12", "9.3.1.18", "9.3.1.25", "9.3.1.27", "9.3.1.29", "9.3.1.65", "9.3.1.83", "9.3.1.123", "9.3.1.124", "9.3.1.151", "9.3.1.169", "9.3.1.171", "9.3.1.177", "9.3.1.178", "9.3.1.220", "9.3.1.224", "9.3.1.235", "9.3.1.237", "9.3.1.258", "10.3.3"]).map fun c => ⟨"38.413", c⟩
  strength := .must
  actors := ["AMF", "NG-RAN node", "SMF"]
  applies x := ∃ c ∈ presenceCases, c.covers x = true ∧ (c.tie = .exactly ∨ x.holds = decide (c.tie = .whenever))
  demands x := x.present = x.holds
  respected := ⟨"Security Indication", [], "Maximum Integrity Protected Data Rate Uplink", .value "Integrity Protection Indication" ["required", "preferred"], true, true⟩
  broken := ⟨"Time Synchronisation Assistance Information", [], "Uu Time Synchronisation Error Budget", .value "Time Distribution Indication" ["enabled"], false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Each place of the message where one of these IEs can be, if it is known whether its condition holds. -/
def presencesOf (cases : List PresenceCase) (m : Moment) : List Presence := match m.anySending with
  | none => []
  | some s => s.message.placed.flatMap fun p => (cases.filter (·.element == p.sent.element)).flatMap fun c => (insideAt c.place p.sent.content).filterMap fun k => (c.given.holds m.was s p k).map fun b => ⟨c.element, c.place, c.ie, c.given, b, has k c.ie⟩
def presentOnItsCondition.watch : Watch presentOnItsCondition where read := observe (presencesOf presenceCases)

/-- What the text allows in some case, and has ignored in the others: see `ignoredCases`. -/
def permittedParts : List PresenceCase := [
  ⟨flowQos, [], "Reflective QoS Attribute", .not .gbr, .whenever⟩, ⟨flowQos, [], "Additional QoS Flow Information", .not .gbr, .whenever⟩,
  ⟨flowQos, dynamic, "CN Packet Delay Budget Downlink", .gbr, .whenever⟩, ⟨flowQos, dynamic, "CN Packet Delay Budget Uplink", .gbr, .whenever⟩,
  ⟨flowQos, ["Non-dynamic 5QI", "Non Dynamic 5QI Descriptor"], "CN Packet Delay Budget Downlink", .gbr, .whenever⟩, ⟨flowQos, ["Non-dynamic 5QI", "Non Dynamic 5QI Descriptor"], "CN Packet Delay Budget Uplink", .gbr, .whenever⟩,
  ⟨"CN Assisted RAN Parameters Tuning", [], "Expected UE Behaviour", .not (.around "Core Network Assistance Information for RRC INACTIVE"), .whenever⟩,
  ⟨"Redundant PDU Session Information", [], "PDU Session Pair ID", .inMessages pairRequests, .whenever⟩,
  ⟨flowQos, alternativeSets, "Maximum Data Burst Volume", .within (dynamic ++ ["Delay Critical"]), .whenever⟩]

/-- Some IEs may be there in the case that the text names: for a Non-GBR QoS flow, the Reflective QoS Attribute and the Additional QoS Flow Information; for a GBR one, the CN Packet Delay Budgets; the Expected UE Behaviour of the parameters tuning when the message does not have the Core Network Assistance Information for RRC INACTIVE;
the PDU Session Pair ID in a request; the Maximum Data Burst Volume of an alternative set, for a delay critical flow. -/
abbrev mayBePresent : Rule Presence where
  sources := (["9.3.1.12", "9.3.1.18", "9.3.1.28", "9.3.1.119", "9.3.1.136", "9.3.1.151"]).map fun c => ⟨"38.413", c⟩
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.holds = true ∧ ∃ c ∈ permittedParts, c.covers x = true
  demands x := x.present = true
  respected := ⟨flowQos, [], "Reflective QoS Attribute", .not .gbr, true, true⟩
  broken := ⟨flowQos, [], "Reflective QoS Attribute", .not .gbr, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBePresent.watch : Watch mayBePresent where read := observe (presencesOf permittedParts)

/-! ## What the receiver ignores -/

/-- An IE of an element that its receiver ignores when something holds.
From: 38.413 9.3.1 -/
structure IgnoredCase where
  element : String
  place : List String
  ie : String
  given : Given
deriving DecidableEq

def nrLocation : List String := ["NR user location information"]
def forGbr : String := "the sidelink QoS flows are GBR QoS flows"
def forGroupcast : String := "the sidelink QoS flows are for groupcast"
/-- The elements with the QoS parameters of sidelink flows: the element, its list of flows, the bit rates and the range of a flow, and the aggregate bit rate. -/
def sidelinkQos : List (String × String × String × String × String) := [("PC5 QoS Parameters", "PC5 QoS Flow List", "PC5 Flow Bit Rates", "Range", "PC5 Link Aggregate Bit Rates"),
  ("5G ProSe PC5 QoS Parameters", "5G ProSe PC5 QoS Flow List", "5G ProSe PC5 Flow Bit Rates", "Range", "5G ProSe PC5 Link Aggregate Bit Rates"),
  ("A2X PC5 QoS Parameters", "A2X PC5 QoS Flow List", "A2X PC5 Flow Bit Rates", "A2X Range", "A2X PC5 Link Aggregate Bit Rates"),
  ("RSPP Transport QoS Parameters", "RSPP Transport QoS Flow List", "RSPP Transport Bit Rates", "Range", "RSPP Transport Link Aggregate Bit Rates")]
def notCritical : Given := .not (.within (dynamic ++ ["Delay Critical"]))

def ignoredCases : List IgnoredCase := [
  -- 9.3.1.12, 9.3.1.18, 9.3.1.28, 9.3.1.82, 9.3.1.83
  ⟨flowQos, [], "GBR QoS Flow Information", .not .gbr⟩, ⟨flowQos, [], "Reflective QoS Attribute", .gbr⟩, ⟨flowQos, [], "Additional QoS Flow Information", .gbr⟩,
  ⟨"Dynamic 5QI Descriptor", [], "Packet Delay Budget", .beside "Extended Packet Delay Budget"⟩, ⟨"Dynamic 5QI Descriptor", [], "Maximum Data Burst Volume", .not (.value "Delay Critical" ["delay critical"])⟩,
  ⟨flowQos, dynamic, "CN Packet Delay Budget Downlink", .not .gbr⟩, ⟨flowQos, dynamic, "CN Packet Delay Budget Uplink", .not .gbr⟩,
  ⟨flowQos, ["Non-dynamic 5QI", "Non Dynamic 5QI Descriptor"], "CN Packet Delay Budget Downlink", .not .gbr⟩, ⟨flowQos, ["Non-dynamic 5QI", "Non Dynamic 5QI Descriptor"], "CN Packet Delay Budget Uplink", .not .gbr⟩,
  ⟨flowQos, ["Non-dynamic 5QI", "Non Dynamic 5QI Descriptor"], "Averaging Window", .not .gbr⟩,
  -- 9.3.1.151
  ⟨flowQos, alternativeSets, "Maximum Data Burst Volume", notCritical⟩,
  ⟨flowQos, alternativeSets, "PDU Set Delay Budget Downlink", .not (pduSet "DL" "PDU Set Packet Delay Budget")⟩, ⟨flowQos, alternativeSets, "PDU Set Delay Budget Uplink", .not (pduSet "UL" "PDU Set Packet Delay Budget")⟩,
  ⟨flowQos, alternativeSets, "PDU Set Error Rate Downlink", .not (pduSet "DL" "PDU Set Error Rate")⟩, ⟨flowQos, alternativeSets, "PDU Set Error Rate Uplink", .not (pduSet "UL" "PDU Set Error Rate")⟩,
  -- 9.3.1.14, 9.3.1.15, 9.3.1.16, 9.3.1.25
  ⟨"Trace Activation", [], "Trace Collection Entity IP Address", .beside "Trace Collection Entity URI"⟩, ⟨"Core Network Assistance Information for RRC INACTIVE", [], "Extended UE Identity Index Value", .beside "Further Extended UE Identity Index Value"⟩,
  ⟨"User Location Information", nrLocation, "TAI", .beside "NR NTN TAI Information"⟩, ⟨"Target ID", ["Target RNC-ID"], "RNC-ID", .beside "Extended RNC-ID"⟩,
  -- 9.3.1.85, 9.3.1.119, 9.3.1.136
  ⟨"Mobility Restriction List", ["RAT Restrictions"], "RAT Restriction Information", .beside "Extended RAT Restriction Information"⟩, ⟨"CN Assisted RAN Parameters Tuning", [], "Expected UE Behaviour", .around "Core Network Assistance Information for RRC INACTIVE"⟩,
  ⟨"Redundant PDU Session Information", [], "PDU Session Pair ID", .not (.inMessages pairRequests)⟩,
  -- 9.3.1.169, 9.3.1.171, 9.3.1.176, 9.3.1.181, 9.3.1.269
  ⟨"MDT Configuration-NR", [], "PNI-NPN Area Scope of MDT", .beside "PLMN wide"⟩, ⟨"M1 Configuration", ["M1 Periodic Reporting"], "Report Interval", .beside "Extended Report Interval"⟩,
  ⟨"MDT Location Information", [], reservedLocationBits, .always⟩, ⟨"NR Frequency Info", [], "NR Frequency Band List", .always⟩,
  ⟨"Ranging and Sidelink Positioning Service Information", [], "RSPP Transport QoS Parameters", .not (.value "Ranging and Sidelink Positioning Authorized" ["authorized"])⟩] ++
  -- 9.3.1.150, 9.3.1.234, 9.3.1.249, 9.3.1.270
  sidelinkQos.flatMap fun (e, flows, rates, range, aggregate) => [⟨e, [flows], rates, .not (.so forGbr)⟩, ⟨e, [flows], range, .not (.so forGroupcast)⟩, ⟨e, [], aggregate, .so forGbr⟩]

/-- What a receiver does with an IE of an element that it received. `holds`: what the text has it depend on is so. `used`: the node makes some use of it.
From: 38.413 9.3.1 -/
structure PartUsed where
  element : String
  place : List String
  ie : String
  given : Given
  holds : Bool
  used : Bool
deriving DecidableEq

/-- The receiver ignores an IE of an element in the cases where the semantics description says so: another IE is there that says the same thing more fully, the QoS flow, the message or the UE is of a kind to which the IE does not apply, or it is never used. -/
abbrev ignoresParts : Rule PartUsed where
  sources := (["9.3.1.12", "9.3.1.14", "9.3.1.15", "9.3.1.16", "9.3.1.18", "9.3.1.25", "9.3.1.28", "9.3.1.82", "9.3.1.83", "9.3.1.85", "9.3.1.119", "9.3.1.123", "9.3.1.136", "9.3.1.150", "9.3.1.151", "9.3.1.169", "9.3.1.171", "9.3.1.176", "9.3.1.181", "9.3.1.234", "9.3.1.249", "9.3.1.269", "9.3.1.270"]).map fun c => ⟨"38.413", c⟩
  strength := .must
  actors := ["AMF", "NG-RAN node", "SMF"]
  applies x := x.holds = true ∧ ⟨x.element, x.place, x.ie, x.given⟩ ∈ ignoredCases
  demands x := x.used = false
  respected := ⟨"NR Frequency Info", [], "NR Frequency Band List", .always, true, false⟩
  broken := ⟨"Target ID", ["Target RNC-ID"], "RNC-ID", .beside "Extended RNC-ID", true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Every act `uses` or `usesNot` about one of these IEs, whatever the purpose, for the last message that this node received with it, for the same PDU session and QoS flow. -/
def ignoresParts.watch : Watch ignoresParts where
  read := observe fun m => match m.telling "uses" with
    | none => []
    | some (n, a) =>
      let name := (a.ies.head?.map (·.name)).getD ""; let cases := ignoredCases.filter (·.ie == name)
      if cases.isEmpty then [] else
      let mine (p : Placed) := (a.session.isNone || p.session == a.session) && (a.flow.isNone || p.flow == a.flow)
      let found := (m.was.last.filter (·.2.target == n)).map fun (_, s) => (s.number, (s.message.placed.filter mine).flatMap fun p => (cases.filter (·.element == p.sent.element)).flatMap fun c =>
        ((insideAt c.place p.sent.content).filter fun k => has k name || name == reservedLocationBits).filterMap fun k => (c.given.holds m.was s p k).map fun b => (⟨c.element, c.place, c.ie, c.given, b, a.yes⟩ : PartUsed))
      (found.foldl (fun b x => if !x.2.isEmpty && b.1 < x.1 then x else b) (0, [])).2

/-! ## What is not sent, or not valid -/

/-- A value of an IE of an element that a message has.
From: 38.413 9.3.1 -/
structure PartValue where
  element : String
  place : List String
  ie : String
  value : IeValue
deriving DecidableEq

/-- The values that a type allows and that the text leaves without use. -/
def unusedValues : List PartValue := [⟨"Criticality Diagnostics", ["Information Element Criticality Diagnostics"], "IE Criticality", .word "ignore"⟩, ⟨"M1 Configuration", ["M1 Periodic Reporting"], "Report Interval", .word "min60"⟩,
  ⟨"NR UE Sidelink Aggregate Maximum Bit Rate", [], "NR UE Sidelink Aggregate Maximum Bit Rate", .number 0⟩, ⟨"LTE UE Sidelink Aggregate Maximum Bit Rate", [], "LTE UE Sidelink Aggregate Maximum Bit Rate", .number 0⟩]

/-- Four values that the types allow are not sent: "ignore" as the IE Criticality of an IE that is reported, "min60" as the Report Interval of M1, and 0 as one of the sidelink aggregate maximum bit rates, where it is not valid. -/
abbrev leavesOutUnusedValues : Rule PartValue where
  sources := [⟨"38.413", "9.3.1.3"⟩, ⟨"38.413", "9.3.1.148"⟩, ⟨"38.413", "9.3.1.149"⟩, ⟨"38.413", "9.3.1.171"⟩]
  strength := .must
  actors := ["AMF", "AIOTF", "NG-RAN node", "SMF"]
  applies x := ∃ v ∈ unusedValues, v.element = x.element ∧ v.place = x.place ∧ v.ie = x.ie
  demands x := x ∉ unusedValues
  respected := ⟨"M1 Configuration", ["M1 Periodic Reporting"], "Report Interval", .word "min30"⟩
  broken := ⟨"Criticality Diagnostics", ["Information Element Criticality Diagnostics"], "IE Criticality", .word "ignore"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesOutUnusedValues.watch : Watch leavesOutUnusedValues where
  read := observe fun m => match m.anySending with
    | none => []
    | some s => s.message.placed.flatMap fun p => (unusedValues.filter (·.element == p.sent.element)).flatMap fun v => (insideAt v.place p.sent.content).flatMap fun k => (k.filter (·.name == v.ie)).map fun i => ⟨v.element, v.place, v.ie, i.value⟩

/-- An NG-RAN node that receives one of the sidelink aggregate maximum bit rates with this value: whether it considers it as a logical error.
From: 38.413 9.3.1.148, 38.413 9.3.1.149 -/
structure SidelinkRate where
  element : String
  value : Nat
  logicalError : Bool
deriving DecidableEq

/-- The NG-RAN node considers the value 0 of the sidelink aggregate maximum bit rates of a UE, for NR and for LTE, as a logical error: what follows is in clause 10.4. The values from 1 are valid, and are no such error. -/
abbrev zeroSidelinkRateIsAnError : Rule SidelinkRate where
  sources := [⟨"38.413", "9.3.1.148"⟩, ⟨"38.413", "9.3.1.149"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.element ∈ ["NR UE Sidelink Aggregate Maximum Bit Rate", "LTE UE Sidelink Aggregate Maximum Bit Rate"]
  demands x := x.logicalError = decide (x.value = 0)
  respected := ⟨"NR UE Sidelink Aggregate Maximum Bit Rate", 0, true⟩
  broken := ⟨"LTE UE Sidelink Aggregate Maximum Bit Rate", 0, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroSidelinkRateIsAnError.watch : Watch zeroSidelinkRateIsAnError where
  read := observe fun m => match m.telling "considers a logical error" with
    | none => []
    | some (n, a) => (m.was.last.filter (·.2.target == n)).flatMap fun (_, s) => s.message.placed.filterMap fun p => if p.name != a.detail then none else (numberIn p.sent.content p.sent.element).map fun v => ⟨p.sent.element, v, a.yes⟩

end FiveG.Ngap
