import FiveG.Ngap.Messages

/-! What a node does with the IEs that it receives: it stores them, uses them, or hands them to another specification (38.413 8.2, 8.6).
Many sentences have this one form. Each rule here states it once, over the list of the IEs for which the text says it. -/
namespace FiveG.Ngap

/-- What a sentence can add to "if the IE is included": the node supports it; the PDU session or the QoS flow was set up or modified successfully; the Common Network Instance IE, or the Extended Old AMF IE, is absent; integrity protection is performed for the PDU session;
the Delay Critical IE is "delay critical" and the Maximum Data Burst Volume IE is absent from the Alternative QoS Parameters Set List IE, which is there; neither the Enhanced Coverage Restriction IE nor the one stored is "restricted"; the UE is a mobile IAB-MT;
the NG-RAN node is an ng-eNB; the NPN Access Information IE has PNI-NPN related information; the item is for a QoS flow that existed.
From: 38.413 8.2, 38.413 8.6 -/
inductive Circumstance where
  | supported
  | successful
  | noCommonNetworkInstance
  | noExtendedOldAmf
  | integrityPerformed
  | burstVolumeOnlyInDescriptor
  | coverageNotRestricted
  | mobileIabMt
  | ngEnb
  | pniNpn
  | flowExisted
deriving DecidableEq

/-- What a node does with an IE that it received. `path`: where the IE is, from the message down. `holds`: the circumstances that are true. `received`: the IE. `purpose`: what the node uses it for. `used`: the content that it uses for this, `none` if it does not.
From: 38.413 8.2, 38.413 8.6 -/
structure Use where
  message : String
  path : List String
  holds : List Circumstance
  received : Ie
  purpose : String
  used : Option Ie
deriving DecidableEq

/-- One case of a sentence "if this IE is included in this message [and set to this value], the node shall use it for this purpose", in these circumstances.
From: 38.413 8.2, 38.413 8.6 -/
structure UseCase where
  message : String
  path : List String
  purpose : String
  when_ : List Circumstance := []
  value : Option String := none
deriving DecidableEq

def UseCase.covers (c : UseCase) (x : Use) : Bool := c.message == x.message && c.path == x.path && c.purpose == x.purpose && c.when_.all x.holds.contains && (c.value.isNone || x.received.word? == c.value)

/-- What a node has stored of an IE that it received, in the UE context. `stored`: what it has under this name after the message, `none` if nothing.
From: 38.413 8.2, 38.413 8.6 -/
structure Storing where
  message : String
  path : List String
  holds : List Circumstance
  received : Ie
  stored : Option Ie
deriving DecidableEq

/-- One case of a sentence "if this IE is included in this message, the node shall store it", in these circumstances.
From: 38.413 8.2, 38.413 8.6 -/
structure StoreCase where
  message : String
  path : List String
  when_ : List Circumstance := []
deriving DecidableEq

def StoreCase.covers (c : StoreCase) (x : Storing) : Bool := c.message == x.message && c.path == x.path && c.when_.all x.holds.contains

/-! ## Where the IEs are -/

/-- In the transfer of a PDU session of the request for setup, or for modification. -/
def inSetup (path : List String) : List String := "PDU Session Resource Setup Request List" :: "PDU Session Resource Setup Request Transfer" :: path
def inModify (path : List String) : List String := "PDU Session Resource Modify Request List" :: "PDU Session Resource Modify Request Transfer" :: path
/-- In the item of a QoS flow to be set up, or to be added or modified. -/
def inSetupFlow (path : List String) : List String := inSetup ("QoS Flow Setup Request List" :: path)
def inModifyFlow (path : List String) : List String := inModify ("QoS Flow Add or Modify Request List" :: path)
/-- In the QoS Flow Level QoS Parameters IE. -/
def qos (path : List String) : List String := "QoS Flow Level QoS Parameters" :: path
def gbr (path : List String) : List String := qos ("GBR QoS Flow Information" :: path)

/-- The same case for a QoS flow in the request for setup, where it is about the flows set up successfully, and in the request for modification, with circumstances of its own. -/
def flowUse (path : List String) (purpose : String) (inFirst inSecond : List Circumstance) : List UseCase := [⟨setup.request, inSetupFlow path, purpose, inFirst, none⟩, ⟨modify.request, inModifyFlow path, purpose, inSecond, none⟩]
def flowStore (path : List String) (inFirst inSecond : List Circumstance) : List StoreCase := [⟨setup.request, inSetupFlow path, inFirst⟩, ⟨modify.request, inModifyFlow path, inSecond⟩]

/-! ## Finding the situations -/

/-- The IE that a sentence "if supported" is about: the last of the path. For the maximum rates in a modification it is the Security Indication, and for the PDU session it is stated without "if supported". -/
def supportName (path : List String) : String := if path.contains "Security Indication" then "Security Indication" else path.getLastD ""
/-- The circumstances that are true for a message received by a node, about a session and a flow. -/
def Moment.circumstances (m : Moment) (n : String) (s : SentMessage) (path : List String) (session flow : Option Nat) : List Circumstance :=
  let u := m.was
  let p := [setup, modify, indication].find? fun p => p.request == s.message.name
  let transfer := match p, session with | some p, some i => p.asked s.message i | _, _ => []
  let after := u.last.map (·.2) |>.find? fun r => p.any (·.response == r.message.name) && s.number < r.number
  let succeeded : Bool := match session, p with
    | none, _ => true
    | some _, none => true
    | some i, some p =>
      let told (f : Option Nat) := u.says s.number "accepts" (some i) f
      let listed := after.bind fun r => p.answered r.message i
      match flow with
      | none => (told none).getD listed.isSome
      | some f => (told (some f)).getD (listed.any fun t => (bearersIn t).any (·.2.contains f) || (flowsIn t "QoS Flow Add or Modify Response List").contains f || (flowsIn t "QoS Flow Modify Confirm List").contains f)
  let item := match flow with | some f => ((flowItem transfer "QoS Flow Setup Request List" f).orElse fun _ => flowItem transfer "QoS Flow Add or Modify Request List" f).getD [] | none => []
  let q := partsIn item "QoS Flow Level QoS Parameters"
  let d := partsIn q "Dynamic 5QI Descriptor"
  let sets := partsIn q "GBR QoS Flow Information"
  let restricted (l : List Ie) := wordIn l "Enhanced Coverage Restriction" == some "restricted"
  let is : Circumstance → Bool := fun
    | .supported => m.supports n (supportName path)
    | .successful => succeeded
    | .noCommonNetworkInstance => !has transfer "Common Network Instance"
    | .noExtendedOldAmf => !has s.message.ies "Extended Old AMF"
    | .integrityPerformed => session.any fun i => (u.act "protects" (some i) none "integrity protection").any (·.2.yes)
    | .burstVolumeOnlyInDescriptor => wordIn d "Delay Critical" == some "delay critical" && has sets "Alternative QoS Parameters Set List" && !(itemsIn sets "Alternative QoS Parameters Set List").any (has · "Maximum Data Burst Volume")
    | .coverageNotRestricted => !restricted s.message.ies && !restricted u.kept
    | .mobileIabMt => (u.act "is a mobile IAB-MT").isSome
    | .ngEnb => (m.node s.source).kind == "ng-eNB"
    | .pniNpn => !(follow none none ["NPN Access Information", "PNI-NPN Access Information"] s.message.ies).isEmpty
    | .flowExisted => match session, flow with | some i, some f => (u.session i).flows.contains f || (u.session i).change.any fun c => c.number == s.number && c.before.any (·.2.contains f) | _, _ => false
  [.supported, .successful, .noCommonNetworkInstance, .noExtendedOldAmf, .integrityPerformed, .burstVolumeOnlyInDescriptor, .coverageNotRestricted, .mobileIabMt, .ngEnb, .pniNpn, .flowExisted].filter is

/-- Where the IE named by an act was received last: among these places, the one of the last message to this node that has it; if this message has it in several places, the one with the content that the act names. The SMF, `forSmf`, gets it through the AMF. If the IE comes several times there, the one that the act names, or else the first. -/
def Moment.received (m : Moment) (n : String) (forSmf : Bool) (a : Act) (places : List (String × List String)) : Option (SentMessage × List String × Ie) :=
  let found := places.filterMap fun (name, path) => (m.was.sent name).bind fun s =>
    if s.target != n && !(forSmf && (m.node n).kind == "SMF") then none else
    let l := follow a.session a.flow path s.message.ies
    ((l.find? fun i => a.yes && a.ies.head? == some i).orElse fun _ => l.head?).map (s, path, ·)
  found.foldl (fun b x => match b with | some y => if y.1.number < x.1.number || (y.1.number == x.1.number && a.yes && a.ies.head? == some x.2.2 && a.ies.head? != some y.2.2) then some x else b | none => some x) none

/-- Every act `uses` whose IE and purpose are one of these cases. -/
def usesOf (cases : List UseCase) (forSmf : Bool := false) (es : List Event) : List (Nat × Use) := observe (fun m => match m.telling "uses" with
  | none => []
  | some (n, a) =>
    let mine := cases.filter fun c => c.purpose == a.detail && some ((c.path.getLastD "")) == a.ies.head?.map (·.name)
    if mine.isEmpty then [] else match m.received n forSmf a (mine.map fun c => (c.message, c.path)) with
      | none => []
      | some (s, path, i) => [⟨s.message.name, path, m.circumstances n s path a.session a.flow, i, a.detail, if a.yes then a.ies.head? else none⟩]) es

/-- Every act `holds` whose IE is one of these cases. -/
def storingsOf (cases : List StoreCase) (es : List Event) : List (Nat × Storing) := observe (fun m => match m.telling "holds" with
  | none => []
  | some (n, a) =>
    let mine := cases.filter fun c => some (c.path.getLastD "") == a.ies.head?.map (·.name)
    if mine.isEmpty then [] else match m.received n false a (mine.map fun c => (c.message, c.path)) with
      | none => []
      | some (s, path, i) => [⟨s.message.name, path, m.circumstances n s path a.session a.flow, i, if a.yes then a.ies.head? else none⟩]) es

/-! ## NG-RAN node: PDU sessions -/

def sessionStoreCases : List StoreCase := [
  ⟨setup.request, inSetup ["UL NG-U UP TNL Information"], []⟩,
  ⟨setup.request, inSetup ["PDU Session Aggregate Maximum Bit Rate"], []⟩, ⟨modify.request, inModify ["PDU Session Aggregate Maximum Bit Rate"], []⟩,
  ⟨setup.request, inSetup ["Security Indication", "Maximum Integrity Protected Data Rate Downlink"], []⟩, ⟨setup.request, inSetup ["Security Indication", "Maximum Integrity Protected Data Rate Uplink"], []⟩,
  ⟨setup.request, inSetup ["Redundant PDU Session Information"], [.supported]⟩]

/-- For each PDU session, the NG-RAN node stores what the request gives for it. -/
abbrev storesSessionIes : Rule Storing where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ sessionStoreCases, c.covers x = true
  demands x := x.stored = some x.received
  respected := ⟨setup.request, inSetup ["PDU Session Aggregate Maximum Bit Rate"], [], num "PDU Session Aggregate Maximum Bit Rate" 4, some (num "PDU Session Aggregate Maximum Bit Rate" 4)⟩
  broken := ⟨setup.request, inSetup ["PDU Session Aggregate Maximum Bit Rate"], [], num "PDU Session Aggregate Maximum Bit Rate" 4, some (num "PDU Session Aggregate Maximum Bit Rate" 3)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesSessionIes.watch : Watch storesSessionIes where read := storingsOf sessionStoreCases

/-- The S-NSSAI of a PDU SESSION RESOURCE MODIFY REQUEST replaces the one provided before for the PDU session. -/
abbrev replacesSnssai : Rule Storing where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.path = ["PDU Session Resource Modify Request List", "S-NSSAI"]
  demands x := x.stored = some x.received
  respected := ⟨modify.request, [modify.list, "S-NSSAI"], [], slice2, some slice2⟩
  broken := ⟨modify.request, [modify.list, "S-NSSAI"], [], slice2, some slice1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesSnssai.watch : Watch replacesSnssai where read := storingsOf [⟨modify.request, [modify.list, "S-NSSAI"], []⟩]

def sessionUseCases : List UseCase :=
  let transport := "selecting the transport network resource"
  let both (path : List String) (purpose : String) (when_ : List Circumstance) : List UseCase := [⟨setup.request, inSetup path, purpose, when_, none⟩, ⟨modify.request, inModify path, purpose, when_, none⟩]
  [⟨setup.request, inSetup ["Network Instance"], transport, [.supported, .noCommonNetworkInstance], none⟩, ⟨modify.request, inModify ["Network Instance"], "TS 23.501", [.supported, .noCommonNetworkInstance], none⟩] ++
  both ["Common Network Instance"] transport [.supported] ++ both ["Additional UL NG-U UP TNL Information", "Common Network Instance"] transport [.supported] ++ both ["Additional Redundant UL NG-U UP TNL Information", "Common Network Instance"] transport [.supported] ++
  [⟨setup.request, inSetup ["Redundant Common Network Instance"], "selecting the transport network resource for the redundant transmission", [.supported], none⟩, ⟨modify.request, inModify ["Redundant Common Network Instance"], "redundant transmission", [.supported], none⟩] ++
  both ["PDU Session Aggregate Maximum Bit Rate"] "traffic policing for Non-GBR QoS flows" [] ++
  [⟨setup.request, inSetup ["UL NG-U UP TNL Information"], "uplink termination point of the user plane data", [], none⟩,
    ⟨setup.request, inSetup ["Redundant UL NG-U UP TNL Information"], "uplink termination point of the user plane data for the redundant transmission", [.supported], none⟩,
    ⟨setup.request, inSetup ["Security Indication", "Maximum Integrity Protected Data Rate Downlink"], "limit of the integrity protected traffic", [.integrityPerformed], none⟩,
    ⟨setup.request, inSetup ["Security Indication", "Maximum Integrity Protected Data Rate Uplink"], "limit of the integrity protected traffic", [.integrityPerformed], none⟩,
    ⟨modify.request, inModify ["Security Indication", "Maximum Integrity Protected Data Rate Downlink"], "limit of the integrity protected traffic", [.supported, .integrityPerformed], none⟩,
    ⟨modify.request, inModify ["Security Indication", "Maximum Integrity Protected Data Rate Uplink"], "limit of the integrity protected traffic", [.supported, .integrityPerformed], none⟩,
    ⟨setup.request, inSetup ["Redundant PDU Session Information"], "setup of the redundant user plane", [.supported], none⟩,
    ⟨setup.request, inSetup ["Downlink TL Container"], "TS 29.585", [.supported], none⟩,
    ⟨setup.request, [setup.list, "PDU Session Expected UE Activity Behaviour"], "TS 23.501", [.supported], none⟩, ⟨modify.request, [modify.list, "PDU Session Expected UE Activity Behaviour"], "TS 23.501", [.supported], none⟩,
    ⟨modify.request, [modify.list, "S-NSSAI"], "TS 23.502", [], none⟩,
    ⟨modify.request, inModify ["User Plane Failure Indication"], "failure of the NG-U tunnel", [.supported], none⟩]

/-- For each PDU session, the NG-RAN node uses what the request gives for it, for what the text says. The Network Instance IE is used only if the Common Network Instance IE is absent. -/
abbrev usesSessionIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ sessionUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨setup.request, inSetup ["Network Instance"], [.supported, .noCommonNetworkInstance], num "Network Instance" 1, "selecting the transport network resource", some (num "Network Instance" 1)⟩
  broken := ⟨setup.request, inSetup ["UL NG-U UP TNL Information"], [], num "UL NG-U UP TNL Information" 100, "uplink termination point of the user plane data", some (num "UL NG-U UP TNL Information" 99)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesSessionIes.watch : Watch usesSessionIes where read := usesOf sessionUseCases

/-- With the Common Network Instance IE there, the Network Instance IE is not used. -/
abbrev commonNetworkInstancePrevails : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "9.3.4.1"⟩, ⟨"38.413", "9.3.4.3"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := (x.path = inSetup ["Network Instance"] ∨ x.path = inModify ["Network Instance"]) ∧ Circumstance.noCommonNetworkInstance ∉ x.holds
  demands x := x.used = none
  respected := ⟨setup.request, inSetup ["Network Instance"], [.supported], num "Network Instance" 1, "selecting the transport network resource", none⟩
  broken := ⟨setup.request, inSetup ["Network Instance"], [.supported], num "Network Instance" 1, "selecting the transport network resource", some (num "Network Instance" 1)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonNetworkInstancePrevails.watch : Watch commonNetworkInstancePrevails where
  read := usesOf [⟨setup.request, inSetup ["Network Instance"], "selecting the transport network resource", [], none⟩, ⟨modify.request, inModify ["Network Instance"], "TS 23.501", [], none⟩]

/-! ## NG-RAN node: QoS flows -/

/-- A QoS flow set up successfully, for the setup; one added or modified successfully, or any one, for the modification. -/
def flowStoreCases : List StoreCase :=
  flowStore ["TSC Traffic Characteristics"] [.supported] [.supported] ++ flowStore ["Redundant QoS Flow Indicator"] [.supported, .successful] [.supported] ++
  flowStore (qos ["QoS Monitoring Request"]) [.successful] [.successful] ++ flowStore (qos ["QoS Monitoring Reporting Frequency"]) [.successful] [.successful] ++
  flowStore (gbr ["Monitoring Request on Available Bitrate"]) [.supported, .successful] [.supported, .successful] ++
  flowStore (qos ["PDU Set QoS Parameters"]) [.supported] [.supported] ++ flowStore (qos ["Indication of Bitrate Adaptation"]) [.supported] [.supported] ++
  [⟨setup.request, inSetupFlow ["E-RAB ID"], [.successful]⟩]

/-- For a QoS flow, the NG-RAN node stores what the request gives for it. -/
abbrev storesFlowIes : Rule Storing where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ flowStoreCases, c.covers x = true
  demands x := x.stored = some x.received
  respected := ⟨setup.request, inSetupFlow ["E-RAB ID"], [.successful], num "E-RAB ID" 5, some (num "E-RAB ID" 5)⟩
  broken := ⟨setup.request, inSetupFlow ["E-RAB ID"], [.successful], num "E-RAB ID" 5, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesFlowIes.watch : Watch storesFlowIes where read := storingsOf flowStoreCases

/-- For a QoS flow that exists, the item of the modification overwrites the full content of the one before. -/
abbrev overwritesFlowItem : Rule Storing where
  sources := [⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message = "PDU SESSION RESOURCE MODIFY REQUEST" ∧ x.path = inModifyFlow ["Item"] ∧ .flowExisted ∈ x.holds
  demands x := x.stored = some x.received
  respected := ⟨modify.request, inModifyFlow ["Item"], [.flowExisted], group "Item" [num "QoS Flow Identifier" 1], some (group "Item" [num "QoS Flow Identifier" 1])⟩
  broken := ⟨modify.request, inModifyFlow ["Item"], [.flowExisted], group "Item" [num "QoS Flow Identifier" 1], some (group "Item" [num "QoS Flow Identifier" 1, num "E-RAB ID" 5])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overwritesFlowItem.watch : Watch overwritesFlowItem where read := storingsOf [⟨modify.request, inModifyFlow ["Item"], []⟩]

def flowUseCases : List UseCase :=
  let both (path : List String) (purpose : String) (when_ : List Circumstance) := flowUse path purpose when_ when_
  both ["TSC Traffic Characteristics"] "TS 23.501" [.supported] ++
  both ["TSC Traffic Characteristics", "TSC Assistance Information Downlink", "RAN Feedback Type"] "TSC Traffic Characteristics Feedback" [.supported] ++ both ["TSC Traffic Characteristics", "TSC Assistance Information Uplink", "RAN Feedback Type"] "TSC Traffic Characteristics Feedback" [.supported] ++
  flowUse ["Redundant QoS Flow Indicator"] "redundant transmission" [.supported, .successful] [.supported] ++
  both (qos ["QoS Monitoring Request"]) "delay measurement and QoS monitoring" [.supported, .successful] ++ both (qos ["QoS Monitoring Reporting Frequency"]) "RAN part delay reporting" [.supported, .successful] ++
  both (gbr ["Monitoring Request on Available Bitrate"]) "available bitrate monitoring" [.supported, .successful] ++
  both (qos ["PDU Set QoS Parameters"]) "TS 23.501" [.supported] ++ both ["ECN Marking or Congestion Information Reporting Request"] "ECN marking or congestion information reporting" [.supported] ++
  both (qos ["MMSID"]) "relation to a multi-modal service" [.supported] ++ both (qos ["Indication of Bitrate Adaptation"]) "uplink rate control" [.supported] ++
  both (qos ["Dynamic 5QI Descriptor", "Maximum Data Burst Volume"]) "alternative QoS parameters sets" [.burstVolumeOnlyInDescriptor] ++
  [⟨setup.request, inSetupFlow ["QoS Flow Level QoS Parameters"], "resource allocation", [], none⟩, ⟨setup.request, inSetupFlow (qos ["Allocation and Retention Priority", "Priority Level"]), "resource allocation", [], none⟩,
    ⟨setup.request, inSetupFlow ["E-RAB ID"], "TS 38.300", [.successful], none⟩,
    ⟨modify.request, inModifyFlow ["Downlink TL Container"], "TS 29.585", [.supported], none⟩,
    ⟨release.request, [release.list, release.transfer, "QoS Flow Additional Information List", "Downlink TL Container"], "TS 29.585", [.supported], none⟩]

/-- For a QoS flow, the NG-RAN node uses what the request gives for it, for what the text says. -/
abbrev usesFlowIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ flowUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨setup.request, inSetupFlow ["E-RAB ID"], [.successful], num "E-RAB ID" 5, "TS 38.300", some (num "E-RAB ID" 5)⟩
  broken := ⟨modify.request, inModifyFlow (qos ["MMSID"]), [.supported], num "MMSID" 1, "relation to a multi-modal service", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesFlowIes.watch : Watch usesFlowIes where read := usesOf flowUseCases

/-! ## NG-RAN node: the UE -/

def ueStoreCases : List StoreCase := [
  ⟨setup.request, ["UE Aggregate Maximum Bit Rate"], []⟩, ⟨downlinkNas, ["UE Aggregate Maximum Bit Rate"], []⟩, ⟨setup.request, ["UE Slice Maximum Bit Rate List"], [.supported]⟩, ⟨downlinkNas, ["Mobility Restriction List"], []⟩,
  ⟨downlinkNas, ["SRVCC Operation Possible"], [.supported]⟩, ⟨downlinkNas, ["Enhanced Coverage Restriction"], [.supported]⟩, ⟨downlinkNas, ["UE Differentiation Information"], [.supported]⟩,
  ⟨downlinkNas, ["CE-mode-B Restricted"], [.supported, .coverageNotRestricted]⟩, ⟨downlinkNas, ["UE Radio Capability"], []⟩, ⟨downlinkNas, ["Partially Allowed NSSAI"], [.supported]⟩, ⟨downlinkNas, ["Mobile IAB Authorized"], [.supported]⟩]

/-- The NG-RAN node stores in the UE context what the message gives about the UE, in the place of what it had. -/
abbrev storesUeIes : Rule Storing where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ ueStoreCases, c.covers x = true
  demands x := x.stored = some x.received
  respected := ⟨downlinkNas, ["UE Aggregate Maximum Bit Rate"], [], num "UE Aggregate Maximum Bit Rate" 9, some (num "UE Aggregate Maximum Bit Rate" 9)⟩
  broken := ⟨downlinkNas, ["Mobility Restriction List"], [], group "Mobility Restriction List" [num "Serving PLMN" 2], some (group "Mobility Restriction List" [num "Serving PLMN" 1])⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesUeIes.watch : Watch storesUeIes where read := storingsOf ueStoreCases

/-- The CE-mode-B Restricted IE is stored only if neither the Enhanced Coverage Restriction IE nor the information stored is "restricted". -/
abbrev coverageRestrictionPrevails : Rule Storing where
  sources := [⟨"38.413", "8.6.2.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message = "DOWNLINK NAS TRANSPORT" ∧ x.path = ["CE-mode-B Restricted"] ∧ Circumstance.coverageNotRestricted ∉ x.holds
  demands x := x.stored ≠ some x.received
  respected := ⟨downlinkNas, ["CE-mode-B Restricted"], [.supported], word "CE-mode-B Restricted" "restricted", none⟩
  broken := ⟨downlinkNas, ["CE-mode-B Restricted"], [.supported], word "CE-mode-B Restricted" "restricted", some (word "CE-mode-B Restricted" "restricted")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coverageRestrictionPrevails.watch : Watch coverageRestrictionPrevails where read := storingsOf [⟨downlinkNas, ["CE-mode-B Restricted"], []⟩]

def ueUseCases : List UseCase := [
  ⟨setup.request, ["UE Aggregate Maximum Bit Rate"], "all Non-GBR QoS flows", [], none⟩, ⟨downlinkNas, ["UE Aggregate Maximum Bit Rate"], "all Non-GBR QoS flows", [], none⟩, ⟨setup.request, ["UE Slice Maximum Bit Rate List"], "each S-NSSAI", [.supported], none⟩,
  ⟨downlinkNas, ["Mobility Restriction List"], "target of a mobility action", [], none⟩, ⟨downlinkNas, ["Mobility Restriction List"], "selection of an SCG", [], none⟩, ⟨downlinkNas, ["Mobility Restriction List"], "assignment of RNAs", [], none⟩,
  ⟨downlinkNas, ["Index to RAT/Frequency Selection Priority"], "TS 23.501", [.supported], none⟩,
  ⟨downlinkNas, ["Old AMF"], "AMF from which the connection was redirected", [.noExtendedOldAmf], none⟩, ⟨downlinkNas, ["Extended Old AMF"], "AMF from which the connection was redirected", [.supported], none⟩,
  ⟨downlinkNas, ["SRVCC Operation Possible"], "TS 23.216", [.supported], none⟩, ⟨downlinkNas, ["Extended Connected Time"], "TS 23.501", [.supported], none⟩, ⟨downlinkNas, ["Enhanced Coverage Restriction"], "TS 23.501", [.supported], none⟩,
  ⟨downlinkNas, ["UE Differentiation Information"], "TS 23.501", [.supported], none⟩, ⟨downlinkNas, ["CE-mode-B Restricted"], "TS 23.501", [.supported, .coverageNotRestricted], none⟩, ⟨downlinkNas, ["UE Radio Capability"], "TS 38.300", [], none⟩,
  ⟨downlinkNas, ["End Indication"], "no further NAS PDUs", [], some "no further data"⟩, ⟨downlinkNas, ["UE Radio Capability ID"], "TS 23.501", [.supported], none⟩, ⟨downlinkNas, ["UE Radio Capability ID"], "TS 23.502", [.supported], none⟩,
  ⟨downlinkNas, ["Partially Allowed NSSAI"], "partially allowed network slices", [.supported], none⟩, ⟨downlinkNas, ["Partially Allowed NSSAI"], "TS 23.501", [.supported], none⟩, ⟨downlinkNas, ["Masked IMEISV"], "characteristics of the UE", [.supported], none⟩,
  ⟨downlinkNas, ["Mobile IAB Authorized"], "no UE served by the mobile IAB node", [.supported, .mobileIabMt], some "not authorized"⟩,
  ⟨downlinkNas, ["AMF UE NGAP ID"], "identification of the logical connection", [], none⟩, ⟨downlinkNas, ["RAN UE NGAP ID"], "identification of the logical connection", [], none⟩]

/-- The NG-RAN node uses what the message gives about the UE, for what the text says. -/
abbrev usesUeIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "9.2.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ ueUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨downlinkNas, ["End Indication"], [], word "End Indication" "no further data", "no further NAS PDUs", some (word "End Indication" "no further data")⟩
  broken := ⟨downlinkNas, ["AMF UE NGAP ID"], [], num "AMF UE NGAP ID" 70, "identification of the logical connection", some (num "AMF UE NGAP ID" 71)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesUeIes.watch : Watch usesUeIes where read := usesOf ueUseCases

/-- The Old AMF IE is ignored if the Extended Old AMF IE is present. -/
abbrev extendedOldAmfPrevails : Rule Use where
  sources := [⟨"38.413", "9.2.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message = "DOWNLINK NAS TRANSPORT" ∧ x.path = ["Old AMF"] ∧ Circumstance.noExtendedOldAmf ∉ x.holds
  demands x := x.used = none
  respected := ⟨downlinkNas, ["Old AMF"], [], word "Old AMF" "AMF2", "AMF from which the connection was redirected", none⟩
  broken := ⟨downlinkNas, ["Old AMF"], [], word "Old AMF" "AMF2", "AMF from which the connection was redirected", some (word "Old AMF" "AMF2")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedOldAmfPrevails.watch : Watch extendedOldAmfPrevails where read := usesOf [⟨downlinkNas, ["Old AMF"], "AMF from which the connection was redirected", [], none⟩]

/-! ## NG-RAN node: what it may use -/

def permittedUseCases : List UseCase :=
  let whole := "whether the setup is performed unconditionally and immediately"; let arp (x : String) := inSetupFlow (qos ["Allocation and Retention Priority", x])
  ([setup.request, release.request, modify.request, downlinkNas].map fun m => ⟨m, ["RAN Paging Priority"], "priority for paging in RRC_INACTIVE", [], none⟩) ++
  [⟨setup.request, inSetupFlow (qos ["Additional QoS Flow Information"]), "DRB allocation", [], none⟩, ⟨setup.request, arp "Priority Level", whole, [], none⟩, ⟨setup.request, arp "Pre-emption Capability", whole, [], none⟩, ⟨setup.request, arp "Pre-emption Vulnerability", whole, [], none⟩,
    ⟨setup.request, inSetup ["Redundant PDU Session Information", "PDU Session Pair ID"], "identifying the paired PDU sessions", [], none⟩, ⟨downlinkNas, ["Target NSSAI Information"], "TS 23.501", [], none⟩]

/-- The NG-RAN node may use these IEs, for what the text says. -/
abbrev mayUseIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.6.2.2"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ permittedUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨release.request, ["RAN Paging Priority"], [], num "RAN Paging Priority" 3, "priority for paging in RRC_INACTIVE", some (num "RAN Paging Priority" 3)⟩
  broken := ⟨release.request, ["RAN Paging Priority"], [], num "RAN Paging Priority" 3, "priority for paging in RRC_INACTIVE", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseIes.watch : Watch mayUseIes where read := usesOf permittedUseCases

/-! ## AMF -/

def amfUseCases : List UseCase :=
  ([setup.response, release.response, modify.response, notify.request].map fun m => ⟨m, ["User Location Information"], "TS 23.501", [], none⟩) ++
  [⟨initialUe, ["AMF Set ID"], "rerouted message", [], none⟩, ⟨initialUe, ["AMF Set ID"], "TS 23.502", [.supported], none⟩, ⟨initialUe, ["Allowed NSSAI"], "TS 23.502", [], none⟩, ⟨initialUe, ["Partially Allowed NSSAI"], "TS 23.502", [.supported], none⟩,
    ⟨initialUe, ["Source to Target AMF Information Reroute"], "TS 23.502", [], none⟩, ⟨initialUe, ["IAB Node Indication"], "related to an IAB node", [], none⟩, ⟨initialUe, ["Mobile IAB Node Indication"], "related to a mobile IAB-node", [], none⟩,
    ⟨initialUe, ["CE-mode-B Support Indicator"], "extended NAS timer settings", [.supported], some "supported"⟩, ⟨initialUe, ["LTE-M Indication"], "TS 23.501", [.supported], none⟩,
    ⟨initialUe, ["EDT Session"], "EDT session initiated by the UE", [.supported, .ngEnb], some "true"⟩, ⟨initialUe, ["NPN Access Information"], "cell and PLMN of the first NAS message", [.supported, .pniNpn], none⟩,
    ⟨initialUe, ["NPN Access Information"], "TS 23.501", [.supported, .pniNpn], none⟩, ⟨initialUe, ["RedCap Indication"], "TS 23.501", [.supported], none⟩, ⟨initialUe, ["eRedCap Indication"], "TS 23.501", [.supported], none⟩]

/-- The AMF uses what the NG-RAN node sends, for what the text says. -/
abbrev amfUsesIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.6.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ∃ c ∈ amfUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨setup.response, ["User Location Information"], [], location, "TS 23.501", some location⟩
  broken := ⟨initialUe, ["EDT Session"], [.supported, .ngEnb], word "EDT Session" "true", "EDT session initiated by the UE", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUsesIes.watch : Watch amfUsesIes where read := usesOf amfUseCases

/-! ## SMF -/

def smfUseCases : List UseCase :=
  let inOk (p : SessionProcedure) (x : String) := [p.okList, p.okTransfer, x]; let inAsked (x : String) := [indication.list, indication.transfer, x]
  let ecn := "ECN Marking or Congestion Information Reporting Status"; let ecnFor := "whether ECN marking or congestion information reporting is active"; let node := "Global RAN Node ID of Secondary NG-RAN Node"; let rat := "Secondary RAT Usage Information"
  [⟨setup.response, inOk setup ecn, ecnFor, [.supported], none⟩, ⟨modify.response, inOk modify ecn, ecnFor, [.supported], none⟩, ⟨indication.request, inAsked ecn, ecnFor, [.supported], none⟩,
    ⟨setup.response, inOk setup node, "TS 23.501", [.supported], none⟩, ⟨indication.request, inAsked node, "TS 23.501", [.supported], none⟩,
    ⟨setup.response, inOk setup "PDU Set based Handling Indicator", "TS 23.501", [.supported], none⟩, ⟨modify.response, inOk modify "PDU Set based Handling Indicator", "TS 23.501", [.supported], none⟩,
    ⟨setup.response, inOk setup "MBS Support Indicator", "TS 23.247", [.supported], none⟩, ⟨modify.response, inOk modify "MBS Support Indicator", "TS 23.247", [.supported], none⟩,
    ⟨release.response, inOk release rat, "TS 23.502", [], none⟩, ⟨modify.response, inOk modify rat, "TS 23.502", [], none⟩, ⟨indication.request, inAsked rat, "TS 23.502", [], none⟩,
    ⟨notify.request, [notify.list, notify.transfer, rat], "TS 23.502", [], none⟩, ⟨notify.request, [notify.failedList, notify.failedTransfer, rat], "TS 23.502", [], none⟩,
    ⟨modify.response, inOk modify "User Plane Failure Indication Report", "TS 23.527", [.supported], none⟩,
    ⟨notify.request, [notify.failedList, notify.failedTransfer, "User Plane Error Indicator"], "release due to a GTP-U Error Indication", [.supported], some "GTP-U Error Indication Received"⟩]

/-- The SMF uses what the NG-RAN node sends it through the AMF, for what the text says. -/
abbrev smfUsesIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ∃ c ∈ smfUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨release.response, [release.okList, release.okTransfer, "Secondary RAT Usage Information"], [], num "Secondary RAT Usage Information" 1, "TS 23.502", some (num "Secondary RAT Usage Information" 1)⟩
  broken := ⟨setup.response, [setup.okList, setup.okTransfer, "MBS Support Indicator"], [.supported], word "MBS Support Indicator" "multicast supported", "TS 23.247", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfUsesIes.watch : Watch smfUsesIes where read := usesOf smfUseCases true

def smfAddressCases : List UseCase :=
  let inOk (x : String) := [modify.okList, modify.okTransfer, x]; let inAsked (x : String) := [indication.list, indication.transfer, x]
  let ofFlows := "DL transport layer address of the associated QoS flows"
  [⟨modify.response, inOk "DL NG-U UP TNL Information", "new DL transport layer address", [], none⟩, ⟨modify.response, inOk "Additional NG-U UP TNL Information", "new DL transport layer address", [.supported], none⟩,
    ⟨modify.response, inOk "Additional Redundant NG-U UP TNL Information", "new DL transport layer address for the redundant transmission", [.supported], none⟩,
    ⟨indication.request, inAsked "DL QoS Flow per TNL Information", ofFlows, [.successful], none⟩, ⟨indication.request, inAsked "Additional DL QoS Flow per TNL Information", ofFlows, [.supported], none⟩,
    ⟨indication.request, inAsked "Redundant DL QoS Flow per TNL Information", ofFlows ++ " for the redundant transmission", [.supported], none⟩,
    ⟨indication.request, inAsked "Additional Redundant DL QoS Flow per TNL Information", ofFlows ++ " for the redundant transmission", [.supported], none⟩,
    ⟨indication.request, inAsked "Security Result", "security status of the PDU session", [], none⟩]

/-- The SMF takes the DL transport layer addresses that the NG-RAN node gives as the new ones, and the Security Result as the new security status. -/
abbrev smfTakesNewValues : Rule Use where
  sources := [⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.5.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ∃ c ∈ smfAddressCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨modify.response, [modify.okList, modify.okTransfer, "DL NG-U UP TNL Information"], [], num "DL NG-U UP TNL Information" 200, "new DL transport layer address", some (num "DL NG-U UP TNL Information" 200)⟩
  broken := ⟨modify.response, [modify.okList, modify.okTransfer, "DL NG-U UP TNL Information"], [], num "DL NG-U UP TNL Information" 200, "new DL transport layer address", some (num "DL NG-U UP TNL Information" 199)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTakesNewValues.watch : Watch smfTakesNewValues where read := usesOf smfAddressCases true

/-! Every purpose used here is listed in the vocabulary, for this IE. -/
example : ∀ c ∈ sessionUseCases ++ flowUseCases ++ ueUseCases ++ permittedUseCases ++ amfUseCases ++ smfUseCases ++ smfAddressCases, (purposes.any fun (p, l) => p == c.purpose && l.contains (c.path.getLastD "")) = true := by decide +kernel
/-! So is every IE that a node has to support for one of these cases. -/
example : ((sessionUseCases ++ flowUseCases ++ ueUseCases ++ permittedUseCases ++ amfUseCases ++ smfUseCases ++ smfAddressCases).all fun c => !c.when_.contains .supported || supportable.any (·.2.contains (supportName c.path))) = true := by decide +kernel
example : ((sessionStoreCases ++ flowStoreCases ++ ueStoreCases).all fun c => !c.when_.contains .supported || supportable.any (·.2.contains (supportName c.path))) = true := by decide +kernel

end FiveG.Ngap
