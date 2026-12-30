import FiveG.Ngap.Messages
import FiveG.Ngap.Conditions

/-! What a node does with the IEs that it receives: it stores them, uses them, or hands them to another specification (38.413 8.2, 8.3, 8.4, 8.6).
Many sentences have this one form. Each rule here states it once, over the list of the IEs for which the text says it. -/
namespace FiveG.Ngap

/-- What a sentence can add to "if the IE is included": the node supports it; the PDU session or the QoS flow was set up or modified successfully; the Common Network Instance IE, or the Extended Old AMF IE, is absent; integrity protection is performed for the PDU session;
the Delay Critical IE is "delay critical" and the Maximum Data Burst Volume IE is absent from the Alternative QoS Parameters Set List IE, which is there; neither the Enhanced Coverage Restriction IE nor the one stored is "restricted"; the UE is a mobile IAB-MT;
the NG-RAN node is an ng-eNB; the NPN Access Information IE has PNI-NPN related information; the item is for a QoS flow that existed.
For the UE context (8.3): the UE is not known as one without authorization for the service that the IE is about (the table of the message says that the IE applies only with it);
the NG-RAN node is required to activate security for the UE; the keys of the Security Key IE are not to be ignored, which they are when the UE Security Capabilities IE only contains the EIA0 or NIA0 algorithm and the node allows it;
the Emergency Fallback Indicator IE is absent (with it, a note of 8.3.4.4 lets the NG-RAN node leave the Security Key IE aside); neither MICO All PLMN, which the node supports, is there, nor the Further Extended UE Identity Index Value IE;
the MDT Activation IE is neither "Immediate MDT only" nor "Logged MDT only", for a node that supports the Trace Activation IE; it is not "Logged MDT only";
the Area Scope of MDT IE is neither "PNI-NPN Based MDT", for a node that supports the PNI-NPN Area Scope of MDT IE, nor "PLMN wide"; the Area Scope of MDT IE is "PNI-NPN Based MDT" and the PNI-NPN Area Scope of MDT IE is there.
For the mobility of the UE (8.4): the handover is an inter-system one from E-UTRAN; it is, and a direct forwarding path is available; the ACL functionality for direct data forwarding is deployed and a direct forwarding path to the source node is available;
the IE has a part that is "authorized"; what the text asks for the MBS sessions "if applicable" is applicable; the Management Based MDT PLMN Modification List IE is absent; the handover is an intra-system one, or one to EPS with direct data forwarding; the target NG-RAN node does not use Full Configuration; a handover is prepared for the UE at the node; the source NG-RAN node has not initiated the cancellation of the handover preparation before the message came.
For what is not about a UE (8.7): the message does not come from the AIOTF, and the NG-RAN node does not support A-IoT only, according to its NG SETUP REQUEST; the A-IoT Support IE is not "A-IoT only", for a node that supports it. `given`: any other `Condition`.
From: 38.413 8.2, 38.413 8.3, 38.413 8.4, 38.413 8.6, 38.413 8.7 -/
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
  | authorized
  | securityNeeded
  | keysApply
  | noEmergencyFallback
  | noMicoAllPlmn
  | noFurtherExtendedIndex
  | notMdtOnly
  | notLoggedMdtOnly
  | otherAreaScope
  | pniNpnAreaScope
  | fromEutran
  | fromEutranDirectly
  | aclApplies
  | someAuthorized
  | mbsApplies
  | noModificationList
  | intraSystem
  | toEpsDirectly
  | noFullConfiguration
  | handoverPrepared
  | notCancelled
  | notForAiot
  | notAiotOnly
  | given (c : Condition)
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
/-- In the transfer of a PDU session of the HANDOVER REQUEST, and in the item of a QoS flow in it. -/
def inHandover (path : List String) : List String := handover.list :: handover.transfer :: setup.transfer :: path
def inHandoverFlow (path : List String) : List String := inHandover ("QoS Flow Setup Request List" :: path)
/-- In the transfer of a PDU session of the PATH SWITCH REQUEST ACKNOWLEDGE, and in the item of a QoS flow in it. -/
def inSwitched (path : List String) : List String := pathSwitch.okList :: pathSwitch.okTransfer :: path
def inSwitchedFlow (path : List String) : List String := inSwitched ("QoS Flow Parameters List" :: path)
/-- In the transfer of a PDU session of the HANDOVER COMMAND. -/
def inCommand (path : List String) : List String := preparation.okList :: preparation.okTransfer :: path
/-- In the container from the source NG-RAN node to the target NG-RAN node. -/
def inSourceContainer (path : List String) : List String := "Source to Target Transparent Container" :: "Source NG-RAN Node to Target NG-RAN Node Transparent Container" :: path
/-- In the container from the target NG-RAN node to the source NG-RAN node, and in the one that comes with a failure. -/
def inTargetContainer (path : List String) : List String := "Target to Source Transparent Container" :: "Target NG-RAN Node to Source NG-RAN Node Transparent Container" :: path
def inFailureContainer (path : List String) : List String := "Target to Source Failure Transparent Container" :: "Target NG-RAN Node to Source NG-RAN Node Failure Transparent Container" :: path
/-- For a DRB in a message with the RAN status. -/
def inStatus (path : List String) : List String := "RAN Status Transfer Transparent Container" :: "DRBs Subject to Status Transfer List" :: path
/-- In the QoS Flow Level QoS Parameters IE. -/
def qos (path : List String) : List String := "QoS Flow Level QoS Parameters" :: path
def gbr (path : List String) : List String := qos ("GBR QoS Flow Information" :: path)

/-- The same case for a QoS flow in the request for setup, where it is about the flows set up successfully, and in the request for modification, with circumstances of its own. -/
def flowUse (path : List String) (purpose : String) (inFirst inSecond : List Circumstance) : List UseCase := [⟨setup.request, inSetupFlow path, purpose, inFirst, none⟩, ⟨modify.request, inModifyFlow path, purpose, inSecond, none⟩]
def flowStore (path : List String) (inFirst inSecond : List Circumstance) : List StoreCase := [⟨setup.request, inSetupFlow path, inFirst⟩, ⟨modify.request, inModifyFlow path, inSecond⟩]

/-! ## Finding the situations -/

/-- The IE that a sentence "if supported" is about: the last of the path. For the maximum rates in a modification it is the Security Indication, and for the PDU session it is stated without "if supported". An item of the PLMN Support List IE is about UE onboarding, and to ignore the Global RAN Node ID IE of a target about the NR CGI IE. -/
def supportName (path : List String) : String :=
  if path.contains "Security Indication" then "Security Indication" else match path.getLastD "" with
    | "PNI-NPN Based MDT" => "PNI-NPN Area Scope of MDT"
    | "Emergency Service Target CN" => "Emergency Fallback Indicator"
    | "Item" => "Onboarding Support"
    | "Global RAN Node ID" => "NR CGI"
    | x => x
/-- For an IE that applies only if the UE is authorized for a service: the IEs that authorize it. One of them is enough. -/
def authorizedBy : List (String × List String) := [("NR UE Sidelink Aggregate Maximum Bit Rate", ["NR V2X Services Authorized"]), ("LTE UE Sidelink Aggregate Maximum Bit Rate", ["LTE V2X Services Authorized"]), ("PC5 QoS Parameters", ["NR V2X Services Authorized"]),
  ("NR A2X UE PC5 Aggregate Maximum Bit Rate", ["NR A2X Services Authorized"]), ("LTE A2X UE PC5 Aggregate Maximum Bit Rate", ["LTE A2X Services Authorized"]), ("A2X PC5 QoS Parameters", ["NR A2X Services Authorized", "LTE A2X Services Authorized"]),
  ("5G ProSe UE PC5 Aggregate Maximum Bit Rate", ["5G ProSe Authorized"]), ("5G ProSe PC5 QoS Parameters", ["5G ProSe Authorized"]), ("Ranging and Sidelink Positioning Service Information", ["NR V2X Services Authorized", "5G ProSe Authorized"])]
/-- The UE is known as one without authorization for what this IE is about: the node has all the IEs that could authorize it, and none says "authorized". -/
def unauthorized (kept : List Ie) (ie : String) : Bool := match authorizedBy.lookup ie with
  | some l => l.all fun x => match get kept x with | some i => !i.parts.any (·.word? == some "authorized") | none => false
  | none => false
/-- The integrity protection algorithms of the UE Security Capabilities IE are the null ones only, and the node allows one of them. -/
def UeView.nullIntegrityOnly (u : UeView) (m : Message) : Bool :=
  let c := partsIn m.ies "UE Security Capabilities"
  (["NR Integrity Protection Algorithms", "E-UTRA Integrity Protection Algorithms"].all fun x => (octetsIn c x).any (·.all (· == 0))) &&
    (u.act "allows algorithms" none none "integrity protection").any fun (_, a) => a.ies.any fun i => i.word? == some "NIA0" || i.word? == some "EIA0"
/-- The MDT configuration that is for this node: the MDT Configuration-NR IE for a gNB, the MDT Configuration-EUTRA IE for an ng-eNB. -/
def Moment.mdtName (m : Moment) (n : String) : String := if (m.node n).kind == "ng-eNB" then "MDT Configuration-EUTRA" else "MDT Configuration-NR"
/-- What this IE holds in the message. -/
def Moment.mdtConfiguration (m : Moment) (n : String) (s : Message) : List Ie := partsIn (partsIn (partsIn s.ies "Trace Activation") "MDT Configuration") (m.mdtName n)
/-- The circumstances that are true for a message received by a node, about a session and a flow; of the conditions, those that are `asked`, for the IE that was received. -/
def Moment.circumstances (m : Moment) (n : String) (s : SentMessage) (path : List String) (session flow : Option Nat) (got : Option Ie := none) (asked : List Circumstance := []) : List Circumstance :=
  let u := m.was
  let p := [setup, modify, indication, contextSetup, handover, pathSwitch].find? fun p => p.request == s.message.name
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
      | some f => (told (some f)).getD (listed.any fun t => (bearersIn t).any (·.2.contains f) || (flowsIn t "QoS Flow Add or Modify Response List").contains f || (flowsIn t "QoS Flow Modify Confirm List").contains f || (bearersAdmitted t).any (·.2.contains f))
  let item := match flow with | some f => ((flowItem transfer "QoS Flow Setup Request List" f).orElse fun _ => flowItem transfer "QoS Flow Add or Modify Request List" f).getD [] | none => []
  let q := partsIn item "QoS Flow Level QoS Parameters"
  let d := partsIn q "Dynamic 5QI Descriptor"
  let sets := partsIn q "GBR QoS Flow Information"
  let mdt := m.mdtConfiguration n s.message; let activation := wordIn mdt "MDT Activation"
  let before := ((u.sent handoverRequest).map (·.message.ies)).getD []; let type := (wordIn s.message.ies "Handover Type").orElse fun _ => wordIn before "Handover Type"; let fromEutran := type == some "EPSto5GS"
  let restricted (l : List Ie) := wordIn l "Enhanced Coverage Restriction" == some "restricted"
  let is : Circumstance → Bool := fun
    | .supported => m.supports n (supportName path)
    | .successful => succeeded
    | .noCommonNetworkInstance => !has transfer "Common Network Instance"
    | .noExtendedOldAmf => !has s.message.ies "Extended Old AMF"
    | .integrityPerformed => session.any fun i => (u.act "protects" (some i) none "integrity protection").any (·.2.yes)
    | .burstVolumeOnlyInDescriptor => wordIn d "Delay Critical" == some "delay critical" && has sets "Alternative QoS Parameters Set List" && !(itemsIn sets "Alternative QoS Parameters Set List").any (has · "Maximum Data Burst Volume")
    | .coverageNotRestricted => !restricted s.message.ies && !restricted (u.keptAt n)
    | .mobileIabMt => (u.act "is a mobile IAB-MT").any (·.2.yes)
    | .ngEnb => (m.node s.source).kind == "ng-eNB"
    | .pniNpn => !(follow none none ["NPN Access Information", "PNI-NPN Access Information"] s.message.ies).isEmpty
    | .flowExisted => match session, flow with | some i, some f => (u.session i).flows.contains f || (u.session i).change.any fun c => c.number == s.number && c.before.any (·.2.contains f) | _, _ => false
    | .authorized => !unauthorized (u.keptAt n) (path.getLastD "")
    | .securityNeeded => (u.act "has to activate security").any (·.2.yes)
    | .keysApply => !u.nullIntegrityOnly s.message
    | .noEmergencyFallback => !has s.message.ies "Emergency Fallback Indicator"
    | .noMicoAllPlmn => !(has (partsIn s.message.ies "Core Network Assistance Information for RRC INACTIVE") "MICO All PLMN" && m.supports n "MICO All PLMN")
    | .noFurtherExtendedIndex => !has (partsIn s.message.ies "Core Network Assistance Information for RRC INACTIVE") "Further Extended UE Identity Index Value"
    | .notMdtOnly => !((activation == some "Immediate MDT only" || activation == some "Logged MDT only") && m.supports n "Trace Activation")
    | .notLoggedMdtOnly => activation != some "Logged MDT only"
    | .otherAreaScope => !(has mdt "PNI-NPN Based MDT" && m.supports n "PNI-NPN Area Scope of MDT") && !has mdt "PLMN wide"
    | .pniNpnAreaScope => has mdt "PNI-NPN Based MDT" && has mdt "PNI-NPN Area Scope of MDT"
    | .fromEutran => fromEutran
    | .fromEutranDirectly => fromEutran && (itemsIn before handover.list).any fun i => has (partsIn (partsIn i handover.transfer) setup.transfer) "Direct Forwarding Path Availability"
    | .aclApplies => (u.since s.number "is so" none none "the ACL functionality is deployed and a direct forwarding path is available").any (·.yes)
    | .someAuthorized => (follow session flow path s.message.ies).any fun i => i.parts.any (·.word? == some "authorized")
    | .mbsApplies => (u.since s.number "is so" none none "the MBS session resources are applicable").any (·.yes)
    | .noModificationList => !has s.message.ies "Management Based MDT PLMN Modification List"
    | .intraSystem => type == some "Intra5GS"
    | .toEpsDirectly => type == some "5GStoEPS" && (u.since s.number "is so" none none "direct data forwarding is applied").any (·.yes)
    | .noFullConfiguration => !(u.since (u.sentAt handoverRequest) "is so" none none "it uses Full Configuration for the handover").any (·.yes)
    | .handoverPrepared => u.preparedAt n || u.relocatedTo == some n
    | .notCancelled => !(u.sentAt handoverRequired < u.sentAt handoverCancel && u.sentAt handoverCancel < s.number)
    | .notForAiot => (m.node s.source).kind != "AIOTF" && !(u.sent "NG SETUP REQUEST").any fun q => wordIn q.message.ies "A-IoT Support" == some "A-IoT only"
    | .notAiotOnly => !(wordIn s.message.ies "A-IoT Support" == some "A-IoT only" && m.supports n "A-IoT Support")
    | .given c => m.meets s path got c
  [.supported, .successful, .noCommonNetworkInstance, .noExtendedOldAmf, .integrityPerformed, .burstVolumeOnlyInDescriptor, .coverageNotRestricted, .mobileIabMt, .ngEnb, .pniNpn, .flowExisted, .authorized, .securityNeeded, .keysApply,
    .noEmergencyFallback, .noMicoAllPlmn, .noFurtherExtendedIndex, .notMdtOnly, .notLoggedMdtOnly, .otherAreaScope, .pniNpnAreaScope, .fromEutran, .fromEutranDirectly, .aclApplies, .someAuthorized, .mbsApplies, .noModificationList, .intraSystem, .toEpsDirectly, .noFullConfiguration, .handoverPrepared, .notCancelled, .notForAiot, .notAiotOnly].filter is ++ asked.filter fun | .given c => is (.given c) | _ => false

/-- Where the IE named by an act was received last: among these places, the one of the last message to this node that has it; if this message has it in several places, the one with the content that the act names. The SMF, or the MB-SMF, `forSmf`, gets it through the AMF. If the IE comes several times there, the one that the act names, or else the first. The PDU sessions of a HANDOVER REQUEST with the No PDU Session Indication IE do not count. -/
def Moment.received (m : Moment) (n : String) (forSmf : Bool) (a : Act) (places : List (String × List String)) : Option (SentMessage × List String × Ie) :=
  let found := places.filterMap fun (name, path) => (m.was.sent name).bind fun s =>
    if s.target != n && !(forSmf && ["SMF", "MB-SMF"].contains (m.node n).kind) || (path.head? == some handover.list && has s.message.ies "No PDU Session Indication") then none else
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
      | some (s, path, i) => [⟨s.message.name, path, m.circumstances n s path a.session a.flow (some i) (mine.flatMap (·.when_)), i, a.detail, if a.yes then a.ies.head? else none⟩]) es

/-- Every act `holds` whose IE is one of these cases. What an NG Removal or a new NG Setup has erased since is left out. -/
def storingsOf (cases : List StoreCase) (es : List Event) : List (Nat × Storing) := observe (fun m => match m.telling "holds" with
  | none => []
  | some (n, a) =>
    let mine := cases.filter fun c => some (c.path.getLastD "") == a.ies.head?.map (·.name)
    if mine.isEmpty then [] else match m.received n false a (mine.map fun c => (c.message, c.path)) with
      | none => []
      | some (s, path, i) => if s.number < m.was.sentAt "NG REMOVAL RESPONSE" || (["RAN CONFIGURATION UPDATE", "AMF CONFIGURATION UPDATE"].contains s.message.name && s.number < m.was.sentAt "NG SETUP RESPONSE") then [] else
          [⟨s.message.name, path, m.circumstances n s path a.session a.flow (some i) (mine.flatMap (·.when_)), i, if a.yes then a.ies.head? else none⟩]) es

/-! ## NG-RAN node: PDU sessions -/

def sessionStoreCases : List StoreCase := [
  ⟨setup.request, inSetup ["UL NG-U UP TNL Information"], []⟩,
  ⟨setup.request, inSetup ["PDU Session Aggregate Maximum Bit Rate"], []⟩, ⟨modify.request, inModify ["PDU Session Aggregate Maximum Bit Rate"], []⟩,
  ⟨setup.request, inSetup ["Security Indication", "Maximum Integrity Protected Data Rate Downlink"], []⟩, ⟨setup.request, inSetup ["Security Indication", "Maximum Integrity Protected Data Rate Uplink"], []⟩,
  ⟨setup.request, inSetup ["Redundant PDU Session Information"], [.supported]⟩, ⟨handoverRequest, inHandover ["Redundant PDU Session Information"], [.supported]⟩,
  ⟨pathSwitchAcknowledge, inSwitched ["UL NG-U UP TNL Information"], []⟩, ⟨pathSwitchAcknowledge, inSwitched ["Additional NG-U UP TNL Information"], []⟩,
  ⟨pathSwitchAcknowledge, inSwitched ["Redundant UL NG-U UP TNL Information"], [.supported]⟩, ⟨pathSwitchAcknowledge, inSwitched ["Additional Redundant NG-U UP TNL Information"], [.supported]⟩]

/-- For each PDU session, the NG-RAN node stores what the message of the core gives for it. -/
abbrev storesSessionIes : Rule Storing where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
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
    ⟨modify.request, inModify ["User Plane Failure Indication"], "failure of the NG-U tunnel", [.supported], none⟩,
    ⟨contextSetup.request, [setup.list, "PDU Session Expected UE Activity Behaviour"], "TS 23.501", [.supported], none⟩,
    ⟨handoverRequest, inHandover ["Redundant PDU Session Information"], "setup of the redundant user plane", [.supported], none⟩,
    ⟨handoverRequest, inHandover ["MBS Session Setup Request List"], "TS 23.247", [.supported], none⟩, ⟨handoverRequest, inHandover ["MBS Session Setup Request List"], "TS 38.300", [.supported], none⟩,
    ⟨pathSwitchAcknowledge, inSwitched ["Security Indication"], "TS 33.501", [], none⟩, ⟨pathSwitchAcknowledge, [pathSwitch.okList, "PDU Session Expected UE Activity Behaviour"], "TS 23.501", [.supported], none⟩,
    ⟨pathSwitchAcknowledge, inSwitched ["UL NG-U UP TNL Information"], "uplink termination point of the user plane data", [], none⟩,
    ⟨pathSwitchAcknowledge, inSwitched ["Additional NG-U UP TNL Information"], "uplink termination point of the user plane data", [], none⟩,
    ⟨pathSwitchAcknowledge, inSwitched ["Redundant UL NG-U UP TNL Information"], "uplink termination point of the user plane data for the redundant transmission", [.supported], none⟩,
    ⟨pathSwitchAcknowledge, inSwitched ["Additional Redundant NG-U UP TNL Information"], "uplink termination point of the user plane data", [.supported], none⟩]

/-- For each PDU session, the NG-RAN node uses what the message of the core gives for it, for what the text says. The Network Instance IE is used only if the Common Network Instance IE is absent. -/
abbrev usesSessionIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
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

/-- The addresses that the source side of a handover uses to send the data forwarded directly. -/
def sourceAddresses : List String := ["Source Transport Layer Address", "Source Node Transport Layer Address"]
/-- A QoS flow set up successfully, for the setup; one added or modified successfully, or any one, for the modification. -/
def flowStoreCases : List StoreCase :=
  flowStore ["TSC Traffic Characteristics"] [.supported] [.supported] ++ flowStore ["Redundant QoS Flow Indicator"] [.supported, .successful] [.supported] ++
  flowStore (qos ["QoS Monitoring Request"]) [.successful] [.successful] ++ flowStore (qos ["QoS Monitoring Reporting Frequency"]) [.successful] [.successful] ++
  flowStore (gbr ["Monitoring Request on Available Bitrate"]) [.supported, .successful] [.supported, .successful] ++
  flowStore (qos ["PDU Set QoS Parameters"]) [.supported] [.supported] ++ flowStore (qos ["Indication of Bitrate Adaptation"]) [.supported] [.supported] ++
  [⟨setup.request, inSetupFlow ["E-RAB ID"], [.successful]⟩, ⟨contextSetup.request, inSetupFlow (qos ["PDU Set QoS Parameters"]), [.supported]⟩,
    ⟨handoverRequest, inHandoverFlow (qos ["PDU Set QoS Parameters"]), [.supported]⟩, ⟨handoverRequest, inHandoverFlow (qos ["QoS Monitoring Request"]), [.successful]⟩, ⟨handoverRequest, inHandoverFlow (qos ["QoS Monitoring Reporting Frequency"]), [.successful]⟩] ++
  (sourceAddresses.map fun i => ⟨handoverRequest, inSourceContainer ["PDU Session Resource Information List", "QoS Flow Information List", i], [.supported, .aclApplies]⟩) ++
  ["CN Packet Delay Budget Downlink", "CN Packet Delay Budget Uplink", "Burst Arrival Time Downlink"].map fun i => ⟨pathSwitchAcknowledge, inSwitchedFlow [i], [.supported]⟩

/-- For a QoS flow, the NG-RAN node stores what the message of the core gives for it, in the place of what it had. -/
abbrev storesFlowIes : Rule Storing where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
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
    ⟨contextSetup.request, inSetupFlow (qos ["PDU Set QoS Parameters"]), "TS 23.501", [.supported], none⟩,
    ⟨modify.request, inModifyFlow ["Downlink TL Container"], "TS 29.585", [.supported], none⟩,
    ⟨release.request, [release.list, release.transfer, "QoS Flow Additional Information List", "Downlink TL Container"], "TS 29.585", [.supported], none⟩,
    ⟨handoverRequest, inHandoverFlow (qos ["PDU Set QoS Parameters"]), "TS 23.501", [.supported], none⟩, ⟨handoverRequest, inHandoverFlow (qos ["QoS Monitoring Request"]), "delay measurement and QoS monitoring", [.supported, .successful], none⟩,
    ⟨handoverRequest, inHandoverFlow (qos ["QoS Monitoring Reporting Frequency"]), "RAN part delay reporting", [.supported, .successful], none⟩, ⟨pathSwitchAcknowledge, inSwitchedFlow ["Alternative QoS Parameters Set List"], "TS 23.501", [.supported], none⟩] ++
  (sourceAddresses.map fun i => ⟨handoverRequest, inSourceContainer ["PDU Session Resource Information List", "QoS Flow Information List", i], "ACL functionality for direct data forwarding", [.supported, .aclApplies], none⟩) ++
  ["CN Packet Delay Budget Downlink", "CN Packet Delay Budget Uplink", "Burst Arrival Time Downlink"].map fun i => ⟨pathSwitchAcknowledge, inSwitchedFlow [i], "TS 23.502", [.supported], none⟩

/-- For a QoS flow, the NG-RAN node uses what the message of the core gives for it, for what the text says. -/
abbrev usesFlowIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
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

/-- In the Core Network Assistance Information for RRC INACTIVE IE. -/
def inAssistance (ie : String) : List String := ["Core Network Assistance Information for RRC INACTIVE", ie]
/-- In the MDT Configuration-NR IE. The MDT Mode IE of the MDT Configuration-EUTRA IE is an OCTET STRING of another specification: what is in it cannot be found here. -/
def inMdtNr (path : List String) : List String := "Trace Activation" :: "MDT Configuration" :: "MDT Configuration-NR" :: path
/-- The same case for several IEs, or several messages. -/
def storeAll (messages ies : List String) (when_ : List Circumstance) : List StoreCase := messages.flatMap fun m => ies.map fun i => ⟨m, [i], when_⟩
def useAll (messages ies : List String) (purpose : String) (when_ : List Circumstance) : List UseCase := messages.flatMap fun m => ies.map fun i => ⟨m, [i], purpose, when_, none⟩
/-- The IEs of the UE context whose content an INITIAL CONTEXT SETUP REQUEST or a UE CONTEXT MODIFICATION REQUEST gives, and that the node stores, or stores again, in both cases if it supports them. -/
def storedInBoth : List String := ["Core Network Assistance Information for RRC INACTIVE", "RRC Inactive Transition Report Request", "SRVCC Operation Possible", "NR V2X Services Authorized", "LTE V2X Services Authorized", "NR A2X Services Authorized", "LTE A2X Services Authorized",
  "5G ProSe Authorized", "IAB Authorized", "Mobile IAB Authorized", "Network Controlled Repeater Authorized", "Time Synchronisation Assistance Information", "UE Slice Maximum Bit Rate List", "Aerial UE Subscription Information"]
/-- The maximum bit rates for sidelink communication in network scheduled mode, with the service that each is for. -/
def sidelinkRates : List (String × String) := [("NR UE Sidelink Aggregate Maximum Bit Rate", "NR V2X"), ("LTE UE Sidelink Aggregate Maximum Bit Rate", "LTE V2X"), ("NR A2X UE PC5 Aggregate Maximum Bit Rate", "NR A2X"), ("LTE A2X UE PC5 Aggregate Maximum Bit Rate", "LTE A2X"),
  ("5G ProSe UE PC5 Aggregate Maximum Bit Rate", "5G ProSe")]
/-- The IEs of the Core Network Assistance Information that the text also asks to store by themselves. -/
def storedAssistance : List String := ["Paging Cause Indication for Voice Service", "PEIPS Assistance Information", "CN MT Communication Handling", "LP-WUSPS Assistance Information", "Further Extended UE Identity Index Value", "LP-WUS Disable Indication"]

/-- What the UE context management procedures (8.3) give to be stored. -/
def contextStoreCases : List StoreCase :=
  let first := contextSetup.request; let both := [first, modifyContext]
  storeAll both ["UE Aggregate Maximum Bit Rate", "UE Security Capabilities"] [] ++ [⟨first, ["Security Key"], []⟩, ⟨modifyContext, ["Security Key"], [.noEmergencyFallback]⟩] ++
  storeAll [first] ["Mobility Restriction List", "UE Radio Capability", "Index to RAT/Frequency Selection Priority"] [] ++
  storeAll both storedInBoth [.supported] ++ storeAll both ("Ranging and Sidelink Positioning Service Information" :: sidelinkRates.map (·.1)) [.supported, .authorized] ++
  storeAll [first] ["PC5 QoS Parameters", "A2X PC5 QoS Parameters", "5G ProSe PC5 QoS Parameters"] [.supported, .authorized] ++
  (both.flatMap fun m => storedAssistance.map fun i => ⟨m, inAssistance i, [.supported]⟩) ++
  storeAll [first] ["Management Based MDT PLMN List", "Redirection for Voice EPS Fallback", "Enhanced Coverage Restriction", "UE Differentiation Information", "UE User Plane CIoT Support Indicator", "Partially Allowed NSSAI", "AMF UE NGAP ID 2"] [.supported] ++
  [⟨first, inMdtNr ["Immediate MDT", "MDT Location Information"], [.supported]⟩, ⟨first, ["CE-mode-B Restricted"], [.supported, .coverageNotRestricted]⟩, ⟨modifyContext, ["New GUAMI"], []⟩, ⟨modifyContext, ["Management Based MDT PLMN Modification List"], [.supported]⟩] ++
  storeAll [establishment, informationTransfer] ["UE Radio Capability", "S-NSSAI", "Allowed NSSAI"] [] ++ storeAll [establishment, informationTransfer] ["Partially Allowed NSSAI", "UE Differentiation Information"] [.supported] ++
  [⟨establishment, ["NB-IoT UE Priority"], [.supported]⟩, ⟨informationTransfer, ["NB-IoT UE Priority"], []⟩, ⟨establishment, ["Enhanced Coverage Restriction"], [.supported]⟩, ⟨establishment, ["CE-mode-B Restricted"], [.supported, .coverageNotRestricted]⟩,
    ⟨suspendResponse, ["Security Context"], []⟩, ⟨resumeResponse, ["Security Context"], []⟩]

/-- What a HANDOVER REQUEST, with the container in it, and a PATH SWITCH REQUEST ACKNOWLEDGE (8.4) give to be stored. -/
def mobilityStoreCases : List StoreCase :=
  let h := handoverRequest; let p := pathSwitchAcknowledge; let both := [h, p]
  storeAll [h] ["UE Aggregate Maximum Bit Rate", "Mobility Restriction List", "UE Security Capabilities"] [] ++ storeAll both ["Security Context"] [] ++
  storeAll both ["Core Network Assistance Information for RRC INACTIVE", "RRC Inactive Transition Report Request", "Redirection for Voice EPS Fallback", "SRVCC Operation Possible", "Enhanced Coverage Restriction", "UE Differentiation Information",
    "UE User Plane CIoT Support Indicator", "Time Synchronisation Assistance Information", "Aerial UE Subscription Information", "Partially Allowed NSSAI", "AMF UE NGAP ID 2"] [.supported] ++
  (both.flatMap fun m => storedAssistance.map fun i => ⟨m, inAssistance i, [.supported]⟩) ++ storeAll both ["CE-mode-B Restricted"] [.supported, .coverageNotRestricted] ++
  storeAll [h] ["UE Slice Maximum Bit Rate List", "Management Based MDT PLMN List"] [.supported] ++
  [⟨traceStart, inMdtNr ["Immediate MDT", "MDT Location Information"], [.supported]⟩, ⟨h, inMdtNr ["Immediate MDT", "MDT Location Information"], [.supported]⟩, ⟨h, inSourceContainer ["UE History Information from UE"], [.supported]⟩, ⟨h, inSourceContainer ["Index to RAT/Frequency Selection Priority"], []⟩] ++
  (sourceAddresses.map fun i => ⟨h, inSourceContainer ["E-RAB Information List", i], [.supported, .aclApplies]⟩) ++
  storeAll [p] ["NR V2X Services Authorized", "LTE V2X Services Authorized", "NR A2X Services Authorized", "LTE A2X Services Authorized", "5G ProSe Authorized", "IAB Authorized", "Mobile IAB Authorized", "Management Based MDT PLMN Modification List"] [.supported] ++
  storeAll [p] ["Management Based MDT PLMN List"] [.noModificationList] ++ [⟨preparationFailure, inFailureContainer ["Cell CAG Information"], [.supported, .notCancelled]⟩] ++ storeAll [p] ("Ranging and Sidelink Positioning Service Information" :: sidelinkRates.map (·.1)) [.supported, .authorized]

def ueStoreCases : List StoreCase := contextStoreCases ++ mobilityStoreCases ++ [
  ⟨setup.request, ["UE Aggregate Maximum Bit Rate"], []⟩, ⟨downlinkNas, ["UE Aggregate Maximum Bit Rate"], []⟩, ⟨setup.request, ["UE Slice Maximum Bit Rate List"], [.supported]⟩, ⟨downlinkNas, ["Mobility Restriction List"], []⟩,
  ⟨downlinkNas, ["SRVCC Operation Possible"], [.supported]⟩, ⟨downlinkNas, ["Enhanced Coverage Restriction"], [.supported]⟩, ⟨downlinkNas, ["UE Differentiation Information"], [.supported]⟩,
  ⟨downlinkNas, ["CE-mode-B Restricted"], [.supported, .coverageNotRestricted]⟩, ⟨downlinkNas, ["UE Radio Capability"], []⟩, ⟨downlinkNas, ["Partially Allowed NSSAI"], [.supported]⟩, ⟨downlinkNas, ["Mobile IAB Authorized"], [.supported]⟩]

/-- The NG-RAN node stores in the UE context what the message gives about the UE, in the place of what it had. -/
abbrev storesUeIes : Rule Storing where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.6.2"⟩, ⟨"38.413", "8.3.10.2"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.7"⟩, ⟨"38.413", "8.6.2.2"⟩,
    ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.1.3"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "8.11.1.2"⟩]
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
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.6.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message ∈ ["DOWNLINK NAS TRANSPORT", "INITIAL CONTEXT SETUP REQUEST", "CONNECTION ESTABLISHMENT INDICATION", "HANDOVER REQUEST", "PATH SWITCH REQUEST ACKNOWLEDGE"] ∧ x.path = ["CE-mode-B Restricted"] ∧ Circumstance.coverageNotRestricted ∉ x.holds
  demands x := x.stored ≠ some x.received
  respected := ⟨downlinkNas, ["CE-mode-B Restricted"], [.supported], word "CE-mode-B Restricted" "restricted", none⟩
  broken := ⟨downlinkNas, ["CE-mode-B Restricted"], [.supported], word "CE-mode-B Restricted" "restricted", some (word "CE-mode-B Restricted" "restricted")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coverageRestrictionPrevails.watch : Watch coverageRestrictionPrevails where read := storingsOf (storeAll [downlinkNas, contextSetup.request, establishment, handoverRequest, pathSwitchAcknowledge] ["CE-mode-B Restricted"] [])

/-- What the UE context management procedures (8.3) give to be used; what a HANDOVER REQUEST or a PATH SWITCH REQUEST ACKNOWLEDGE gives as Core Network Assistance Information is used in the same way. The UE Radio Capability for Paging in the Core Network Assistance Information of an INITIAL CONTEXT SETUP REQUEST is first updated: see `actsOnContextRequest`. -/
def contextUseCases : List UseCase :=
  let first := contextSetup.request; let both := [first, modifyContext]; let assistance := "Core Network Assistance Information for RRC INACTIVE"
  let withAssistance := [first, modifyContext, handoverRequest, pathSwitchAcknowledge]
  let ofAssistance (ie purpose : String) (when_ : List Circumstance := []) : List UseCase := withAssistance.map fun m => ⟨m, inAssistance ie, purpose, .supported :: when_, none⟩
  -- both requests
  [⟨first, ["UE Aggregate Maximum Bit Rate"], "Non-GBR QoS flows", [], none⟩, ⟨modifyContext, ["UE Aggregate Maximum Bit Rate"], "all Non-GBR QoS flows", [], none⟩,
    ⟨first, ["Index to RAT/Frequency Selection Priority"], "TS 23.501", [], none⟩, ⟨modifyContext, ["Index to RAT/Frequency Selection Priority"], "TS 23.501", [.supported], none⟩,
    ⟨first, ["Security Key"], "security of the UE", [.securityNeeded, .keysApply], none⟩, ⟨modifyContext, ["Security Key"], "AS key re-keying", [.noEmergencyFallback], none⟩, ⟨modifyContext, ["UE Security Capabilities"], "security with the received keys", [], none⟩] ++
  useAll withAssistance [assistance] "RRC_INACTIVE state decision and RNA configuration" [.supported] ++ useAll withAssistance [assistance] "RAN paging" [.supported] ++
  ofAssistance "UE Specific DRX" "RAN paging" ++ ofAssistance "MICO Mode Indication" "UE configured with MICO mode" ++ ofAssistance "Expected UE Behaviour" "UE RRC state transition decision" ++ ofAssistance "E-UTRA Paging eDRX Information" "configuration of the RAN paging" ++
  ofAssistance "Extended UE Identity Index Value" "RAN paging" [.noFurtherExtendedIndex] ++ ([modifyContext, handoverRequest, pathSwitchAcknowledge].map fun m => ⟨m, inAssistance "UE Radio Capability for Paging", "RAN paging", [.supported], none⟩) ++ ofAssistance "MICO All PLMN" "registration area of the UE is the full PLMN" ++
  ofAssistance "NR Paging eDRX Information" "configuration of the RAN paging" ++ ofAssistance "Paging Cause Indication for Voice Service" "TS 38.300" ++ ofAssistance "PEIPS Assistance Information" "paging subgrouping" ++
  ofAssistance "Hashed UE Identity Index Value" "start point of the PTW" ++ ofAssistance "LP-WUSPS Assistance Information" "LP-WUS paging subgrouping" ++ ofAssistance "Further Extended UE Identity Index Value" "TS 38.304" ++ ofAssistance "LP-WUS Disable Indication" "disabling LP-WUS" ++
  useAll both ["SRVCC Operation Possible"] "TS 23.216" [.supported] ++ useAll both ["IAB Authorized"] "TS 38.401" [.supported] ++ useAll both ["PC5 QoS Parameters"] "TS 23.287" [.supported, .authorized] ++ useAll both ["A2X PC5 QoS Parameters"] "TS 23.256" [.supported, .authorized] ++
  useAll both ["5G ProSe PC5 QoS Parameters"] "TS 23.304" [.supported, .authorized] ++ (sidelinkRates.flatMap fun (i, service) => useAll both [i] (service ++ " sidelink communication in network scheduled mode") [.supported, .authorized]) ++
  useAll both ["UE Radio Capability ID", "Time Synchronisation Assistance Information"] "TS 23.501" [.supported] ++ useAll both ["UE Radio Capability ID"] "TS 23.502" [.supported] ++ useAll both ["QMC Configuration Information"] "QoE management" [.supported] ++
  useAll both ["UE Slice Maximum Bit Rate List"] "each S-NSSAI" [.supported] ++ useAll both ["Aerial UE Subscription Information"] "TS 38.300" [.supported] ++
  -- INITIAL CONTEXT SETUP REQUEST
  useAll [first] ["Mobility Restriction List"] "target of a mobility action" [] ++ useAll [first] ["Mobility Restriction List"] "selection of an SCG" [] ++ useAll [first] ["Mobility Restriction List"] "assignment of RNAs" [] ++
  useAll [first] ["5G ProSe Authorized"] "5G ProSe sidelink communication in network scheduled mode" [.supported] ++ useAll [first] ["Mobile IAB Authorized"] "mobile IAB-MT" [.supported] ++
  [⟨first, inMdtNr ["Immediate MDT", "MDT Location Information"], "requested MDT session", [.supported], none⟩, ⟨first, inMdtNr ["PNI-NPN Area Scope of MDT"], "MDT area scope in PNI-NPN areas", [.supported, .otherAreaScope], none⟩,
    ⟨first, inMdtNr ["PNI-NPN Based MDT"], "MDT area scope in PNI-NPN areas", [.supported, .pniNpnAreaScope], none⟩, ⟨first, inMdtNr ["Network Slice Area Scope of MDT"], "MDT area scope", [.supported, .notLoggedMdtOnly], none⟩] ++
  (["Immediate MDT", "Logged MDT"].flatMap fun mode => ["Bluetooth Measurement Configuration", "WLAN Measurement Configuration", "Sensor Measurement Configuration"].map fun i => ⟨first, inMdtNr [mode, i], "MDT Configuration", [.supported], none⟩) ++
  useAll [first] ["Redirection for Voice EPS Fallback"] "decision of EPS fallback for voice" [.supported] ++ useAll [first] ["UE User Plane CIoT Support Indicator"] "UE supports User Plane CIoT 5GS Optimisation" [.supported] ++
  useAll [first] ["Management Based MDT PLMN List"] "selection of the UE for management based MDT" [.supported] ++ useAll [first] ["AMF UE NGAP ID 2"] "subsequent Xn handovers" [.supported] ++
  useAll [first] ["Extended Connected Time", "UE Radio Capability for Paging"] "TS 23.501" [.supported] ++ useAll [first] ["AMF UE NGAP ID", "RAN UE NGAP ID"] "identification of the logical connection" [] ++
  -- UE CONTEXT MODIFICATION REQUEST
  [⟨modifyContext, ["Mobile IAB Authorized"], "no UE served by the mobile IAB node", [.supported, .mobileIabMt], some "not authorized"⟩] ++ useAll [modifyContext] ["QMC Deactivation"] "deactivation of QMC configurations" [.supported] ++
  useAll [modifyContext] ["Management Based MDT PLMN Modification List"] "selection of the UE for management based MDT" [.supported] ++ useAll [modifyContext] ["Network Controlled Repeater Authorized"] "configuring UE information" [.supported] ++
  -- INITIAL CONTEXT SETUP REQUEST, CONNECTION ESTABLISHMENT INDICATION and UE INFORMATION TRANSFER
  useAll [first, establishment] ["Enhanced Coverage Restriction"] "TS 23.501" [.supported] ++ useAll [first, establishment] ["CE-mode-B Restricted"] "TS 23.501" [.supported, .coverageNotRestricted] ++
  useAll [first, establishment] ["Old AMF"] "AMF from which the connection was redirected" [.noExtendedOldAmf] ++ useAll [first, establishment] ["Extended Old AMF"] "AMF from which the connection was redirected" [.supported] ++
  useAll [first, establishment, informationTransfer] ["Masked IMEISV"] "characteristics of the UE" [.supported] ++ useAll [first, establishment, informationTransfer] ["UE Differentiation Information", "Partially Allowed NSSAI"] "TS 23.501" [.supported] ++
  useAll [first, establishment, informationTransfer] ["Partially Allowed NSSAI"] "partially allowed network slices" [.supported] ++
  useAll [establishment, informationTransfer] ["S-NSSAI", "Allowed NSSAI"] "TS 23.501" [] ++ useAll [establishment] ["UE Radio Capability ID", "NB-IoT UE Priority"] "TS 23.501" [.supported] ++ useAll [establishment] ["UE Radio Capability ID"] "TS 23.502" [.supported] ++
  useAll [establishment] ["UE Radio Capability"] "TS 38.300" [] ++ useAll [informationTransfer] ["UE Radio Capability", "NB-IoT UE Priority"] "TS 23.501" [] ++ useAll [establishment] ["DL CP Security Information"] "forwarding to the UE" [] ++
  [⟨establishment, ["End Indication"], "no further NAS PDUs", [], some "no further data"⟩] ++
  -- UE CONTEXT RESUME RESPONSE and RAN PAGING REQUEST
  useAll [resumeResponse] ["Security Context"] "next suspend, resume or handover" [] ++ useAll [resumeResponse] ["Extended Connected Time"] "TS 23.501" [.supported] ++ useAll [ranPaging] ["Paging Policy Differentiation", "DL Signalling"] "RAN paging" [.supported]

/-- What a HANDOVER REQUEST, with the container in it, and a PATH SWITCH REQUEST ACKNOWLEDGE (8.4) give to be used. -/
def mobilityUseCases : List UseCase :=
  let h := handoverRequest; let p := pathSwitchAcknowledge; let both := [h, p]
  -- both messages
  useAll both ["Security Context", "New Security Context Indicator"] "TS 33.501" [] ++ useAll both ["Redirection for Voice EPS Fallback"] "decision of EPS fallback for voice" [.supported] ++ useAll both ["SRVCC Operation Possible"] "TS 23.216" [.supported] ++
  useAll both ["IAB Authorized"] "TS 38.401" [.supported] ++ useAll both ["Enhanced Coverage Restriction", "UE Differentiation Information", "UE Radio Capability ID", "Extended Connected Time", "Time Synchronisation Assistance Information", "Partially Allowed NSSAI"] "TS 23.501" [.supported] ++
  useAll both ["CE-mode-B Restricted"] "TS 23.501" [.supported, .coverageNotRestricted] ++ useAll both ["UE Radio Capability ID"] "TS 23.502" [.supported] ++ useAll both ["UE User Plane CIoT Support Indicator"] "UE supports User Plane CIoT 5GS Optimisation" [.supported] ++
  (sidelinkRates.flatMap fun (i, service) => useAll both [i] (service ++ " sidelink communication in network scheduled mode") [.supported, .authorized]) ++
  useAll both ["PC5 QoS Parameters"] "TS 23.287" [.supported, .authorized] ++ useAll both ["A2X PC5 QoS Parameters"] "TS 23.256" [.supported, .authorized] ++ useAll both ["5G ProSe PC5 QoS Parameters"] "TS 23.304" [.supported, .authorized] ++
  useAll both ["Aerial UE Subscription Information"] "TS 38.300" [.supported] ++ useAll both ["Partially Allowed NSSAI"] "partially allowed network slices" [.supported] ++ useAll both ["AMF UE NGAP ID 2"] "subsequent Xn handovers" [.supported] ++
  -- HANDOVER REQUEST
  useAll [h] ["Masked IMEISV"] "characteristics of the UE" [.supported] ++ useAll [h] ["UE Aggregate Maximum Bit Rate"] "all Non-GBR QoS flows" [] ++ useAll [h] ["UE Slice Maximum Bit Rate List"] "each S-NSSAI" [.supported] ++
  useAll [h] ["Mobility Restriction List"] "target of a mobility action" [] ++ useAll [h] ["Mobility Restriction List"] "selection of an SCG" [] ++ useAll [h] ["Mobility Restriction List"] "assignment of RNAs" [] ++
  useAll [h] ["NASC"] "towards the UE, as specified in TS 33.501" [] ++ useAll [h] ["IAB Authorized"] "handover for an IAB node" [.supported] ++ useAll [h] ["Mobile IAB Authorized"] "handover for a mobile IAB-node" [.supported] ++
  useAll [h] ["No PDU Session Indication"] "mobile IAB-MT without PDU sessions" [.supported, .mobileIabMt] ++ useAll [h] ["Management Based MDT PLMN List"] "selection of the UE for management based MDT" [.supported] ++ useAll [h] ["Target RAN Node ID"] "routing of the HANDOVER REQUEST" [.supported] ++
  -- written in 8.3.6.2, which names the HANDOVER REQUEST (38.413/16)
  useAll [h] ["Ranging and Sidelink Positioning Service Information"] "Ranging and Sidelink Positioning service" [.supported, .authorized] ++
  useAll [h] ["NR V2X Services Authorized", "LTE V2X Services Authorized", "NR A2X Services Authorized", "LTE A2X Services Authorized", "5G ProSe Authorized"] "services for which the UE is authorized" [.supported, .someAuthorized] ++
  ([h, traceStart].flatMap fun h => [⟨h, inMdtNr ["Immediate MDT", "MDT Location Information"], "requested MDT session", [.supported], none⟩, ⟨h, inMdtNr ["PNI-NPN Area Scope of MDT"], "MDT area scope in PNI-NPN areas", [.supported, .otherAreaScope], none⟩,
    ⟨h, inMdtNr ["PNI-NPN Based MDT"], "MDT area scope in PNI-NPN areas", [.supported, .pniNpnAreaScope], none⟩, ⟨h, inMdtNr ["Network Slice Area Scope of MDT"], "MDT area scope", [.supported, .notLoggedMdtOnly], none⟩] ++
  (["Immediate MDT", "Logged MDT"].flatMap fun mode => ["Bluetooth Measurement Configuration", "WLAN Measurement Configuration", "Sensor Measurement Configuration"].map fun i => ⟨h, inMdtNr [mode, i], "MDT Configuration", [.supported], none⟩)) ++
  -- the container in it
  [⟨h, inSourceContainer ["Index to RAT/Frequency Selection Priority"], "TS 23.501", [], none⟩, ⟨h, inSourceContainer ["UE History Information from UE"], "future handover preparations", [.supported], none⟩,
    ⟨h, inSourceContainer ["Source Node ID"], "whether a direct forwarding path is available", [.supported], none⟩, ⟨h, inSourceContainer ["Candidate Relay UE Information List"], "path switch to an indirect path", [.supported], none⟩,
    ⟨h, inSourceContainer ["QMC Configuration Information"], "QoE management", [.supported], none⟩, ⟨h, inSourceContainer ["Source SN to Target SN QMC Information"], "QoE management", [.supported], none⟩,
    ⟨h, inSourceContainer ["MBS Active Session Information Source to Target List"], "TS 23.247", [.supported, .mbsApplies], none⟩, ⟨h, inSourceContainer ["MBS Active Session Information Source to Target List"], "TS 38.300", [.supported, .mbsApplies], none⟩,
    ⟨h, inSourceContainer ["MBS Active Session Information Source to Target List", "MBS Area Session ID"], "MBS area session from which the UE is handed over", [], none⟩,
    ⟨h, inSourceContainer ["MBS Active Session Information Source to Target List", "MBS Service Area"], "setup of the MBS session resources", [.mbsApplies], none⟩] ++
  (sourceAddresses.map fun i => ⟨h, inSourceContainer ["E-RAB Information List", i], "ACL functionality for direct data forwarding", [.supported, .aclApplies], none⟩) ++
  [⟨h, inSourceContainer ["PDU Session Resource Information List", "DRBs to QoS Flows Mapping List", "DAPS Request Information"], "DAPS handover for the DRB", [], none⟩,
  -- HANDOVER COMMAND, with the container in it, and the messages with the status of the DRBs
    ⟨handoverCommand, ["NAS Security Parameters from NG-RAN"], "TS 33.501", [.notCancelled], none⟩, ⟨handoverCommand, inCommand ["Data Forwarding Response DRB List", "DL Forwarding UP TNL Information"], "forwarding of downlink data accepted for the DRB", [.intraSystem, .notCancelled], none⟩,
    ⟨handoverCommand, inCommand ["Data Forwarding Response E-RAB List"], "forwarding of downlink data accepted for the E-RABs", [.toEpsDirectly, .notCancelled], none⟩, ⟨handoverCommand, inCommand ["UL Forwarding UP TNL Information"], "forwarding of uplink data accepted for the QoS flows", [.notCancelled], none⟩,
    ⟨handoverCommand, inCommand ["QoS Flow Failed to Setup List"], "QoS flows that failed to be handed over", [.notCancelled], none⟩, ⟨handoverCommand, inCommand ["Additional DL Forwarding UP TNL Information"], "forwarding of the associated QoS flows", [.notCancelled], none⟩,
    ⟨handoverCommand, inCommand ["Data Forwarding Response DRB List", "UL Forwarding UP TNL Information"], "forwarding of uplink data requested for the DRB", [.notCancelled], none⟩,
    ⟨handoverCommand, inTargetContainer ["MBS Active Session Information Target to Source List", "Data Forwarding Response MRB List", "DL Forwarding UP TNL Information"], "data forwarding of the MRB", [.notCancelled], none⟩] ++
  (["12 bits", "18 bits"].flatMap fun bits => [⟨downlinkStatus, inStatus [bits, "DL COUNT Value"], "first downlink packet without a PDCP-SN", [.noFullConfiguration, .handoverPrepared], none⟩,
    ⟨downlinkEarlyStatus, ["Early Status Transfer Transparent Container", "First DL COUNT", "DRBs Subject To Early Status Transfer List", bits, "FIRST DL COUNT Value"], "COUNT of the first downlink SDU forwarded", [.handoverPrepared], none⟩]) ++
  -- PATH SWITCH REQUEST ACKNOWLEDGE
  [⟨p, ["UE Security Capabilities"], "TS 33.501", [], none⟩, ⟨p, ["Mobile IAB Authorized"], "no UE served by the mobile IAB node", [.supported, .mobileIabMt], some "not authorized"⟩,
    ⟨p, ["Management Based MDT PLMN List"], "selection of the UE for management based MDT", [.supported, .noModificationList], none⟩, ⟨p, ["Management Based MDT PLMN Modification List"], "selection of the UE for management based MDT", [.supported], none⟩]

def ueUseCases : List UseCase := contextUseCases ++ mobilityUseCases ++ [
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
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.1.4"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.3.6.2"⟩, ⟨"38.413", "8.3.10.2"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.3.14.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.7"⟩, ⟨"38.413", "9.2.5.2"⟩,
    ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.4"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.7.2"⟩, ⟨"38.413", "8.4.10.2"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "8.11.1.2"⟩, ⟨"38.413", "8.11.1.3"⟩]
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
  sources := [⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.11"⟩, ⟨"38.413", "9.2.5.2"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.message ∈ ["DOWNLINK NAS TRANSPORT", "INITIAL CONTEXT SETUP REQUEST", "CONNECTION ESTABLISHMENT INDICATION"] ∧ x.path = ["Old AMF"] ∧ Circumstance.noExtendedOldAmf ∉ x.holds
  demands x := x.used = none
  respected := ⟨downlinkNas, ["Old AMF"], [], word "Old AMF" "AMF2", "AMF from which the connection was redirected", none⟩
  broken := ⟨downlinkNas, ["Old AMF"], [], word "Old AMF" "AMF2", "AMF from which the connection was redirected", some (word "Old AMF" "AMF2")⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extendedOldAmfPrevails.watch : Watch extendedOldAmfPrevails where read := usesOf (useAll [downlinkNas, contextSetup.request, establishment] ["Old AMF"] "AMF from which the connection was redirected" [])

/-- An IE that the NG-RAN node ignores, whatever it would use it for, in all circumstances or unless this one holds.
From: 38.413 8.3.1.2, 38.413 8.3.1.4, 38.413 8.4.2.4, 38.413 9.2.2, 38.413 9.2.3 -/
structure IgnoreCase where
  message : String
  path : List String
  unless_ : Option Circumstance := none
deriving DecidableEq

def IgnoreCase.covers (c : IgnoreCase) (x : Use) : Bool := c.message == x.message && c.path == x.path && !c.unless_.any x.holds.contains

/-- Every act `uses` whose IE is one of these to be ignored; `others`: where else an IE of the same name can come from. -/
def usesToIgnore (cases : List IgnoreCase) (others : List UseCase) (es : List Event) : List (Nat × Use) := observe (fun m => match m.telling "uses" with
  | none => []
  | some (n, a) =>
    let mine := cases.filter fun c => some (c.path.getLastD "") == a.ies.head?.map (·.name)
    let others := others.filter fun c => c.purpose == a.detail && some (c.path.getLastD "") == a.ies.head?.map (·.name)
    if mine.isEmpty then [] else match m.received n false a (mine.map (fun c => (c.message, c.path)) ++ others.map fun c => (c.message, c.path)) with
      | none => []
      | some (s, path, i) => [⟨s.message.name, path, m.circumstances n s path a.session a.flow (some i) (mine.filterMap (·.unless_)), i, a.detail, if a.yes then a.ies.head? else none⟩]) es

def ignoreCases : List IgnoreCase :=
  let first := contextSetup.request; let both := [first, modifyContext, handoverRequest, pathSwitchAcknowledge]
  ⟨first, ["Security Key"], some .keysApply⟩ :: ⟨pathSwitchAcknowledge, ["Management Based MDT PLMN List"], some .noModificationList⟩ ::
  ([first, handoverRequest, traceStart].flatMap fun m => [⟨m, ["Trace Activation", "Interfaces to Trace"], some .notMdtOnly⟩, ⟨m, ["Trace Activation", "Trace Depth"], some .notMdtOnly⟩,
    ⟨m, inMdtNr ["PNI-NPN Area Scope of MDT"], some .otherAreaScope⟩, ⟨m, inMdtNr ["Network Slice Area Scope of MDT"], some .notLoggedMdtOnly⟩]) ++
  (both.flatMap fun m => [⟨m, inAssistance "TAI List for RRC Inactive", some .noMicoAllPlmn⟩, ⟨m, inAssistance "Extended UE Identity Index Value", some .noFurtherExtendedIndex⟩]) ++
  (both.flatMap fun m => authorizedBy.map fun (i, _) => ⟨m, [i], some .authorized⟩) ++
  ["S-NSSAI", "Allowed NSSAI", "Partially Allowed NSSAI"].map fun i => ⟨amfRelocation, [i], none⟩

/-- The NG-RAN node ignores: the Security Key IE if the UE only has the EIA0 or NIA0 algorithm and the node allows it; what to trace and how deep, for MDT only; the PNI-NPN Area Scope of MDT IE if the Area Scope of MDT IE is "PNI-NPN Based MDT" or "PLMN wide";
the Network Slice Area Scope of MDT IE for "Logged MDT only"; the TAI List for RRC Inactive IE with the MICO All PLMN IE; the Extended UE Identity Index Value IE with the Further Extended one; what applies only to a UE authorized for a service, if it is not;
the Management Based MDT PLMN List IE with the Management Based MDT PLMN Modification List IE; the network slices of an AMF CP RELOCATION INDICATION. -/
abbrev ignoresContextIes : Rule Use where
  sources := [⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.1.4"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "9.2.2.1"⟩, ⟨"38.413", "9.2.2.7"⟩, ⟨"38.413", "9.2.2.12"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.2.4"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "9.2.3.4"⟩, ⟨"38.413", "9.2.3.9"⟩, ⟨"38.413", "9.3.1.15"⟩, ⟨"38.413", "9.3.1.169"⟩, ⟨"38.413", "8.11.1.2"⟩, ⟨"38.413", "8.11.1.3"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := ∃ c ∈ ignoreCases, c.covers x = true
  demands x := x.used = none
  respected := ⟨amfRelocation, ["S-NSSAI"], [], slice1, "TS 23.501", none⟩
  broken := ⟨contextSetup.request, ["Security Key"], [.securityNeeded], num "Security Key" 1, "security of the UE", some (num "Security Key" 1)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresContextIes.watch : Watch ignoresContextIes where read := usesToIgnore ignoreCases ueUseCases

/-! ## NG-RAN node: what it may use -/

def permittedUseCases : List UseCase :=
  let whole := "whether the setup is performed unconditionally and immediately"; let arp (x : String) := inSetupFlow (qos ["Allocation and Retention Priority", x])
  ([setup.request, release.request, modify.request, modifyContext, downlinkNas].map fun m => ⟨m, ["RAN Paging Priority"], "priority for paging in RRC_INACTIVE", [], none⟩) ++
  [⟨setup.request, inSetupFlow (qos ["Additional QoS Flow Information"]), "DRB allocation", [], none⟩, ⟨setup.request, arp "Priority Level", whole, [], none⟩, ⟨setup.request, arp "Pre-emption Capability", whole, [], none⟩, ⟨setup.request, arp "Pre-emption Vulnerability", whole, [], none⟩,
    ⟨setup.request, inSetup ["Redundant PDU Session Information", "PDU Session Pair ID"], "identifying the paired PDU sessions", [], none⟩, ⟨downlinkNas, ["Target NSSAI Information"], "TS 23.501", [], none⟩,
    ⟨contextSetup.request, ["Target NSSAI Information"], "TS 23.501", [], none⟩, ⟨contextSetup.request, ["CN Assisted RAN Parameters Tuning"], "TS 23.501", [], none⟩, ⟨modifyContext, ["CN Assisted RAN Parameters Tuning"], "TS 23.501", [], none⟩,
    ⟨modifyContext, ["Emergency Fallback Indicator", "Emergency Service Target CN"], "mobility actions for emergency service fallback", [.supported], none⟩,
    ⟨handoverRequest, ["CN Assisted RAN Parameters Tuning"], "TS 23.501", [], none⟩, ⟨pathSwitchAcknowledge, ["CN Assisted RAN Parameters Tuning"], "TS 23.501", [], none⟩,
    ⟨handoverRequest, inHandover ["Redundant PDU Session Information", "PDU Session Pair ID"], "identifying the paired PDU sessions", [], none⟩, ⟨handoverRequest, inSourceContainer ["SgNB UE X2AP ID"], "internal forwarding", [.fromEutranDirectly], none⟩,
    ⟨handoverRequest, inSourceContainer ["UE Context Reference at Source"], "identifying an existing UE", [], none⟩, ⟨handoverRequest, inSourceContainer ["Time Based Handover Information"], "allocation of resources for the incoming handover", [], none⟩,
    ⟨handoverCommand, inTargetContainer ["MBS Active Session Information Target to Source List", "Data Forwarding Response MRB List", "MRB Progress Information"], "when to stop data forwarding", [.notCancelled], none⟩,
    ⟨downlinkStatus, inStatus ["12 bits", "Receive Status of UL PDCP SDUs"], "Status Report to the UE", [.noFullConfiguration, .handoverPrepared], none⟩, ⟨downlinkStatus, inStatus ["18 bits", "Receive Status of UL PDCP SDUs"], "Status Report to the UE", [.noFullConfiguration, .handoverPrepared], none⟩] ++
  ([contextSetup.request, handoverRequest].flatMap fun m => [⟨m, inMdtNr ["Signalling Based MDT PLMN List"], "propagation of the MDT Configuration", [], none⟩,
    ⟨m, ["Trace Activation", "MDT Configuration", "MDT Configuration-EUTRA", "Signalling Based MDT PLMN List"], "propagation of the MDT Configuration", [], none⟩]) ++
  (["MDT Configuration-NR", "MDT Configuration-EUTRA"].map fun c => ⟨traceStart, ["Trace Activation", "MDT Configuration", c, "Signalling Based MDT PLMN List"], "propagation of the MDT Configuration", [.given (.is ["Trace Activation", "MDT Configuration", c, "MDT Activation"] ["Immediate MDT only", "Logged MDT only"])], none⟩) ++
  [contextSetup.request, modifyContext].map fun m => ⟨m, ["QMC Configuration Information", "UE Application Layer Measurement Information List", "UE Application Layer Measurement Configuration Information", "Assistance Information for QoE Measurement"],
    "reporting of application layer measurement when overloaded", [], none⟩

/-- The NG-RAN node may use these IEs, for what the text says. -/
abbrev mayUseIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.3.1.2"⟩, ⟨"38.413", "8.3.4.2"⟩, ⟨"38.413", "8.6.2.2"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.4.7.2"⟩, ⟨"38.413", "8.11.1.2"⟩]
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
    ⟨initialUe, ["NPN Access Information"], "TS 23.501", [.supported, .pniNpn], none⟩, ⟨initialUe, ["RedCap Indication"], "TS 23.501", [.supported], none⟩, ⟨initialUe, ["eRedCap Indication"], "TS 23.501", [.supported], none⟩,
    ⟨releaseRequest, ["PDU Session Resource List"], "TS 23.502", [], none⟩, ⟨releaseRequest, ["GW Context Release Indication"], "UE context may be released", [.supported], none⟩, ⟨releaseComplete, ["PDU Session Resource List"], "TS 23.502", [], none⟩,
    ⟨releaseComplete, ["User Location Information"], "TS 23.502", [], none⟩, ⟨inactiveReport, ["RRC State"], "actions for the RRC state", [], none⟩, ⟨ranRelocation, ["UL CP Security Information"], "authentication of the request", [], none⟩,
    ⟨resumeRequest, ["Suspend Request Indication"], "immediate transition to RRC IDLE with Suspend", [.supported], none⟩, ⟨mtRequest, ["HLCom Activate", "NR Paging Long eDRX Information for RRC INACTIVE"], "MT communication handling", [], none⟩] ++
  useAll [suspendRequest, resumeRequest] ["User Location Information"] "TS 23.501" [.supported] ++ useAll [releaseComplete, suspendRequest, resumeRequest] ["Paging Assistance Data for CE Capable UE"] "subsequent paging" [.supported] ++
  useAll [handoverAcknowledge, pathSwitchRequest] ["RedCap Indication", "eRedCap Indication"] "UE previously served by an E-UTRA cell" [.supported] ++ useAll [handoverAcknowledge, pathSwitchRequest] ["RedCap Indication", "eRedCap Indication"] "TS 23.501" [.supported] ++
  [⟨handoverRequired, ["Direct Forwarding Path Availability"], "TS 23.502", [], none⟩, ⟨handoverAcknowledge, ["NPN Access Information"], "target cell and serving PLMN of the UE", [.fromEutran], none⟩, ⟨handoverAcknowledge, ["NPN Access Information"], "TS 23.501", [.fromEutran], none⟩,
    ⟨pathSwitchRequest, ["RRC Resume Cause"], "TS 23.502", [.supported, .ngEnb], none⟩, ⟨pathSwitchRequest, ["PDU Session Resource Failed to Setup List"], "TS 23.502", [], none⟩]

/-- The AMF uses what the NG-RAN node sends, for what the text says. -/
abbrev amfUsesIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.3.2.2"⟩, ⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.5.2"⟩, ⟨"38.413", "8.3.8.2"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.12.2"⟩, ⟨"38.413", "8.3.13.2"⟩, ⟨"38.413", "8.6.1.2"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ∃ c ∈ amfUseCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨setup.response, ["User Location Information"], [], location, "TS 23.501", some location⟩
  broken := ⟨initialUe, ["EDT Session"], [.supported, .ngEnb], word "EDT Session" "true", "EDT session initiated by the UE", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUsesIes.watch : Watch amfUsesIes where read := usesOf amfUseCases

def recommendedCells : String := "Information on Recommended Cells and RAN Nodes for Paging"
def amfStoreCases : List StoreCase := storeAll [releaseComplete, suspendRequest, resumeRequest] [recommendedCells, "Paging Assistance Data for CE Capable UE"] [.supported]

/-- The AMF stores what the NG-RAN node gives for paging when it releases, suspends or resumes the UE context. -/
abbrev amfStoresIes : Rule Storing where
  sources := [⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.12.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := ∃ c ∈ amfStoreCases, c.covers x = true
  demands x := x.stored = some x.received
  respected := ⟨releaseComplete, [recommendedCells], [.supported], num recommendedCells 1, some (num recommendedCells 1)⟩
  broken := ⟨suspendRequest, [recommendedCells], [.supported], num recommendedCells 1, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStoresIes.watch : Watch amfStoresIes where read := storingsOf amfStoreCases

def amfPermittedCases : List UseCase := useAll [releaseComplete, suspendRequest, resumeRequest] [recommendedCells] "subsequent paging" []

/-- The AMF may use the recommended cells and RAN nodes for subsequent paging. -/
abbrev amfMayUseIes : Rule Use where
  sources := [⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.3.12.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := ∃ c ∈ amfPermittedCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨releaseComplete, [recommendedCells], [], num recommendedCells 1, "subsequent paging", some (num recommendedCells 1)⟩
  broken := ⟨releaseComplete, [recommendedCells], [], num recommendedCells 1, "subsequent paging", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayUseIes.watch : Watch amfMayUseIes where read := usesOf amfPermittedCases

/-! ## SMF -/

def smfUseCases : List UseCase :=
  let inOk (p : SessionProcedure) (x : String) := [p.okList, p.okTransfer, x]; let inAsked (x : String) := [indication.list, indication.transfer, x]
  let ecn := "ECN Marking or Congestion Information Reporting Status"; let ecnFor := "whether ECN marking or congestion information reporting is active"; let node := "Global RAN Node ID of Secondary NG-RAN Node"; let rat := "Secondary RAT Usage Information"
  let inSwitch (x : String) := [pathSwitch.list, pathSwitch.transfer, x]; let index := "Current QoS Parameters Set Index"; let currently := "currently fulfilled QoS parameters set"
  [⟨setup.response, inOk setup ecn, ecnFor, [.supported], none⟩, ⟨modify.response, inOk modify ecn, ecnFor, [.supported], none⟩, ⟨indication.request, inAsked ecn, ecnFor, [.supported], none⟩,
    ⟨setup.response, inOk setup node, "TS 23.501", [.supported], none⟩, ⟨indication.request, inAsked node, "TS 23.501", [.supported], none⟩,
    ⟨setup.response, inOk setup "PDU Set based Handling Indicator", "TS 23.501", [.supported], none⟩, ⟨modify.response, inOk modify "PDU Set based Handling Indicator", "TS 23.501", [.supported], none⟩,
    ⟨setup.response, inOk setup "MBS Support Indicator", "TS 23.247", [.supported], none⟩, ⟨modify.response, inOk modify "MBS Support Indicator", "TS 23.247", [.supported], none⟩,
    ⟨release.response, inOk release rat, "TS 23.502", [], none⟩, ⟨modify.response, inOk modify rat, "TS 23.502", [], none⟩, ⟨indication.request, inAsked rat, "TS 23.502", [], none⟩,
    ⟨notify.request, [notify.list, notify.transfer, rat], "TS 23.502", [], none⟩, ⟨notify.request, [notify.failedList, notify.failedTransfer, rat], "TS 23.502", [], none⟩,
    ⟨modify.response, inOk modify "User Plane Failure Indication Report", "TS 23.527", [.supported], none⟩,
    ⟨notify.request, [notify.failedList, notify.failedTransfer, "User Plane Error Indicator"], "release due to a GTP-U Error Indication", [.supported], some "GTP-U Error Indication Received"⟩,
    ⟨releaseComplete, ["PDU Session Resource List", release.okTransfer, rat], "TS 23.502", [], none⟩, ⟨"SECONDARY RAT DATA USAGE REPORT", ["PDU Session Resource Secondary RAT Usage List", "Secondary RAT Data Usage Report Transfer", rat], "TS 23.502", [], none⟩, ⟨suspendRequest, ["PDU Session Resource Suspend List", "UE Context Suspend Request Transfer", "Suspend Indicator"], "PDU session considered as suspended", [.supported], none⟩,
    ⟨preparation.request, [preparation.list, preparation.transfer, "Direct Forwarding Path Availability"], "TS 23.502", [], none⟩,
    ⟨handover.response, inOk handover node, "TS 23.501", [.supported], none⟩, ⟨handover.response, inOk handover ecn, ecnFor, [.supported], none⟩, ⟨handover.response, inOk handover "MBS Support Indicator", "TS 23.247", [.supported], none⟩,
    ⟨pathSwitch.request, inSwitch "QoS Flow Accepted List", "TS 23.502", [], none⟩, ⟨pathSwitch.request, inSwitch "User Plane Security Information", "TS 33.501", [], none⟩, ⟨pathSwitch.request, inSwitch node, "TS 23.501", [.supported], none⟩,
    ⟨pathSwitch.request, inSwitch "PDU Set based Handling Indicator", "TS 23.501", [.supported], none⟩, ⟨pathSwitch.request, inSwitch "MBS Support Indicator", "TS 23.247", [.supported], none⟩, ⟨pathSwitch.request, inSwitch ecn, ecnFor, [.supported], none⟩] ++
  [handover.okList :: handover.okTransfer :: ["QoS Flow Setup Response List", index]].map (⟨handover.response, ·, currently, [], none⟩) ++ [pathSwitch.list :: pathSwitch.transfer :: ["QoS Flow Accepted List", index]].map (⟨pathSwitch.request, ·, currently, [], none⟩)

/-- The SMF uses what the NG-RAN node sends it through the AMF, for what the text says. -/
abbrev smfUsesIes : Rule Use where
  sources := [⟨"38.413", "8.2.1.2"⟩, ⟨"38.413", "8.2.2.2"⟩, ⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.4.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.3.3.2"⟩, ⟨"38.413", "8.3.11.2"⟩, ⟨"38.413", "8.4.1.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩, ⟨"38.413", "8.15.1.2"⟩]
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
  let admitted (path : List String) := handover.okList :: handover.okTransfer :: path; let switching (path : List String) := pathSwitch.list :: pathSwitch.transfer :: path
  [⟨modify.response, inOk "DL NG-U UP TNL Information", "new DL transport layer address", [], none⟩, ⟨modify.response, inOk "Additional NG-U UP TNL Information", "new DL transport layer address", [.supported], none⟩,
    ⟨modify.response, inOk "Additional Redundant NG-U UP TNL Information", "new DL transport layer address for the redundant transmission", [.supported], none⟩,
    ⟨indication.request, inAsked "DL QoS Flow per TNL Information", ofFlows, [.successful], none⟩, ⟨indication.request, inAsked "Additional DL QoS Flow per TNL Information", ofFlows, [.supported], none⟩,
    ⟨indication.request, inAsked "Redundant DL QoS Flow per TNL Information", ofFlows ++ " for the redundant transmission", [.supported], none⟩,
    ⟨indication.request, inAsked "Additional Redundant DL QoS Flow per TNL Information", ofFlows ++ " for the redundant transmission", [.supported], none⟩,
    ⟨indication.request, inAsked "Security Result", "security status of the PDU session", [], none⟩,
    -- 8.4.2.2, for an intra-system handover, and 8.4.4.2
    ⟨handover.response, admitted ["Additional DL UP TNL Information for HO List", "Additional DL NG-U UP TNL Information"], "downlink termination point of the associated QoS flows", [.intraSystem], none⟩,
    ⟨handover.response, admitted ["Additional DL UP TNL Information for HO List", "Additional DL Forwarding UP TNL Information"], "forwarding tunnel of the associated QoS flows", [.intraSystem], none⟩,
    ⟨handover.response, admitted ["Additional UL Forwarding UP TNL Information"], "termination points of the uplink forwarding tunnels", [.intraSystem], none⟩,
    ⟨pathSwitch.request, switching ["DL NG-U TNL Information Reused"], "DL TNL information reused", [.supported], some "true"⟩,
    ⟨pathSwitch.request, switching ["Redundant DL NG-U TNL Information Reused"], "DL transport layer address for the redundant transmission", [.supported], none⟩]

/-- The SMF takes the transport layer addresses that the NG-RAN node gives as the new ones, or those of the forwarding tunnels, or as reused, and the Security Result as the new security status. -/
abbrev smfTakesNewValues : Rule Use where
  sources := [⟨"38.413", "8.2.3.2"⟩, ⟨"38.413", "8.2.5.2"⟩, ⟨"38.413", "8.4.2.2"⟩, ⟨"38.413", "8.4.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ∃ c ∈ smfAddressCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨modify.response, [modify.okList, modify.okTransfer, "DL NG-U UP TNL Information"], [], num "DL NG-U UP TNL Information" 200, "new DL transport layer address", some (num "DL NG-U UP TNL Information" 200)⟩
  broken := ⟨modify.response, [modify.okList, modify.okTransfer, "DL NG-U UP TNL Information"], [], num "DL NG-U UP TNL Information" 200, "new DL transport layer address", some (num "DL NG-U UP TNL Information" 199)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTakesNewValues.watch : Watch smfTakesNewValues where read := usesOf smfAddressCases true

def smfPermittedCases : List UseCase := ["Additional DL QoS Flow per TNL Information", "Additional Redundant DL QoS Flow per TNL Information"].map fun i =>
  ⟨pathSwitch.request, [pathSwitch.list, pathSwitch.transfer, i], "downlink termination point of the associated QoS flows" ++ if i == "Additional DL QoS Flow per TNL Information" then "" else " for the redundant transmission", [], none⟩

/-- The SMF may use the further DL transport layer addresses of a PATH SWITCH REQUEST as the downlink termination points of the associated QoS flows, for a PDU session split in different tunnels. -/
abbrev smfMayUseIes : Rule Use where
  sources := [⟨"38.413", "8.4.4.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ∃ c ∈ smfPermittedCases, c.covers x = true
  demands x := x.used = some x.received
  respected := ⟨pathSwitch.request, [pathSwitch.list, pathSwitch.transfer, "Additional DL QoS Flow per TNL Information"], [], num "Additional DL QoS Flow per TNL Information" 1, "downlink termination point of the associated QoS flows", some (num "Additional DL QoS Flow per TNL Information" 1)⟩
  broken := ⟨pathSwitch.request, [pathSwitch.list, pathSwitch.transfer, "Additional DL QoS Flow per TNL Information"], [], num "Additional DL QoS Flow per TNL Information" 1, "downlink termination point of the associated QoS flows", none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayUseIes.watch : Watch smfMayUseIes where read := usesOf smfPermittedCases true

/-! Every purpose used here is listed in the vocabulary, for this IE. -/
example : ∀ c ∈ sessionUseCases ++ flowUseCases ++ ueUseCases ++ permittedUseCases ++ amfUseCases ++ amfPermittedCases ++ smfUseCases ++ smfAddressCases ++ smfPermittedCases, (purposes.any fun (p, l) => p == c.purpose && l.contains (c.path.getLastD "")) = true := by decide +kernel
/-! So is every IE that a node has to support for one of these cases. -/
example : ((sessionUseCases ++ flowUseCases ++ ueUseCases ++ permittedUseCases ++ amfUseCases ++ amfPermittedCases ++ smfUseCases ++ smfAddressCases ++ smfPermittedCases).all fun c => !c.when_.contains .supported || supportable.any (·.2.contains (supportName c.path))) = true := by decide +kernel
example : ((sessionStoreCases ++ flowStoreCases ++ ueStoreCases ++ amfStoreCases).all fun c => !c.when_.contains .supported || supportable.any (·.2.contains (supportName c.path))) = true := by decide +kernel

example : (ignoreCases.all fun c => purposes.any (·.2.contains (c.path.getLastD "")) || c.message == amfRelocation) = true := by decide +kernel

end FiveG.Ngap
