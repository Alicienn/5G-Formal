import FiveG.Ngap.WireMessages
import FiveG.Ngap.Transport

/-! NGAP between the AMF and an access network node of non-3GPP access (29.413 5): an N3IWF for untrusted access, a TNGF for trusted access, a TWIF for trusted WLAN access, a W-AGF for wireline access. Which procedures and messages of 38.413 they use, which IEs their receiver ignores, what other IEs then mean, and what a node does with a message that is not for them.
`nodeAccess` says which node is one of these. The rules of 38.413 apply to it as to any NG-RAN node, except where a rule here says otherwise. -/
namespace FiveG.Ngap

/-- The nodes of non-3GPP access that speak NGAP. -/
def accessKinds : List String := ["N3IWF", "TNGF", "TWIF", "W-AGF"]
/-- Which one this node is, if it is one. -/
def Moment.accessOf (m : Moment) (n : String) : Option String := accessKinds.find? fun k => m.supports n ("non-3GPP access of a " ++ k)

/-! ## 5.1 and 5.2: the procedures and the messages -/

/-- The messages that every node of non-3GPP access exchanges with the AMF. -/
def accessMessages : List String := [setup.request, setup.response, release.request, release.response, modify.request, modify.response, notify.request, contextSetup.request, contextSetup.response, contextSetupFailed.response, releaseRequest, releaseCommand,
  releaseComplete, modifyContext, contextModified, contextNotModified, initialUe, downlinkNas, uplinkNas, nonDelivery, rerouteNas, setupNg, "NG SETUP RESPONSE", "NG SETUP FAILURE", ranUpdate, "RAN CONFIGURATION UPDATE ACKNOWLEDGE", "RAN CONFIGURATION UPDATE FAILURE",
  amfUpdate, "AMF CONFIGURATION UPDATE ACKNOWLEDGE", "AMF CONFIGURATION UPDATE FAILURE", resetNg, resetAcknowledge, "ERROR INDICATION", "AMF STATUS INDICATION", "OVERLOAD START", "OVERLOAD STOP", "UE TNLA BINDING RELEASE REQUEST"]
/-- Those that only an N3IWF exchanges with the AMF. -/
def traceMessages : List String := [traceStart, "TRACE FAILURE INDICATION", "DEACTIVATE TRACE"]
/-- The message is one of those listed for this access. -/
def isForAccess (access message : String) : Bool := accessMessages.contains message || (access == "N3IWF" && traceMessages.contains message)

/-- A message between the AMF and a node of non-3GPP access of this kind.
From: 29.413 5.2 -/
structure AccessMessage where
  access : String
  message : String
deriving DecidableEq

/-- Between the AMF and a node of non-3GPP access, only the listed procedures of NGAP are used, with their messages; the trace procedures only if the node is an N3IWF. -/
abbrev usesProceduresOfItsAccess : Rule AccessMessage where
  sources := [⟨"29.413", "5.1"⟩, ⟨"29.413", "5.2"⟩]
  strength := .must
  actors := ["AMF", "N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := x.access ∈ accessKinds
  demands x := isForAccess x.access x.message = true
  respected := ⟨"N3IWF", traceStart⟩
  broken := ⟨"W-AGF", traceStart⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The kind of access of one of the two nodes of a message. -/
def Moment.accessAt (m : Moment) (s : SentMessage) : Option String := (m.accessOf s.source).orElse fun _ => m.accessOf s.target
def usesProceduresOfItsAccess.watch : Watch usesProceduresOfItsAccess where
  read := observe fun m => match m.anySending with
    | some s => (m.accessAt s).toList.map (⟨·, s.message.name⟩)
    | none => []

/-- Whether a node of non-3GPP access behaves, in a procedure, as an NG-RAN node.
From: 29.413 5.1 -/
structure RanBehaviour where
  access : String
  asRanNode : Bool
deriving DecidableEq

/-- In the procedures that it uses with the AMF, the node of non-3GPP access behaves as 38.413 clause 8 says of the NG-RAN node, with the changes of 5.3. -/
abbrev behavesAsRanNode : Rule RanBehaviour where
  sources := [⟨"29.413", "5.1"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := x.access ∈ accessKinds
  demands x := x.asRanNode = true
  respected := ⟨"TNGF", true⟩
  broken := ⟨"TNGF", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def behavesAsRanNode.watch : Watch behavesAsRanNode where
  read := observe fun m => (m.told "acts as an NG-RAN node").flatMap fun (n, a, _) => (m.accessOf n).toList.map (⟨·, a.yes⟩)

/-- The reference point that a node of non-3GPP access reads where 38.413 clause 8 says Uu.
From: 29.413 5.1 -/
structure UuReading where
  access : String
  readAs : String
deriving DecidableEq

/-- What 38.413 clause 8 says of Uu should be read as said of the Y2 reference point of TS 23.501. -/
abbrev readsUuAsY2 : Rule UuReading where
  sources := [⟨"29.413", "5.1"⟩]
  strength := .should
  actors := ["N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := x.access ∈ accessKinds
  demands x := x.readAs = "Y2"
  respected := ⟨"N3IWF", "Y2"⟩
  broken := ⟨"N3IWF", "Uu"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsUuAsY2.watch : Watch readsUuAsY2 where
  read := observe fun m => (m.told "reads Uu as").flatMap fun (n, a, _) => (m.accessOf n).toList.map (⟨·, a.detail⟩)

/-! ## 5.3: the IEs that the receiver ignores -/

/-- IEs that their receiver ignores: the messages; the IEs, each alone or after the IE that includes it; and the kinds of access for which these are not to be ignored.
From: 29.413 5.3 -/
structure IgnoredIes where
  messages : List String
  ies : List (List String)
  exceptFor : List String
deriving DecidableEq

/-- What 5.3 lists, the same message by message: the IEs that several messages have are written once. A program wrote this list from the text, which calls the Core Network Assistance Information for RRC INACTIVE by the first words of its name in one place. -/
def ignoredIes : List IgnoredIes := [
  ⟨[setup.request, release.request, modify.request, modifyContext, downlinkNas], [["RAN Paging Priority"]], []⟩,
  ⟨[setup.request, contextSetup.request, modifyContext, downlinkNas], [["UE Aggregate Maximum Bit Rate"]], ["N3IWF", "TNGF", "TWIF"]⟩,
  ⟨[setup.request, modify.request, contextSetup.request], [["QoS Flow Level QoS Parameters", "Notification Control"], ["QoS Flow Level QoS Parameters", "Alternative QoS Parameters Set List"]], []⟩,
  ⟨[setup.request, contextSetup.request, modifyContext], [["UE Slice Maximum Bit Rate List"]], []⟩,
  ⟨[contextSetup.request, modifyContext], [["Core Network Assistance Information for RRC INACTIVE"], ["Emergency Fallback Indicator"], ["RRC Inactive Transition Report Request"], ["CN Assisted RAN Parameters Tuning"], ["IAB Authorized"], ["NR V2X Services Authorized"], ["LTE V2X Services Authorized"], ["NR UE Sidelink Aggregate Maximum Bit Rate"], ["LTE UE Sidelink Aggregate Maximum Bit Rate"], ["PC5 QoS Parameters"], ["UE Security Capabilities"], ["Time Synchronisation Assistance Information"], ["QMC Configuration Information"], ["5G ProSe Authorized"], ["5G ProSe UE PC5 Aggregate Maximum Bit Rate"], ["Network Controlled Repeater Authorized"], ["Aerial UE Subscription Information"], ["NR A2X Services Authorized"], ["LTE A2X Services Authorized"], ["NR A2X UE PC5 Aggregate Maximum Bit Rate"], ["LTE A2X UE PC5 Aggregate Maximum Bit Rate"], ["A2X PC5 QoS Parameters"], ["5G ProSe PC5 QoS Parameters"]], []⟩,
  ⟨[contextSetup.request], [["Trace Activation"]], ["N3IWF"]⟩,
  ⟨[contextSetup.request, downlinkNas], [["Mobility Restriction List"], ["UE Radio Capability"], ["Enhanced Coverage Restriction"], ["Extended Connected Time"], ["UE Differentiation Information"], ["CE-mode-B Restricted"], ["Target NSSAI Information"]], []⟩,
  ⟨[contextSetup.request, modifyContext, downlinkNas], [["Index to RAT/Frequency Selection Priority"], ["SRVCC Operation Possible"], ["UE Radio Capability ID"], ["Mobile IAB Authorized"]], []⟩,
  ⟨[contextSetup.request], [["UE Radio Capability for Paging"], ["Redirection for Voice EPS Fallback"], ["Location Reporting Request Type"], ["UE User Plane CIoT Support Indicator"], ["Management Based MDT PLMN List"]], []⟩,
  ⟨[releaseComplete], [["Information on Recommended Cells and RAN Nodes for Paging"], ["Paging Assistance Data for CE Capable UE"]], []⟩,
  ⟨[modifyContext], [["QMC Deactivation"], ["Management Based MDT PLMN Modification List"]], []⟩,
  ⟨[contextModified], [["RRC State"]], []⟩,
  ⟨[initialUe], [["IAB Node Indication"], ["CE-mode-B Support Indicator"], ["LTE-M Indication"], ["EDT Session"], ["NPN Access Information"], ["RedCap Indication"], ["Mobile IAB Node Indication"], ["eRedCap Indication"]], []⟩,
  ⟨[downlinkNas], [["UE Capability Info Request"], ["End Indication"]], []⟩,
  ⟨[setupNg, ranUpdate], [["Default Paging DRX"], ["NB-IoT Default Paging DRX"]], []⟩,
  ⟨["NG SETUP RESPONSE"], [["IAB Supported"], ["Mobile IAB Supported"]], []⟩,
  ⟨[traceStart], [["MDT Configuration"]], []⟩]

/-- The IE at the end of a path is this one: it has this name, and is in the one before it. -/
def isAt (path ie : List String) : Bool := path.getLast? == ie.getLast? && ie.all path.contains
/-- An IE of a message that the AMF or a node of non-3GPP access received, by its path in the message, and whether the receiver ignored it.
From: 29.413 5.3 -/
structure IeIgnored where
  access : String
  message : String
  path : List String
  ignored : Bool
deriving DecidableEq
/-- The part of the list that speaks of this IE of this message. -/
def IeIgnored.cases (x : IeIgnored) : List IgnoredIes := ignoredIes.filter fun c => c.messages.contains x.message && c.ies.any (isAt x.path)

/-- The receiver ignores the listed IEs of a message between the AMF and a node of non-3GPP access. The UE Aggregate Maximum Bit Rate is on the list for the W-AGF only, and the Trace Activation for all but the N3IWF. -/
abbrev ignoresIesOfOtherAccess : Rule IeIgnored where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["AMF", "N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := x.access ∈ accessKinds ∧ ∃ c ∈ x.cases, x.access ∉ c.exceptFor
  demands x := x.ignored = true
  respected := ⟨"W-AGF", setup.request, ["UE Aggregate Maximum Bit Rate"], true⟩
  broken := ⟨"N3IWF", contextSetup.request, ["UE Security Capabilities"], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iesIgnored (m : Moment) : List IeIgnored := (m.told "ignores the IE").flatMap fun (n, a, _) =>
  let path := a.ies.map (·.name)
  match m.was.last.find? fun (_, s) => s.target == n && (follow none none path s.message.ies).length > 0 with
  | some (_, s) => (m.accessAt s).toList.map (⟨·, s.message.name, path, a.yes⟩)
  | none => []
def ignoresIesOfOtherAccess.watch : Watch ignoresIesOfOtherAccess where read := observe iesIgnored

/-- The exceptions of the list: an N3IWF, a TNGF and a TWIF do not ignore the UE Aggregate Maximum Bit Rate, nor an N3IWF the Trace Activation. -/
abbrev keepsIesOfItsAccess : Rule IeIgnored where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF"]
  applies x := ∃ c ∈ x.cases, x.access ∈ c.exceptFor
  demands x := x.ignored = false
  respected := ⟨"TWIF", downlinkNas, ["UE Aggregate Maximum Bit Rate"], false⟩
  broken := ⟨"N3IWF", contextSetup.request, ["Trace Activation"], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsIesOfItsAccess.watch : Watch keepsIesOfItsAccess where read := observe iesIgnored

/-! ## 5.3: what a W-AGF stores, and a new AMF -/

/-- The RG Level Wireline Access Characteristics of a message to a W-AGF, and what this node has stored of it in the UE context.
From: 29.413 5.3 -/
structure RgCharacteristics where
  message : String
  received : Ie
  stored : Option Ie
deriving DecidableEq

/-- The W-AGF stores in the UE context the RG Level Wireline Access Characteristics that the INITIAL CONTEXT SETUP REQUEST or the UE CONTEXT MODIFICATION REQUEST gives, as TS 23.316 specifies. -/
abbrev storesRgCharacteristics : Rule RgCharacteristics where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.message = contextSetup.request ∨ x.message = modifyContext
  demands x := x.stored = some x.received
  respected := ⟨contextSetup.request, raw "RG Level Wireline Access Characteristics" [1], some (raw "RG Level Wireline Access Characteristics" [1])⟩
  broken := ⟨modifyContext, raw "RG Level Wireline Access Characteristics" [2], none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRgCharacteristics.watch : Watch storesRgCharacteristics where
  read := observe fun m => (m.told "holds").flatMap fun (n, a, _) =>
    let name := "RG Level Wireline Access Characteristics"
    if m.accessOf n != some "W-AGF" || !a.ies.any (·.name == name) then [] else
      ((m.was.last.find? fun (_, s) => s.target == n && has s.message.ies name).bind fun (_, s) => (get s.message.ies name).map fun i => ⟨s.message.name, i, if a.yes then a.ies.head? else none⟩).toList

/-- What an N3IWF does when the first message of a new AMF for a UE is a UE CONTEXT MODIFICATION REQUEST. `by_`: the IE by which it identified the old AMF and the UE.
From: 29.413 5.3 -/
structure AmfTakeover where
  part : String
  by_ : String
  done : Bool
deriving DecidableEq
def takeoverParts : List String := ["identifies the old AMF and the UE", "releases the connection to the old AMF", "creates a connection to the new AMF"]

/-- When a UE CONTEXT MODIFICATION REQUEST is the first message that it receives from a new AMF, the N3IWF finds the old AMF and the UE from the RAN UE NGAP ID received, releases the UE-associated logical NG-connection to the old AMF, and creates a new one to the new AMF. -/
abbrev takesOverFromOldAmf : Rule AmfTakeover where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["N3IWF"]
  applies x := x.part ∈ takeoverParts
  demands x := x.done = true ∧ (x.part = "identifies the old AMF and the UE" → x.by_ = "RAN UE NGAP ID")
  respected := ⟨"identifies the old AMF and the UE", "RAN UE NGAP ID", true⟩
  broken := ⟨"releases the connection to the old AMF", "", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Judged when the last message is the first from its AMF about this UE, and another AMF had a connection for the UE before. -/
def takesOverFromOldAmf.watch : Watch takesOverFromOldAmf where
  read := observe fun m => (m.told "takes over from another AMF").flatMap fun (n, a, _) => match m.was.last with
    | (x, s) :: before =>
      let fromNew := before.all fun (_, t) => t.source != s.source && t.target != s.source
      if m.accessOf n == some "N3IWF" && x == modifyContext && s.target == n && fromNew && !before.isEmpty then [⟨a.detail, (a.ies.head?.map (·.name)).getD "", a.yes⟩] else []
    | [] => []

/-! ## 5.3: what IEs mean -/

/-- What an IE means between the AMF and a node of non-3GPP access: the message, the IE, the kinds of access, and the meaning, in the words that `Act.means` and `Act.understands` use.
From: 29.413 5.3 -/
structure AccessMeaning where
  message : String
  ie : String
  access : List String
  fact : String
deriving DecidableEq

/-- For trusted WLAN access, the text gives the Selected PLMN Identity and the Selected NID no meaning of their own. -/
def accessMeanings : List AccessMeaning := [
  ⟨initialUe, "RRC Establishment Cause", accessKinds, "it is the establishment cause for non-3GPP access of TS 24.502"⟩,
  ⟨initialUe, "Selected PLMN Identity", ["N3IWF"], "it is the PLMN selected for untrusted non-3GPP access, as in TS 23.502"⟩,
  ⟨initialUe, "Selected PLMN Identity", ["TNGF"], "it is the PLMN for trusted non-3GPP access, as in TS 23.502"⟩,
  ⟨initialUe, "Selected PLMN Identity", ["W-AGF"], "it is the PLMN for wireline access, as in TS 23.316"⟩,
  ⟨initialUe, "Authenticated Indication", ["W-AGF"], "the wireline access network has authenticated the FN-RG, as in TS 23.316"⟩,
  ⟨initialUe, "Selected NID", ["N3IWF", "TNGF"], "with the Selected PLMN Identity, it is the identity of the SNPN, as in TS 23.502"⟩,
  ⟨initialUe, "Selected NID", ["W-AGF"], "with the Selected PLMN Identity, it is the identity of the SNPN, as in TS 23.316"⟩,
  ⟨initialUe, "AUN3 Device Access Information", ["W-AGF"], "it tells the access of an AUN3 device, and whether the 5G-RG at the same place has an NG connection, as in TS 23.316"⟩,
  ⟨uplinkNas, "TNGF Identity Information", ["TNGF"], "it lists the identifiers of the NG-U terminations at the TNGF, as in TS 23.502"⟩,
  ⟨uplinkNas, "TWIF Identity Information", ["TWIF"], "it lists the identifiers of the NG-U terminations at the TWIF, as in TS 23.502"⟩,
  ⟨uplinkNas, "W-AGF Identity Information", ["W-AGF"], "it lists the identifiers of the NG-U terminations at the W-AGF, as in TS 23.316"⟩,
  ⟨"OVERLOAD START", "AMF Overload Response", accessKinds, "with an Overload Action, it designates signalling traffic by the establishment cause for non-3GPP access of TS 24.502"⟩,
  ⟨"OVERLOAD START", "Slice Overload Response", accessKinds, "with an Overload Action, it designates signalling traffic by the establishment cause for non-3GPP access of TS 24.502"⟩]

/-- What the sender or the receiver of a message takes an IE of it to mean. `overloadAction`: the IE includes an Overload Action.
From: 29.413 5.3 -/
structure IeMeaningTaken where
  access : String
  message : String
  ie : String
  overloadAction : Bool
  fact : String
  holds : Bool
deriving DecidableEq
def IeMeaningTaken.speaksOf (x : IeMeaningTaken) (c : AccessMeaning) : Bool := c.message == x.message && c.ie == x.ie && c.access.contains x.access && c.fact == x.fact && (x.message != "OVERLOAD START" || x.overloadAction)

/-- Between the AMF and a node of non-3GPP access, these IEs have the meanings of `accessMeanings`, for the one that sends them and for the one that receives them. That of an overload response is given only for one with an Overload Action. -/
abbrev readsIesForItsAccess : Rule IeMeaningTaken where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["AMF", "N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := ∃ c ∈ accessMeanings, x.speaksOf c = true
  demands x := x.holds = true
  respected := ⟨"W-AGF", initialUe, "Authenticated Indication", false, "the wireline access network has authenticated the FN-RG, as in TS 23.316", true⟩
  broken := ⟨"N3IWF", initialUe, "RRC Establishment Cause", false, "it is the establishment cause for non-3GPP access of TS 24.502", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The situation of an act about a message, for each meaning of the list that the act names. -/
def meaningsIn (m : Moment) (s : SentMessage) (a : Act) : List IeMeaningTaken := (m.accessAt s).toList.flatMap fun k => accessMeanings.filterMap fun c =>
  if c.message == s.message.name && c.access.contains k && has s.message.ies c.ie && a.detail == c.ie ++ ": " ++ c.fact then some ⟨k, c.message, c.ie, has (partsIn s.message.ies c.ie) "Overload Action", c.fact, a.yes⟩ else none
/-- What the sender meant is judged with the message that it then sends; what the receiver understands, when it is said. -/
def readsIesForItsAccess.watch : Watch readsIesForItsAccess where
  read := observe fun m => match m.anySending with
    | some s => let start := (m.was.last.head?.map (·.2.number)).getD 0
      (m.was.told.filter fun (n, a) => start < n && a.what == "means").flatMap fun (_, a) => meaningsIn m s a
    | none => (m.told "understands").flatMap fun (n, a, _) => (m.was.last.filter fun (_, s) => s.target == n).flatMap fun (_, s) => meaningsIn m s a

/-! ## 5.3: the alternatives of an access -/

/-- The alternatives of a CHOICE that a message of a node of non-3GPP access has.
From: 29.413 5.3 -/
structure AccessChoice where
  access : String
  ie : String
  alternatives : List String
deriving DecidableEq

/-- The alternative of the Global RAN Node ID IE for each access. -/
def nodeIdOf : List (String × String) := accessKinds.map fun k => (k, "Global " ++ k ++ " ID")
/-- All those that this IE can have. -/
def accessNodeIds : List String := ["Global gNB ID", "Global ng-eNB ID"] ++ nodeIdOf.map (·.2)
/-- The Global RAN Node ID IE holds the identifier of the N3IWF for untrusted access, of the TNGF for trusted access, of the TWIF for trusted WLAN access, or of the W-AGF for wireline access. -/
abbrev givesNodeIdOfItsAccess : Rule AccessChoice where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := x.ie = "Global RAN Node ID" ∧ nodeIdOf.lookup x.access ≠ none
  demands x := (nodeIdOf.lookup x.access).map ([·]) = some x.alternatives
  respected := ⟨"N3IWF", "Global RAN Node ID", ["Global N3IWF ID"]⟩
  broken := ⟨"N3IWF", "Global RAN Node ID", ["Global gNB ID"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- The alternatives with these names that an IE at the top of a message has, directly or one level below. -/
def alternativesIn (m : Moment) (ie : String) (known : List String) : List AccessChoice := match m.anySending with
  | some s => (m.accessOf s.source).toList.flatMap fun k => ((get s.message.ies ie).filter fun i => !i.parts.isEmpty).toList.map fun i => ⟨k, ie, known.filter fun n => has i.parts n || i.parts.any (has ·.parts n)⟩
  | none => []
def givesNodeIdOfItsAccess.watch : Watch givesNodeIdOfItsAccess where read := observe fun m => alternativesIn m "Global RAN Node ID" accessNodeIds

/-- The alternatives of the User Location Information IE for each access. -/
def locationOf : List (String × List String) := [("N3IWF", ["N3IWF user location information with port number", "N3IWF user location information without port number"]), ("TNGF", ["TNGF user location information"]),
  ("TWIF", ["TWIF user location information"]), ("W-AGF", ["W-AGF user location information"])]
def locations : List String := ["E-UTRA user location information", "NR user location information"] ++ locationOf.flatMap (·.2)
/-- The User Location Information IE holds the location that belongs to the access: for untrusted access, one of the two of the N3IWF, with or without a port number. -/
abbrev givesLocationOfItsAccess : Rule AccessChoice where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := x.ie = "User Location Information" ∧ locationOf.lookup x.access ≠ none
  demands x := x.alternatives.length = 1 ∧ ∀ l ∈ locationOf, l.1 = x.access → ∀ a ∈ x.alternatives, a ∈ l.2
  respected := ⟨"N3IWF", "User Location Information", ["N3IWF user location information with port number"]⟩
  broken := ⟨"TWIF", "User Location Information", ["TNGF user location information"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesLocationOfItsAccess.watch : Watch givesLocationOfItsAccess where read := observe fun m => alternativesIn m "User Location Information" locations

/-- The key that the Security Key IE is taken to hold, between the AMF and a node of non-3GPP access.
From: 29.413 5.3 -/
structure AccessKey where
  access : String
  key : String
deriving DecidableEq
def keyOfAccess : List (String × String) := [("N3IWF", "KN3IWF"), ("TNGF", "KTNGF"), ("TWIF", "KTWIF"), ("W-AGF", "KWAGF")]

/-- The Security Key IE holds the key that TS 33.501 derives for this kind of node: KN3IWF, KTNGF, KTWIF or KWAGF. -/
abbrev givesKeyOfItsAccess : Rule AccessKey where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["AMF", "N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := keyOfAccess.lookup x.access ≠ none
  demands x := keyOfAccess.lookup x.access = some x.key
  respected := ⟨"TNGF", "KTNGF"⟩
  broken := ⟨"TNGF", "KgNB"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- What the AMF says before it sends the IE is judged with the message; what the other node says, after it. -/
def givesKeyOfItsAccess.watch : Watch givesKeyOfItsAccess where
  read := observe fun m => match m.anySending with
    | some s => if !has s.message.ies "Security Key" then [] else (m.accessOf s.target).toList.flatMap fun k => (m.was.told.filter fun (n, a) => (m.was.last.head?.map (·.2.number)).getD 0 < n && a.what == "the security key is").map fun (_, a) => ⟨k, a.detail⟩
    | none => (m.told "the security key is").flatMap fun (n, a, _) => if m.was.last.any fun (_, s) => s.target == n && has s.message.ies "Security Key" then (m.accessOf n).toList.map (⟨·, a.detail⟩) else []

/-- A RAN UE NGAP ID in a message of a node of non-3GPP access, the UE of the message, and the UE to which the node has given this identifier, if it has.
From: 29.413 5.3 -/
structure AssociationIdentifier where
  id : Nat
  ue : Nat
  givenTo : Option Nat
deriving DecidableEq

/-- The RAN UE NGAP ID identifies the association of one UE within the N3IWF, the TNGF, the TWIF or the W-AGF: the node does not give the same one to two UEs at once. -/
abbrev identifiesUeWithinTheNode : Rule AssociationIdentifier where
  sources := [⟨"29.413", "5.3"⟩]
  strength := .must
  actors := ["N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := x.givenTo ≠ none
  demands x := x.givenTo = some x.ue
  respected := ⟨5, 1, some 1⟩
  broken := ⟨5, 2, some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identifiesUeWithinTheNode.watch : Watch identifiesUeWithinTheNode where
  read := observe fun m => match m.anySending with
    | some s => if (m.accessOf s.source).isNone then [] else (s.message.identifiers.1).toList.map fun i => ⟨i, m.ue, (m.node s.source).ids[i]?⟩
    | none => []

/-! ## 5.4: a message that is not for this access -/

/-- The elementary procedure to which a message belongs, by the title of the message. -/
def procedureOf (message : String) : Option WireProcedure := wireProcedures.find? fun p => [some p.initiating, p.successful, p.unsuccessful].any fun x => x.any (·.1 == message)
def procedureCriticality (message : String) : Option IeCriticality := (procedureOf message).map (·.criticality)
/-- What a node does with a message that is not listed for this access: whether it carries out what the message asks for, and, if it sends an ERROR INDICATION then, the Procedure Code that this one reports, if any.
From: 29.413 5.4 -/
structure UnlistedMessage where
  access : String
  message : String
  acts : Bool
  indication : Option (Option Nat)
deriving DecidableEq

/-- The AMF or the node of non-3GPP access that receives a message that 5.2 does not list for the two follows the criticality of its procedure. In both cases it does nothing that the message asks for. If the criticality is to ignore, it ignores the message and sends nothing; if it is to reject, it sends an ERROR INDICATION that tells which procedure is not supported, by its Procedure Code, as 38.413 10.3.4.1 asks. -/
abbrev handlesUnlistedMessage : Rule UnlistedMessage where
  sources := [⟨"29.413", "5.4"⟩, ⟨"29.413", "5.2"⟩, ⟨"38.413", "10.3.4.1"⟩]
  strength := .must
  actors := ["AMF", "N3IWF", "TNGF", "TWIF", "W-AGF"]
  applies x := x.access ∈ accessKinds ∧ isForAccess x.access x.message = false ∧ (procedureCriticality x.message = some .reject ∨ procedureCriticality x.message = some .ignore)
  demands x := x.acts = false ∧ (procedureCriticality x.message = some .reject → x.indication = some ((procedureOf x.message).map (·.code))) ∧ (procedureCriticality x.message = some .ignore → x.indication = none)
  respected := ⟨"N3IWF", handoverRequest, false, some (some 13)⟩
  broken := ⟨"W-AGF", "PAGING", false, some (some 24)⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Judged when the receiver has had its time: `settled`. Without a word on what it carried out, it did nothing. -/
def handlesUnlistedMessage.watch : Watch handlesUnlistedMessage where
  read := observe fun m => match m.telling "settled" with
    | some (n, _) => (m.was.last.filter fun (_, s) => s.target == n && (m.accessAt s).isSome).filterMap fun (x, s) => (m.accessAt s).bind fun k => if isForAccess k x then none else
        some ⟨k, x, (m.was.says s.number "reacts" none none "executes functional requests of the message").getD false, ((m.was.sent "ERROR INDICATION").filter fun e => s.number < e.number && e.source == n).map fun e => numberIn (partsIn e.message.ies "Criticality Diagnostics") "Procedure Code"⟩
    | none => []

end FiveG.Ngap
