import FiveG.Ngap.ContextMessages

/-! What carries NGAP: the NG interface and its access points (38.410 4.1), layer 1 and the management plane (38.411 5, 6), the data link and IP layers of NG-C and SCTP (38.412 5, 6, 7).
The numbers of IANA are in the registries that 38.412 refers to, not in its text: they are in `assignedPpid` and `assignedPort`. -/
namespace FiveG.Ngap

/-- Acts of one kind in a moment: the node, the act, and the kind of the node. -/
def Moment.told (m : Moment) (what : String) : List (String × Act × String) := ((m.telling what).map fun (n, a) => (n, a, (m.node n).kind)).toList
/-- The word of an act under this name. -/
def Act.word? (a : Act) (name : String) : String := (wordIn a.ies name).getD ""

/-! ## 38.410 4.1: the interface -/

/-- The kind of a node of the NG-RAN, and the interface through which it is connected to the 5GC.
From: 38.410 4.1 -/
structure CoreConnection where
  node : String
  interface : String
deriving DecidableEq

/-- The gNBs and the ng-eNBs are connected to the 5GC through the NG interface. -/
abbrev connectedThroughNg : Rule CoreConnection where
  sources := [⟨"38.410", "4.1"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.node ∈ ["NG-RAN node", "ng-eNB"]
  demands x := x.interface = "NG"
  respected := ⟨"ng-eNB", "NG"⟩
  broken := ⟨"NG-RAN node", "S1"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectedThroughNg.watch : Watch connectedThroughNg where
  read := observe fun m => (m.told "is connected to the 5GC through").map fun (_, a, k) => ⟨k, a.detail⟩

/-- How many interfaces, or access points, of one kind the NG-RAN, or one of its nodes, has towards the 5GC.
From: 38.410 4.1 -/
structure InterfacesHeld where
  kind : String
  number : Nat
deriving DecidableEq

/-- The NG-RAN may have several NG access points towards the 5GC, and one NG-RAN node several NG-C and several NG-U logical interfaces. -/
abbrev mayHaveSeveralInterfaces : Rule InterfacesHeld where
  sources := [⟨"38.410", "4.1"⟩]
  strength := .may
  actors := ["NG-RAN", "NG-RAN node"]
  applies x := x.kind ∈ ["NG access points", "NG-C interfaces", "NG-U interfaces"]
  demands x := 1 < x.number
  respected := ⟨"NG-C interfaces", 2⟩
  broken := ⟨"NG-C interfaces", 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayHaveSeveralInterfaces.watch : Watch mayHaveSeveralInterfaces where
  read := observe fun m => (m.told "has interfaces").map fun (_, a, _) => ⟨a.detail, a.numbers.headD 0⟩

/-- Whether an NG access point, taken alone, fulfils the requirements of a specification of the NG interface.
From: 38.410 4.1 -/
structure AccessPoint where
  ts : String
  fulfils : Bool
deriving DecidableEq
/-- The specifications of the NG interface. -/
def ngSeries : List String := ["38.410", "38.411", "38.412", "38.413", "38.414", "38.415"]

/-- Each NG access point, in the NG-RAN or in the 5GC, fulfils by itself the requirements of the specifications of the 38.41x series. -/
abbrev accessPointFulfilsAlone : Rule AccessPoint where
  sources := [⟨"38.410", "4.1"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF", "UPF"]
  applies x := x.ts ∈ ngSeries
  demands x := x.fulfils = true
  respected := ⟨"38.412", true⟩
  broken := ⟨"38.412", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessPointFulfilsAlone.watch : Watch accessPointFulfilsAlone where
  read := observe fun m => (m.told "an access point fulfils").map fun (_, a, _) => ⟨(["38.410", "38.411", "38.412", "38.413", "38.414", "38.415"].find? fun t => a.detail.startsWith t).getD "", a.yes⟩

/-- How one of several interfaces of a kind is selected for a UE: by which function or part of the system, and who then signals it to the NG-RAN node.
From: 38.410 4.1 -/
structure InterfaceSelection where
  kind : String
  selectedBy : String
  signalledBy : String
deriving DecidableEq

/-- Among several NG-C interfaces, the NAS Node Selection function determines the one that is used. Among several NG-U interfaces, the 5GC selects, and the AMF signals the selection to the NG-RAN node. -/
abbrev interfaceSelectedByItsFunction : Rule InterfaceSelection where
  sources := [⟨"38.410", "4.1"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF"]
  applies x := x.kind = "NG-C" ∨ x.kind = "NG-U"
  demands x := (x.kind = "NG-C" → x.selectedBy = "NAS Node Selection function") ∧ (x.kind = "NG-U" → x.selectedBy = "5GC" ∧ x.signalledBy = "AMF")
  respected := ⟨"NG-U", "5GC", "AMF"⟩
  broken := ⟨"NG-U", "NG-RAN node", ""⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interfaceSelectedByItsFunction.watch : Watch interfaceSelectedByItsFunction where
  read := observe fun m => (m.told "an interface is selected").map fun (_, a, _) => ⟨a.detail, a.word? "selected by", a.word? "signalled by"⟩

/-! ## 38.411, and 38.412 5: the layers below IP, and the management plane -/

/-- A suitable technique of layer 1, or a suitable protocol of the data link layer, and whether a node prevents its use.
From: 38.411 5, 38.412 5 -/
structure LowerLayer where
  layer : String
  technique : String
  prevented : Bool
deriving DecidableEq

/-- Nothing prevents the support of a suitable layer 1 technique, point-to-point or point-to-multipoint ones among them. -/
abbrev preventsNoLayer1Technique : Rule LowerLayer where
  sources := [⟨"38.411", "5"⟩]
  strength := .must
  actors := ["NG-RAN node", "5GC"]
  applies x := x.layer = "layer 1"
  demands x := x.prevented = false
  respected := ⟨"layer 1", "point-to-multipoint", false⟩
  broken := ⟨"layer 1", "point-to-multipoint", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- What a node was said to prevent, or not. -/
def techniques (m : Moment) : List LowerLayer := (m.told "prevents a technique").map fun (_, a, _) => ⟨a.detail, a.word? "Technique", a.yes⟩
def preventsNoLayer1Technique.watch : Watch preventsNoLayer1Technique where read := observe techniques

/-- Nothing prevents the support of a suitable data link layer protocol, such as PPP or Ethernet. -/
abbrev preventsNoDataLinkProtocol : Rule LowerLayer where
  sources := [⟨"38.412", "5"⟩]
  strength := .must
  actors := ["NG-RAN node", "5GC"]
  applies x := x.layer = "data link layer"
  demands x := x.prevented = false
  respected := ⟨"data link layer", "Ethernet", false⟩
  broken := ⟨"data link layer", "Ethernet", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preventsNoDataLinkProtocol.watch : Watch preventsNoDataLinkProtocol where read := observe techniques

/-- A function of operation and maintenance, and whether the interface towards the management plane foresees it.
From: 38.411 6 -/
structure ManagementFunction where
  function : String
  foreseen : Bool
deriving DecidableEq

/-- Performance monitoring, the reporting of alarms and the management of the synchronisation source are the least that should be foreseen towards the management plane. -/
abbrev foreseesManagementFunctions : Rule ManagementFunction where
  sources := [⟨"38.411", "6"⟩]
  strength := .should
  actors := ["NG-RAN node", "5GC"]
  applies x := x.function ∈ ["performance monitoring", "alarm status reporting", "synchronisation source management"]
  demands x := x.foreseen = true
  respected := ⟨"alarm status reporting", true⟩
  broken := ⟨"alarm status reporting", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foreseesManagementFunctions.watch : Watch foreseesManagementFunctions where
  read := observe fun m => (m.told "foresees for the management plane").map fun (_, a, _) => ⟨a.detail, a.yes⟩

/-! ## 38.412 6 and 7: what the nodes support -/

/-- What a node can support for the transport of NG: the names for `Act.supportsTransport`. -/
def transportOptions : List String := ["IPv6", "IPv4", "Diffserv code point marking", "SCTP", "a single SCTP association with each peer", "several SCTP endpoints with each peer", "a multi-homed remote SCTP endpoint"]

/-- Whether a node supports an option for the transport of NG.
From: 38.412 6, 38.412 7 -/
structure TransportOption where
  option : String
  supported : Bool
deriving DecidableEq
def optionsSaid (m : Moment) : List TransportOption := (m.told "supports for the transport").map fun (_, a, _) => ⟨a.detail, a.yes⟩

/-- Which versions of IP a node supports.
From: 38.412 6 -/
structure IpVersions where
  v6 : Bool
  v4 : Bool
deriving DecidableEq

/-- The 5GC and the NG-RAN support IPv6, IPv4 or both. -/
abbrev supportsAnIpVersion : Rule IpVersions where
  sources := [⟨"38.412", "6"⟩]
  strength := .must
  actors := ["5GC", "NG-RAN"]
  applies _ := True
  demands x := x.v6 = true ∨ x.v4 = true
  respected := ⟨true, false⟩
  broken := ⟨false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Judged once both versions were said of the interface. -/
def supportsAnIpVersion.watch : Watch supportsAnIpVersion where
  read := observe fun m => if optionsSaid m |>.any fun o => o.option == "IPv6" || o.option == "IPv4" then
      match m.is.act "supports for the transport" none none "IPv6", m.is.act "supports for the transport" none none "IPv4" with
      | some (_, a), some (_, b) => [⟨a.yes, b.yes⟩]
      | _, _ => []
    else []

/-- The 5GC and the NG-RAN support the marking of IP packets with a Diffserv code point, as IETF RFC 2474 describes. -/
abbrev supportsDiffserv : Rule TransportOption where
  sources := [⟨"38.412", "6"⟩]
  strength := .must
  actors := ["5GC", "NG-RAN"]
  applies x := x.option = "Diffserv code point marking"
  demands x := x.supported = true
  respected := ⟨"Diffserv code point marking", true⟩
  broken := ⟨"Diffserv code point marking", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsDiffserv.watch : Watch supportsDiffserv where read := observe optionsSaid

/-- How the IP layer delivers an NGAP message: to one address, or to several at once.
From: 38.412 6 -/
structure IpDelivery where
  pointToPoint : Bool
deriving DecidableEq

/-- The IP layer of NG-C delivers NGAP messages by point-to-point transmission only: never by multicast. -/
abbrev deliversPointToPoint : Rule IpDelivery where
  sources := [⟨"38.412", "6"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF", "AIOTF"]
  applies _ := True
  demands x := x.pointToPoint = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliversPointToPoint.watch : Watch deliversPointToPoint where
  read := observe fun m => (m.told "sends IP packets").map fun (_, a, _) => ⟨a.yes⟩

/-- An NG-RAN node and an AMF support SCTP for the signalling bearer of NG-C, a configuration with one SCTP association for the two of them, and a remote endpoint that is multi-homed. -/
abbrev supportsSctp : Rule TransportOption where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF"]
  applies x := x.option ∈ ["SCTP", "a single SCTP association with each peer", "a multi-homed remote SCTP endpoint"]
  demands x := x.supported = true
  respected := ⟨"SCTP", true⟩
  broken := ⟨"a multi-homed remote SCTP endpoint", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsSctp.watch : Watch supportsSctp where read := observe optionsSaid

/-- Configurations with several SCTP endpoints for one NG-RAN node and one AMF should be supported. -/
abbrev supportsSeveralEndpoints : Rule TransportOption where
  sources := [⟨"38.412", "7"⟩]
  strength := .should
  actors := ["NG-RAN node", "AMF"]
  applies x := x.option = "several SCTP endpoints with each peer"
  demands x := x.supported = true
  respected := ⟨"several SCTP endpoints with each peer", true⟩
  broken := ⟨"several SCTP endpoints with each peer", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsSeveralEndpoints.watch : Watch supportsSeveralEndpoints where read := observe optionsSaid

/-! ## 38.412 7: the Payload Protocol Identifier -/

/-- The Payload Protocol Identifiers of the registry of IANA for SCTP: for NGAP, and for NGAP over DTLS over SCTP. -/
def assignedPpid : List (String × Nat) := [("NGAP", 60), ("DTLS", 66)]
/-- Four octets, the most significant first. -/
def bigEndian (n : Nat) : List UInt8 := [n / 16777216, n / 65536, n / 256, n].map fun k => (k % 256).toUInt8

/-- What SCTP carries, and the four octets of the Payload Protocol Identifier, in the order in which they are sent.
From: 38.412 7 -/
structure PayloadProtocol where
  carried : String
  ppid : List UInt8
deriving DecidableEq

/-- The Payload Protocol Identifier for NGAP, or for DTLS over SCTP, is the one that IANA assigned, sent in big-endian order. -/
abbrev ppidAsAssigned : Rule PayloadProtocol where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF", "AIOTF"]
  applies x := assignedPpid.lookup x.carried ≠ none
  demands x := (assignedPpid.lookup x.carried).map bigEndian = some x.ppid
  respected := ⟨"NGAP", [0, 0, 0, 60]⟩
  broken := ⟨"NGAP", [60, 0, 0, 0]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ppidAsAssigned.watch : Watch ppidAsAssigned where
  read := observe fun m => (m.told "is carried on").map fun (_, a, _) => ⟨a.detail, (octetsIn a.ies "ppid").getD []⟩

/-! ## 38.412 7: the associations -/

/-- An SCTP association that is set up between an NG-RAN node and an AMF or an AIOTF. `byRan`: the NG-RAN node sent the INIT. `port`: the destination port. `requested`: the AMF had asked for it, as a further association.
From: 38.412 7 -/
structure AssociationStart where
  byRan : Bool
  port : Nat
  requested : Bool
deriving DecidableEq
def associationsStarted (m : Moment) : List AssociationStart := (m.told "sets up an SCTP association").map fun (n, a, _) => ⟨(m.node n).isRan, a.numbers.getD 1 0, a.numbers.getD 2 0 == 1⟩

/-- The NG-RAN node establishes the SCTP association: the other node does not. -/
abbrev ranEstablishesAssociation : Rule AssociationStart where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.byRan = true
  respected := ⟨true, 38412, false⟩
  broken := ⟨false, 38412, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ranEstablishesAssociation.watch : Watch ranEstablishesAssociation where read := observe associationsStarted

/-- The SCTP destination port of the registry of IANA for NG-C. -/
def assignedPort : Nat := 38412
/-- The dynamic ports of IETF RFC 6335. -/
def isDynamicPort (n : Nat) : Bool := 49152 ≤ n && n ≤ 65535

/-- The destination port for NGAP is the one that IANA assigned. Only for a further association that the AMF asked for may it be a dynamic port instead. -/
abbrev destinationPortAsAssigned : Rule AssociationStart where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF"]
  applies _ := True
  demands x := x.port = assignedPort ∨ (x.requested = true ∧ isDynamicPort x.port = true)
  respected := ⟨true, 38412, false⟩
  broken := ⟨true, 50000, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def destinationPortAsAssigned.watch : Watch destinationPortAsAssigned where read := observe associationsStarted

/-- For a further association that the AMF asked for, the destination port may be the assigned one or any dynamic port. -/
abbrev mayUseDynamicPort : Rule AssociationStart where
  sources := [⟨"38.412", "7"⟩]
  strength := .may
  actors := ["AMF", "NG-RAN node"]
  applies x := x.requested = true
  demands x := x.port = assignedPort ∨ isDynamicPort x.port = true
  respected := ⟨true, 50000, true⟩
  broken := ⟨true, 1024, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseDynamicPort.watch : Watch mayUseDynamicPort where read := observe associationsStarted

/-- Whether an AMF supports several SCTP associations with an NG-RAN node, and whether it asks this node to add or to remove some.
From: 38.412 7 -/
structure AssociationRequest where
  severalSupported : Bool
  asks : Bool
deriving DecidableEq
/-- What was said of an option for the interface, if anything. -/
def UeView.optionSaid (u : UeView) (option : String) : Option Bool := (u.act "supports for the transport" none none option).map (·.2.yes)
def associationRequests (m : Moment) : List AssociationRequest := (m.told "asks for a change of the SCTP associations").flatMap fun (_, a, _) => (m.was.optionSaid "several SCTP endpoints with each peer").toList.map (⟨·, a.yes⟩)

/-- Where several SCTP associations are supported, the AMF may ask to add or to remove associations dynamically. -/
abbrev mayAskForAssociations : Rule AssociationRequest where
  sources := [⟨"38.412", "7"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.severalSupported = true
  demands x := x.asks = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskForAssociations.watch : Watch mayAskForAssociations where read := observe associationRequests

/-- Where only one SCTP association is supported, the AMF does not ask to add or to remove associations. -/
abbrev asksOnlyWhereSeveral : Rule AssociationRequest where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.severalSupported = false
  demands x := x.asks = false
  respected := ⟨false, false⟩
  broken := ⟨false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Judged when the AMF asks, and when all is settled without a request since the support was said. -/
def asksOnlyWhereSeveral.watch : Watch asksOnlyWhereSeveral where
  read := observe fun m => match m.telling "settled", m.was.act "supports for the transport" none none "several SCTP endpoints with each peer" with
    | some (n, _), some (k, s) => if (m.node n).kind == "AMF" && ["add", "remove"].all fun d => (m.was.since k "asks for a change of the SCTP associations" none none d).isNone then [⟨s.yes, false⟩] else []
    | _, _ => associationRequests m

/-- The types of NG-C signalling to which the AMF asks an NG-RAN node to restrict the use of an SCTP association; none: it gives no restriction.
From: 38.412 7 -/
structure AssociationRestriction where
  types : List String
deriving DecidableEq

/-- The AMF may ask the NG-RAN node to use an SCTP association for certain types of NG-C signalling only. -/
abbrev mayRestrictAssociation : Rule AssociationRestriction where
  sources := [⟨"38.412", "7"⟩]
  strength := .may
  actors := ["AMF"]
  applies _ := True
  demands x := x.types ≠ []
  respected := ⟨["UE-associated"]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRestrictAssociation.watch : Watch mayRestrictAssociation where
  read := observe fun m => (m.told "restricts an SCTP association").map fun (_, a, _) => ⟨a.ies.filterMap (·.word?)⟩

/-- Whether a node selects the SCTP association for its signalling as TS 23.501 and TS 23.502 specify.
From: 38.412 7 -/
structure AssociationSelection where
  asSpecified : Bool
deriving DecidableEq

/-- The NG-RAN node and the AMF select the SCTP association as TS 23.501 and TS 23.502 specify. -/
abbrev selectsAssociationAsSpecified : Rule AssociationSelection where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF"]
  applies _ := True
  demands x := x.asSpecified = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsAssociationAsSpecified.watch : Watch selectsAssociationAsSpecified where
  read := observe fun m => (m.told "selects an SCTP association").map fun (_, a, _) => ⟨a.yes⟩

/-! ### The messages on the associations -/

/-- What is reserved between two nodes: pairs of streams, each with its SCTP association, for non UE-associated and for UE-associated signalling. `Act.reservesStreams` writes it. `withAiotf`: one of the two nodes is an AIOTF, which has no UE-associated signalling.
From: 38.412 7 -/
structure StreamReservation where
  withAiotf : Bool
  nonUe : List (Nat × Nat)
  ue : List (Nat × Nat)
deriving DecidableEq
def pairsOf : List Nat → List (Nat × Nat)
  | a :: b :: l => (a, b) :: pairsOf l
  | _ => []
def reservationOf (withAiotf : Bool) (a : Act) : StreamReservation := let l := pairsOf (a.numbers.drop 1); let n := a.numbers.headD 0; ⟨withAiotf, l.take n, l.drop n⟩

/-- A message with the SCTP association and the pair of streams that carry it. `restriction`: the types of signalling to which the AMF asked to restrict this association, if it did. `reserved`: the reservation that holds. `firstOnAdditional`: it is the first one on an additional association of an interface that is already set up; then, whether the AMF had asked for this association.
From: none, a view of a course of events -/
structure CarriedMessage where
  number : Nat
  message : SentMessage
  association : Nat
  stream : Nat
  restriction : List String
  reserved : Option StreamReservation
  firstOnAdditional : Option Bool
/-- What is kept to find them: the additional associations on which no message was carried yet, and whether the AMF had asked for them; the last restriction of each association; and the last reservation for each interface.
From: none, a view of a course of events -/
structure CarriedSoFar where
  unused : List (Nat × Bool) := []
  restrictions : List (Nat × List String) := []
  reservations : List (Nat × StreamReservation) := []
  found : List CarriedMessage := []
/-- The reservation of the interface to which an association belongs: the one that names it. -/
def CarriedSoFar.reservedOn (s : CarriedSoFar) (association : Nat) : Option StreamReservation := (s.reservations.find? fun (_, r) => (r.nonUe ++ r.ue).any (·.1 == association)).map (·.2)
/-- What an act about an interface adds. -/
def CarriedSoFar.learn (s : CarriedSoFar) (interface : Nat) (a : Act) : CarriedSoFar :=
  let k := a.numbers.headD 0
  if a.what == "sets up an SCTP association" then (if a.numbers.getD 3 0 == 1 then { s with unused := (k, a.numbers.getD 2 0 == 1) :: s.unused } else s)
  else if a.what == "restricts an SCTP association" then { s with restrictions := (k, a.ies.filterMap (·.word?)) :: s.restrictions.filter (·.1 != k) }
  else if a.what == "reserves streams" then { s with reservations := (interface, reservationOf false a) :: s.reservations.filter (·.1 != interface) }
  else s
/-- The messages for which `Act.carriedOn` was said. -/
def carriedIn (l : List Moment) : List CarriedMessage := (l.foldl (fun (s : CarriedSoFar) m =>
  match m.anySending with
  | none => ["sets up an SCTP association", "restricts an SCTP association", "reserves streams"].foldl (fun s w => (m.telling w).elim s fun (_, a) => s.learn m.ue a) s
  | some x => match m.was.told.find? fun (n, a) => a.what == "is carried on" && (m.was.last.head?.map (·.2.number)).getD 0 < n with
    | none => s
    | some (_, a) =>
      let k := a.numbers.headD 0
      let c : CarriedMessage := ⟨m.number, x, k, a.numbers.getD 1 0, (s.restrictions.lookup k).getD [], s.reservedOn k, s.unused.lookup k⟩
      { s with unused := s.unused.filter (·.1 != k), found := c :: s.found }) {}).found.reverse
def carriedMessages : List Event → List CarriedMessage
  | [] => []
  | es => carriedIn (moments es)
/-- The message is about the connection of a UE: it names it with a UE NGAP ID. -/
def SentMessage.isUeAssociated (s : SentMessage) : Bool := s.message.identifiers != (none, none)

/-- A message on an SCTP association without a restriction, and whether it is about a UE.
From: 38.412 7 -/
structure SignallingCarried where
  restricted : Bool
  ueAssociated : Bool
  carried : Bool
deriving DecidableEq

/-- An SCTP association for which no restriction was given may carry any type of NG-C signalling, UE-associated or not. -/
abbrev mayCarryAnySignalling : Rule SignallingCarried where
  sources := [⟨"38.412", "7"⟩]
  strength := .may
  actors := ["NG-RAN node", "AMF"]
  applies x := x.restricted = false
  demands x := x.carried = true
  respected := ⟨false, true, true⟩
  broken := ⟨false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCarryAnySignalling.watch : Watch mayCarryAnySignalling where
  read := fun es => (carriedMessages es).map fun c => (c.number, ⟨!c.restriction.isEmpty, c.message.isUeAssociated, true⟩)

/-- The first message on an additional SCTP association of an interface that is already set up. `askedByAmf`: the AMF had asked for this association; otherwise the NG-RAN node adds it because it wants to.
From: 38.412 7 -/
structure FirstOnAssociation where
  askedByAmf : Bool
  message : String
deriving DecidableEq

/-- An NG-RAN node that wants to add SCTP endpoints to an interface already set up starts, on the new association, with the RAN Configuration Update procedure. -/
abbrev updatesFirstOnNewAssociation : Rule FirstOnAssociation where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies x := x.askedByAmf = false
  demands x := x.message = ranUpdate
  respected := ⟨false, ranUpdate⟩
  broken := ⟨false, setupNg⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesFirstOnNewAssociation.watch : Watch updatesFirstOnNewAssociation where
  read := fun es => (carriedMessages es).filterMap fun c => c.firstOnAdditional.map fun asked => (c.number, ⟨asked, c.message.message.name⟩)

/-- An SCTP association that the AMF associates with an NG-C interface instance: the Global RAN Node ID of the RAN CONFIGURATION UPDATE that came on it, and that of the node whose interface instance the AMF took.
From: 38.412 7 -/
structure AssociationBinding where
  received : Ie
  taken : Ie
deriving DecidableEq

/-- The AMF associates the new SCTP association with the NG-C interface instance that the Global RAN Node ID in the RAN CONFIGURATION UPDATE designates. -/
abbrev bindsByGlobalRanNodeId : Rule AssociationBinding where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["AMF"]
  applies _ := True
  demands x := x.taken = x.received
  respected := ⟨num "Global RAN Node ID" 1, num "Global RAN Node ID" 1⟩
  broken := ⟨num "Global RAN Node ID" 1, num "Global RAN Node ID" 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindsByGlobalRanNodeId.watch : Watch bindsByGlobalRanNodeId where
  read := observe fun m => (m.told "associates a TNLA with an interface").flatMap fun (_, a, _) =>
    match (m.was.sent ranUpdate).bind (get ·.message.ies "Global RAN Node ID"), a.ies.head? with
    | some i, some j => [⟨i, j⟩]
    | _, _ => []

/-! ### The streams -/

/-- The peer is known from the association that the NG-RAN node set up for this interface. -/
def reservationsSaid (m : Moment) : List StreamReservation := (m.told "reserves streams").map fun (_, a, kind) =>
  let peer := (((m.was.act "sets up an SCTP association").bind fun (_, s) => wordIn s.ies "peer").map fun p => (m.node p).kind).getD ""
  reservationOf (kind == "AIOTF" || peer == "AIOTF") a

/-- A single pair of stream identifiers is reserved, on one SCTP association or more, for the procedures with non UE-associated signalling alone: no association has two such pairs, and none of them also serves UE-associated signalling. -/
abbrev reservesOnePairForNonUe : Rule StreamReservation where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF", "AIOTF"]
  applies _ := True
  demands x := x.nonUe ≠ [] ∧ (∀ a ∈ x.nonUe, ∀ b ∈ x.nonUe, a.1 = b.1 → a.2 = b.2) ∧ ∀ a ∈ x.nonUe, a ∉ x.ue
  respected := ⟨false, [(1, 0)], [(1, 1), (1, 2)]⟩
  broken := ⟨false, [(1, 0), (1, 3)], [(1, 1), (1, 2)]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservesOnePairForNonUe.watch : Watch reservesOnePairForNonUe where read := observe reservationsSaid

/-- At least one pair of stream identifiers, on one or several SCTP associations, is reserved for the procedures with UE-associated signalling alone. -/
abbrev reservesPairForUes : Rule StreamReservation where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF"]
  applies x := x.withAiotf = false
  demands x := x.ue ≠ [] ∧ ∀ a ∈ x.ue, a ∉ x.nonUe
  respected := ⟨false, [(1, 0)], [(1, 1)]⟩
  broken := ⟨false, [(1, 0)], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservesPairForUes.watch : Watch reservesPairForUes where read := observe reservationsSaid

/-- More than one pair should be reserved for UE-associated signalling. -/
abbrev reservesSeveralPairsForUes : Rule StreamReservation where
  sources := [⟨"38.412", "7"⟩]
  strength := .should
  actors := ["NG-RAN node", "AMF"]
  applies x := x.withAiotf = false
  demands x := ∃ a ∈ x.ue, ∃ b ∈ x.ue, a ≠ b
  respected := ⟨false, [(1, 0)], [(1, 1), (1, 2)]⟩
  broken := ⟨false, [(1, 0)], [(1, 1)]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservesSeveralPairsForUes.watch : Watch reservesSeveralPairsForUes where read := observe reservationsSaid

/-- A message on a pair of streams that is reserved: for `"non-UE"` or for `"UE"` signalling; and whether the message is about a UE.
From: 38.412 7 -/
structure StreamUse where
  reservedFor : String
  message : String
  ueAssociated : Bool
deriving DecidableEq

/-- The streams reserved for non UE-associated signalling carry nothing else, and those reserved for UE-associated signalling neither. The signalling for A-IoT counts as non UE-associated, between an NG-RAN node and an AMF or an AIOTF. -/
abbrev streamCarriesOnlyItsSignalling : Rule StreamUse where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF", "AIOTF"]
  applies x := x.reservedFor = "non-UE" ∨ x.reservedFor = "UE"
  demands x := x.ueAssociated = true ↔ x.reservedFor = "UE"
  respected := ⟨"non-UE", "INVENTORY REQUEST", false⟩
  broken := ⟨"UE", "INVENTORY REQUEST", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def streamCarriesOnlyItsSignalling.watch : Watch streamCarriesOnlyItsSignalling where
  read := fun es => (carriedMessages es).filterMap fun c => c.reserved.bind fun r =>
    let use := if r.nonUe.contains (c.association, c.stream) then "non-UE" else if r.ue.contains (c.association, c.stream) then "UE" else ""
    if use == "" then none else some (c.number, ⟨use, c.message.message.name, c.message.isUeAssociated⟩)

/-- What an NG-RAN node uses for the signalling of one UE: the pairs of streams, each with its SCTP association, before and now. `freed`: since the last change, the association failed or was removed, or the TNL binding was updated.
From: 38.412 7 -/
structure UeStreams where
  before : Option (List (Nat × Nat))
  now : List (Nat × Nat)
  freed : Bool
deriving DecidableEq
def ueStreams (m : Moment) : List UeStreams := (m.told "uses streams for the UE").map fun (_, a, _) =>
  let old := m.was.act "uses streams for the UE"
  ⟨old.map (pairsOf ·.2.numbers), pairsOf a.numbers, ["association failed", "association removed", "TNL binding updated"].any fun r => (m.was.since ((old.map (·.1)).getD 0) "frees the stream of the UE" none none r).isSome⟩

/-- For one UE-associated signalling, the NG-RAN node uses one SCTP association and one stream. -/
abbrev usesOneStreamForAUe : Rule UeStreams where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.now.length = 1
  respected := ⟨none, [(1, 1)], false⟩
  broken := ⟨none, [(1, 1), (1, 2)], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesOneStreamForAUe.watch : Watch usesOneStreamForAUe where read := observe ueStreams

/-- The association and the stream of a UE-associated signalling should stay the same, until the association fails or is removed, or a TNL binding update is performed. -/
abbrev keepsTheStreamOfAUe : Rule UeStreams where
  sources := [⟨"38.412", "7"⟩]
  strength := .should
  actors := ["NG-RAN node"]
  applies x := x.before ≠ none ∧ x.freed = false
  demands x := x.before = some x.now
  respected := ⟨some [(1, 1)], [(1, 1)], false⟩
  broken := ⟨some [(1, 1)], [(1, 2)], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsTheStreamOfAUe.watch : Watch keepsTheStreamOfAUe where read := observe ueStreams

/-! ### Redundancy and congestion -/

/-- Whether two endpoints get redundancy by SCTP multi-homing.
From: 38.412 7 -/
structure MultiHoming where
  byMultiHoming : Bool
deriving DecidableEq

/-- Two endpoints can get redundancy of the transport network by SCTP multi-homing: one of them or both have several IP addresses. -/
abbrev mayUseMultiHoming : Rule MultiHoming where
  sources := [⟨"38.412", "7"⟩]
  strength := .may
  actors := ["NG-RAN node", "AMF"]
  applies _ := True
  demands x := x.byMultiHoming = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseMultiHoming.watch : Watch mayUseMultiHoming where
  read := observe fun m => (m.told "is redundant by multi-homing").map fun (_, a, _) => ⟨a.yes⟩

/-- Whether an SCTP endpoint sends an INIT for an association that is established.
From: 38.412 7 -/
structure InitAgain where
  established : Bool
  sent : Bool
deriving DecidableEq

/-- An SCTP endpoint, in the NG-RAN node or in the AMF, may send an INIT at any time for an association that is already established. -/
abbrev maySendInitAgain : Rule InitAgain where
  sources := [⟨"38.412", "7"⟩]
  strength := .may
  actors := ["NG-RAN node", "AMF"]
  applies x := x.established = true
  demands x := x.sent = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySendInitAgain.watch : Watch maySendInitAgain where
  read := observe fun m => (m.told "sends an INIT for an established association").map fun (_, a, _) => ⟨true, a.yes⟩

/-- How the other endpoint handles an INIT that it receives for an established association: as subclause 5.2 of IETF RFC 4960 defines, or not.
From: 38.412 7 -/
structure InitHandled where
  asRfc4960 : Bool
deriving DecidableEq

/-- The endpoint that receives an INIT for an established association handles it as subclause 5.2 of IETF RFC 4960 defines. -/
abbrev handlesInitAsRfc4960 : Rule InitHandled where
  sources := [⟨"38.412", "7"⟩]
  strength := .must
  actors := ["NG-RAN node", "AMF"]
  applies _ := True
  demands x := x.asRfc4960 = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesInitAsRfc4960.watch : Watch handlesInitAsRfc4960 where
  read := observe fun m => (m.told "handles the INIT").flatMap fun (_, a, _) => if (m.was.act "sends an INIT for an established association" none none a.detail).isSome then [⟨a.yes⟩] else []

/-- What the congestion control of SCTP makes the higher layer protocols do.
From: 38.412 7 -/
structure CongestionEffect where
  effect : String
  obtained : Bool
deriving DecidableEq

/-- The congestion control of SCTP may, in a way left to the implementation, make higher layer protocols reduce the signalling traffic at its source and prioritise certain messages. -/
abbrev congestionMayReduceSignalling : Rule CongestionEffect where
  sources := [⟨"38.412", "7"⟩]
  strength := .may
  actors := ["NG-RAN node", "AMF"]
  applies x := x.effect ∈ ["reduce the signalling traffic at the source", "prioritise certain messages"]
  demands x := x.obtained = true
  respected := ⟨"prioritise certain messages", true⟩
  broken := ⟨"prioritise certain messages", false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionMayReduceSignalling.watch : Watch congestionMayReduceSignalling where
  read := observe fun m => (m.told "congestion control makes higher layers").map fun (_, a, _) => ⟨a.detail, a.yes⟩

end FiveG.Ngap
