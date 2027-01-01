import FiveG.Sbi.Bindings
import FiveG.Snssai

/-! Load and overload control information, the source network, and the peers of a message (29.500 5.2.3.2.9, 5.2.3.2.10, 5.2.3.2.15, 5.2.3.2.21). -/
namespace FiveG.Sbi

/-! ## Load and overload control information -/

/-- One element of 3gpp-Sbi-Oci (`overload`) or of 3gpp-Sbi-Lci that a node puts in a message. `asProducer`: an NF sends it as an NF service producer.
From: 29.500 5.2.3.2.9, 29.500 5.2.3.2.10
Also: 3gpp-Sbi-Oci header, 3gpp-Sbi-Lci header -/
structure ControlInfoSent where
  overload : Bool
  parameters : List Parameter
  sender : SbiNodeKind
  nfType : String := ""
  asProducer : Bool := true
deriving DecidableEq
def ControlInfoSent.gives (x : ControlInfoSent) (name : String) : Bool := has x.parameters name
/-- The elements that the node did not receive from another one. -/
def controlInfoSent (x : SbiSent) : List ControlInfoSent := ["3gpp-sbi-oci", "3gpp-sbi-lci"].flatMap fun h =>
  let received := bindingsIn (x.carried.getD []) h
  ((bindingsIn x.headers h).filter fun e => !received.contains e).map (⟨h == "3gpp-sbi-oci", ·, x.sender.kind, x.sender.nfType, x.isServiceResponse || x.isCallbackRequest⟩)
/-- The S-NSSAI of a smf, written as the text asks. -/
def fullControlInfo : ControlInfoSent :=
  ⟨true, parsed ("Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 50%; NF-Service-Instance: xyz; NF-Inst: " ++ instanceA ++ "; S-NSSAI: %7B%22sst%22%3A%201%2C%20%22sd%22%3A%20%22A08923%22%7D; DNN: internet; Extend-Registration-Timer: true"), .nf, "SMF", true⟩
/-- The parameters that can be the scope of a sender. -/
def scopesOf (x : ControlInfoSent) : List String := match x.sender with
  | .scp => ["scp-fqdn"]
  | .sepp => ["sepp-fqdn"]
  | _ => ["nf-instance", "nf-set", "nf-service-instance", "nf-service-set"] ++ if x.overload && !x.asProducer then ["callback-uri"] else []

/-- The scope of load or overload control information is NF-Instance, NF-Set, NF-Service-Instance or NF-Service-Set for an NF, or Callback-Uri in the overload control information of an NF service consumer; SCP-FQDN for an SCP; SEPP-FQDN for a SEPP. -/
abbrev controlScopeFitsTheSender : Rule ControlInfoSent where
  sources := [⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "5.2.3.2.10"⟩, ⟨"29.500", "6.3.3.4.4.2.1"⟩, ⟨"29.500", "6.3.3.4.4.3"⟩, ⟨"29.500", "6.3.3.4.4.4"⟩, ⟨"29.500", "6.4.3.4.5.2.1"⟩, ⟨"29.500", "6.4.3.4.5.3"⟩, ⟨"29.500", "6.4.3.4.5.4"⟩, ⟨"29.500", "6.4.3.4.5.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sender ≠ .httpProxy
  demands x := ∃ s ∈ scopesOf x, x.gives s = true
  respected := fullControlInfo
  broken := ⟨false, parsed "SCP-FQDN: scp1.example.com", .nf, "UDM", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlScopeFitsTheSender.watch : Watch controlScopeFitsTheSender where read := inMessages controlInfoSent

/-- Load or overload control information of an NF service instance has NF-Inst, which identifies it without ambiguity. -/
abbrev serviceInstanceHasItsNf : Rule ControlInfoSent where
  sources := [⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "5.2.3.2.10"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.gives "nf-service-instance" = true
  demands x := x.gives "nf-inst" = true
  respected := fullControlInfo
  broken := ⟨false, parsed "NF-Service-Instance: xyz", .nf, "UDM", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceInstanceHasItsNf.watch : Watch serviceInstanceHasItsNf where read := inMessages controlInfoSent

/-- Each S-NSSAI is written as the JSON object of 29.571 5.4.4.2, not as a string. -/
abbrev sliceIsAnObject : Rule ControlInfoSent where
  sources := [⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "5.2.3.2.10"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.gives "s-nssai" = true
  demands x := ∀ s ∈ (valuesOf x.parameters "s-nssai").flatMap ampersands, ((Json.read (ascii (percentDecode s))).bind Snssai.ofJson).isSome = true
  respected := fullControlInfo
  broken := ⟨false, parsed "NF-Set: s; S-NSSAI: 1-A08923; DNN: internet; Relative-Capacity: 20%", .nf, "SMF", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceIsAnObject.watch : Watch sliceIsAnObject where read := inMessages controlInfoSent

/-- An SMF may limit its load or overload control information to S-NSSAIs and DNNs. -/
abbrev smfMayControlBySlice : Rule ControlInfoSent where
  sources := [⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "5.2.3.2.10"⟩, ⟨"29.500", "6.3.3.4.4.2.2"⟩, ⟨"29.500", "6.4.3.4.5.2.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.sender = .nf ∧ x.nfType = "SMF" ∧ x.asProducer = true
  demands x := x.gives "s-nssai" = true ∧ x.gives "dnn" = true
  respected := fullControlInfo
  broken := ⟨false, parsed "NF-Set: s", .nf, "SMF", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayControlBySlice.watch : Watch smfMayControlBySlice where read := inMessages controlInfoSent

/-- The load control information of an SMF for S-NSSAIs and DNNs may have Relative-Capacity. -/
abbrev capacityMayBeGiven : Rule ControlInfoSent where
  sources := [⟨"29.500", "5.2.3.2.10"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.overload = false ∧ x.sender = .nf ∧ x.nfType = "SMF" ∧ x.asProducer = true ∧ x.gives "s-nssai" = true
  demands x := x.gives "relative-capacity" = true
  respected := ⟨false, parsed ("Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Load-Metric: 25%; NF-Service-Instance: xyz; NF-Inst: " ++ instanceA ++ "; S-NSSAI: %7B%22sst%22%3A%201%7D; DNN: internet; Relative-Capacity: 50%"), .nf, "SMF", true⟩
  broken := ⟨false, parsed "Load-Metric: 25%; S-NSSAI: %7B%22sst%22%3A%201%7D; DNN: internet", .nf, "SMF", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capacityMayBeGiven.watch : Watch capacityMayBeGiven where read := inMessages controlInfoSent

/-- Overload control information may have Extend-Registration-Timer. -/
abbrev registrationTimersMayBeExtended : Rule ControlInfoSent where
  sources := [⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "6.4.3.4.6"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.overload = true
  demands x := x.gives "extend-registration-timer" = true
  respected := fullControlInfo
  broken := ⟨true, parsed "NF-Set: s", .nf, "SMF", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationTimersMayBeExtended.watch : Watch registrationTimersMayBeExtended where read := inMessages controlInfoSent

/-- An NF applies, or not, the only element of the overload control information that it received this long ago, in microseconds. `ims`: it controls the access to the IMS network.
From: 29.500 5.2.3.2.9 -/
structure OverloadApplied where
  parameters : List Parameter
  since : Nat
  ims : Bool := false
  enforces : Bool := false
  ignoresExtension : Bool := false
deriving DecidableEq
/-- The number of seconds in a value such as `75s`. -/
def secondsIn (v : String) : Nat := (decimalNumber (v.toList.takeWhile Char.isDigit)).getD 0
def overloadApplied (s : SbiStep) (a : SbiAct) : List OverloadApplied := match a with
  | .does e d true => if d != .enforcesOverload && d != .ignoresTimerExtension then [] else match s.exchange? e, (s.received e).map (bindingsIn · "3gpp-sbi-oci") with
    | some x, some [ps] => [⟨ps, s.time - (if x.client == s.node then x.responseTime else x.time), ["ICSCF", "SCSCF", "I-CSCF", "S-CSCF"].contains s.config.nfType, d == .enforcesOverload, d == .ignoresTimerExtension⟩]
    | _, _ => []
  | _ => []

/-- Overload control information is invalid once its Period-of-Validity has passed since it was received: it is not applied after that. -/
abbrev overloadInfoExpires : Rule OverloadApplied where
  sources := [⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "6.4.3.4.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.enforces = true
  demands x := ∀ v ∈ valuesOf x.parameters "period-of-validity", x.since ≤ secondsIn v * 1000000
  respected := { parameters := parsed "Period-of-Validity: 75s; Extend-Registration-Timer: true", since := 75000000, enforces := true, ignoresExtension := true }
  broken := { parameters := parsed "Period-of-Validity: 75s", since := 75000001, enforces := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadInfoExpires.watch : Watch overloadInfoExpires where read := inActs overloadApplied

/-- An NF that does not control the access to the IMS network may ignore Extend-Registration-Timer. -/
abbrev extensionMayBeIgnored : Rule OverloadApplied where
  sources := [⟨"29.500", "5.2.3.2.9"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := has x.parameters "extend-registration-timer" = true ∧ x.ims = false
  demands x := x.ignoresExtension = true
  respected := { parameters := parsed "Period-of-Validity: 75s; Extend-Registration-Timer: true", since := 75000000, enforces := true, ignoresExtension := true }
  broken := { parameters := parsed "Extend-Registration-Timer: true", since := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def extensionMayBeIgnored.watch : Watch extensionMayBeIgnored where read := inActs overloadApplied

/-- The NF that a node takes for the service instance named in load or overload control information without NF-Inst. `last`: the last known NF instance ID of the sender, empty if there is none.
From: 29.500 5.2.3.2.9, 29.500 5.2.3.2.10 -/
structure InstanceAssumed where
  last : String
  assumed : String
deriving DecidableEq
/-- If load or overload control information of a service instance has no NF-Inst, the receiver assumes the last known NF instance ID of the sender, if available. -/
abbrev lastKnownInstanceIsAssumed : Rule InstanceAssumed where
  sources := [⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "5.2.3.2.10"⟩, ⟨"29.500", "6.3.3.4.4.2.1"⟩, ⟨"29.500", "6.4.3.4.5.2.1"⟩, ⟨"29.500", "6.4.3.4.5.3"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.last ≠ ""
  demands x := x.assumed = x.last
  respected := ⟨"a", "a"⟩
  broken := ⟨"a", "b"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastKnownInstanceIsAssumed.watch : Watch lastKnownInstanceIsAssumed where read := inActs fun s a => match a with | .assumesInstance e l i => if (s.received e).any fun h => ["3gpp-sbi-oci", "3gpp-sbi-lci"].any fun n => (bindingsIn h n).any fun ps => has ps "nf-service-instance" && !has ps "nf-inst" then [⟨l, i⟩] else [] | _ => []

/-! ## The source network -/

/-- The header 3gpp-Sbi-Originating-Network-Id that a node inserts. `configured`: the node could not determine the network uniquely, and took a value by configuration. `src`: the parameter that says so.
From: 29.500 5.2.3.2.15 -/
structure NetworkIdSent where
  inserter : SbiNodeKind
  fqdn : String
  configured : Bool
  src : Option String
deriving DecidableEq

/-- The parameter src is there only when an SCP or a SEPP inserted the header with a value derived by configuration, because it could not determine the network uniquely. A SEPP that does so and does not reject the message indicates it. -/
abbrev configuredNetworkIsSaid : Rule NetworkIdSent where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "5.2.3.2.15"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.src.isSome = true ∨ x.inserter = .sepp ∧ x.configured = true
  demands x := (x.inserter = .scp ∨ x.inserter = .sepp) ∧ x.configured = true ∧ x.src.isSome = true
  respected := ⟨.sepp, "sepp1.example.com", true, some "SEPP-sepp1.example.com"⟩
  broken := ⟨.sepp, "sepp1.example.com", true, none⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredNetworkIsSaid.watch : Watch configuredNetworkIsSaid where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-originating-network-id" && (x.receivedHeader "3gpp-sbi-originating-network-id").isNone then [⟨x.sender.kind, x.sender.fqdn, x.facts.contains .networkFromConfiguration, (valuesOf (x.parameters "3gpp-sbi-originating-network-id") "src").head?⟩] else []

/-- The parameter src is "SCP-" or "SEPP-" and the FQDN of the SCP or SEPP that inserted the header. -/
abbrev srcNamesTheInserter : Rule NetworkIdSent where
  sources := [⟨"29.500", "5.2.3.2.15"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := x.src.isSome = true ∧ (x.inserter = .scp ∨ x.inserter = .sepp)
  demands x := ∀ s ∈ x.src, sameText s ((if x.inserter = .scp then "SCP-" else "SEPP-") ++ x.fqdn) = true
  respected := ⟨.sepp, "sepp1.example.com", true, some "SEPP-sepp1.example.com"⟩
  broken := ⟨.sepp, "sepp1.example.com", true, some "SCP-sepp1.example.com"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srcNamesTheInserter.watch : Watch srcNamesTheInserter where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-originating-network-id" && (x.receivedHeader "3gpp-sbi-originating-network-id").isNone then [⟨x.sender.kind, x.sender.fqdn, x.facts.contains .networkFromConfiguration, (valuesOf (x.parameters "3gpp-sbi-originating-network-id") "src").head?⟩] else []

/-- What a SEPP does with a request that has 3gpp-Sbi-Originating-Network-Id. `verified`: whether it verified the header, if this was told. `answer`: the status code and the cause of its response; `none` when it sends the request on.
From: 29.500 5.2.3.2.1 -/
structure NetworkIdChecked where
  network : String
  represented : List String
  verified : Option Bool := none
  answer : Option (Nat × Option String) := none
deriving DecidableEq
def networkIn (headers : List (String × String)) : Option String := ((parametersIn headers "3gpp-sbi-originating-network-id").head?).map (·.1)
def networkIdsChecked (s : SbiStep) : List NetworkIdChecked := if s.config.kind != .sepp || s.config.represents.isEmpty then [] else match s.event with
  | .act (.does e .verifiesNetwork b) => match (s.exchange? e).bind (networkIn ·.request.headers) with | some n => [{ network := n, represented := s.config.represents, verified := some b, answer := some (403, some "ORIGINATING_NETWORK_ID_MISMATCH") }] | none => []
  | _ => match s.message? with
    | some x => match x.response, x.carried with
      | none, some h => match networkIn h with | some n => [{ network := n, represented := s.config.represents }] | none => []
      | some r, none => match networkIn x.request.headers with | some n => [{ network := n, represented := s.config.represents, answer := some (r.status, causeOf r) }] | none => []
      | _, _ => []
    | none => []

/-- The sending SEPP and the receiving SEPP verify the value of 3gpp-Sbi-Originating-Network-Id. -/
abbrev seppVerifiesTheNetwork : Rule NetworkIdChecked where
  sources := [⟨"29.500", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.verified.isSome = true
  demands x := x.verified = some true
  respected := { network := "999-01", represented := ["123-45"], verified := some true, answer := some (403, some "ORIGINATING_NETWORK_ID_MISMATCH") }
  broken := { network := "123-45", represented := ["123-45"], verified := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppVerifiesTheNetwork.watch : Watch seppVerifiesTheNetwork where read := observe networkIdsChecked

/-- The requests with 3gpp-Sbi-Originating-Network-Id that a SEPP sends on or answers, with the networks that the SEPP of the sending side represents in place of its own. A SEPP that sends on to a SEPP, or answers a node that is none, is that SEPP. One that answers a SEPP, or sends on to another node, is the receiving SEPP: it tells the networks of the sending SEPP with facts "network of the sending SEPP". -/
def networkIdsOfSendingSepp (x : SbiSent) : List NetworkIdChecked :=
  let sends := x.nextIs .sepp == x.isRequest
  let networks := if sends then x.sender.represents else x.knows "network of the sending SEPP"
  if x.sender.kind != .sepp || x.next.isNone || networks.isEmpty || x.carried.isSome != x.isRequest then [] else
    (networkIn ((x.carried).getD x.request.headers)).toList.map fun n => { network := n, represented := networks, answer := x.response.map fun r => (r.status, causeOf r) }

/-- If the network in 3gpp-Sbi-Originating-Network-Id is none of those that the sending SEPP represents, the SEPP, be it the sending or the receiving one, rejects the message with 403 and the cause ORIGINATING_NETWORK_ID_MISMATCH. `represented`: the networks of the sending SEPP, whichever SEPP is judged. -/
abbrev seppRejectsAnotherNetwork : Rule NetworkIdChecked where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.represented.all (fun n => !sameText n x.network) = true
  demands x := x.answer = some (403, some "ORIGINATING_NETWORK_ID_MISMATCH")
  respected := { network := "999-01", represented := ["123-45"], verified := some true, answer := some (403, some "ORIGINATING_NETWORK_ID_MISMATCH") }
  broken := { network := "999-01", represented := ["123-45"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppRejectsAnotherNetwork.watch : Watch seppRejectsAnotherNetwork where read := inMessages networkIdsOfSendingSepp

/-! ## The peers of a message -/

/-- The header 3gpp-Sbi-NF-Peer-Info of a message. `received`: the parameters that it had when the node received it, if the node relays the message. `next`: the node that the message goes to.
`instanceKnown`, `fqdnKnown`: the sender knows the instance ID, the FQDN of the destination NF. `askedByFqdn`: the request that this message answers had dstfqdn.
From: 29.500 5.2.3.2.21
Also: 3gpp-Sbi-NF-Peer-Info header -/
structure PeersSent where
  sender : SbiNodeKind
  parameters : List Parameter
  received : List Parameter := []
  originated : Bool := true
  isRequest : Bool := true
  next : Option (SbiNodeKind × String) := none
  instanceKnown : Bool := false
  fqdnKnown : Bool := false
  askedByFqdn : Bool := false
deriving DecidableEq
def PeersSent.gives (x : PeersSent) (name : String) : Bool := has x.parameters name
/-- The sender of the message put this parameter in the header, or changed it. -/
def PeersSent.puts (x : PeersSent) (name : String) : Bool := x.parameters.any fun p => p.1 == name && !x.received.contains p
def peersSent (x : SbiSent) : List PeersSent := if !x.hasHeader "3gpp-sbi-nf-peer-info" then [] else
  [{ sender := x.sender.kind, parameters := x.parameters "3gpp-sbi-nf-peer-info", received := parametersIn (x.carried.getD []) "3gpp-sbi-nf-peer-info", originated := x.originates, isRequest := x.isRequest, next := x.next.map fun n => (n.kind, n.fqdn),
     instanceKnown := !(x.knows "destination NF instance").isEmpty, fqdnKnown := !(x.knows "destination FQDN").isEmpty, askedByFqdn := has (parametersIn x.request.headers "3gpp-sbi-nf-peer-info") "dstfqdn" }]
/-- An SCP answers an SCP, or a NF asks by FQDN. -/
def peersByFqdn : PeersSent := { sender := .nf, parameters := parsed "srcinst=a; srcservinst=b; dstscp=SCP-scp1.example.com; dstfqdn=nrf.example.com", next := some (.scp, "scp1.example.com"), fqdnKnown := true }
def peersOfAnScp : PeersSent :=
  { sender := .scp, parameters := parsed "srcinst=a; srcservinst=b; srcscp=SCP-scp2.example.com; dstinst=c; dstservinst=d; dstscp=SCP-scp1.example.com", received := parsed "srcinst=a; srcservinst=b; dstscp=SCP-scp2.example.com", originated := false, next := some (.scp, "scp1.example.com"), instanceKnown := true }

/-- A SEPP sends to another SEPP a request for an NF of which it knows only the FQDN. -/
def peersOfASepp : PeersSent :=
  { sender := .sepp, parameters := parsed "srcinst=a; srcservinst=b; srcsepp=SEPP-sepp1.example.com; dstsepp=SEPP-sepp2.example.com; dstfqdn=nrf.example.com", received := parsed "srcinst=a; srcservinst=b", originated := false, next := some (.sepp, "sepp2.example.com"), fqdnKnown := true }

/-- With srcservinst, srcinst is there; with dstservinst, dstinst is there. -/
abbrev serviceInstanceComesWithItsNf : Rule PeersSent where
  sources := [⟨"29.500", "5.2.3.2.21"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.gives "srcservinst" = true ∨ x.gives "dstservinst" = true
  demands x := (x.gives "srcservinst" = true → x.gives "srcinst" = true) ∧ (x.gives "dstservinst" = true → x.gives "dstinst" = true)
  respected := peersOfAnScp
  broken := { sender := .nf, parameters := parsed "srcinst=a; dstservinst=d" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceInstanceComesWithItsNf.watch : Watch serviceInstanceComesWithItsNf where read := inMessages peersSent

/-- Only an SCP includes srcscp, and only a SEPP includes srcsepp. -/
abbrev relayParametersAreOfTheirRelay : Rule PeersSent where
  sources := [⟨"29.500", "5.2.3.2.21"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.puts "srcscp" = true ∨ x.puts "srcsepp" = true
  demands x := (x.puts "srcscp" = true → x.sender = .scp) ∧ (x.puts "srcsepp" = true → x.sender = .sepp)
  respected := peersOfAnScp
  broken := { sender := .nf, parameters := parsed "srcinst=a; srcscp=SCP-scp1.example.com" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayParametersAreOfTheirRelay.watch : Watch relayParametersAreOfTheirRelay where read := inMessages peersSent

/-- What comes before the FQDN in the parameters that contain one. -/
def fqdnParameters : List (String × String) := [("srcscp", "SCP-"), ("dstscp", "SCP-"), ("srcsepp", "SEPP-"), ("dstsepp", "SEPP-"), ("srcfqdn", ""), ("dstfqdn", "")]
/-- The text is `start` and then an FQDN. -/
def isFqdnAfter (start value : String) : Bool := startsWith value start && fqdn.accepts (String.ofList (value.toList.drop start.toList.length))
/-- srcscp and dstscp are "SCP-" and an FQDN; srcsepp and dstsepp are "SEPP-" and an FQDN; srcfqdn and dstfqdn are an FQDN. -/
abbrev peerNamesHaveTheirFormat : Rule PeersSent where
  sources := [⟨"29.500", "5.2.3.2.21"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := ∃ p ∈ fqdnParameters, x.gives p.1 = true
  demands x := ∀ p ∈ fqdnParameters, ∀ v ∈ valuesOf x.parameters p.1, isFqdnAfter p.2 v = true
  respected := peersOfAnScp
  broken := { sender := .nf, parameters := parsed "srcinst=a; dstscp=scp1.example.com" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peerNamesHaveTheirFormat.watch : Watch peerNamesHaveTheirFormat where read := inMessages peersSent

/-- When the message goes to an SCP, dstscp names it: this is the next-hop SCP. When it goes to a SEPP and its sender is not a SEPP, dstsepp names it. -/
abbrev nextRelayIsNamed : Rule PeersSent where
  sources := [⟨"29.500", "5.2.3.2.21"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := ∃ n ∈ x.next, n.1 = .scp ∨ n.1 = .sepp ∧ x.sender ≠ .sepp
  demands x := ∀ n ∈ x.next, if n.1 = .scp then (valuesOf x.parameters "dstscp").map (sameText ("SCP-" ++ n.2)) = [true] else (valuesOf x.parameters "dstsepp").map (sameText ("SEPP-" ++ n.2)) = [true]
  respected := peersByFqdn
  broken := { sender := .nf, parameters := parsed "srcinst=a", next := some (.scp, "scp1.example.com") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextRelayIsNamed.watch : Watch nextRelayIsNamed where read := inMessages peersSent

/-- When a message goes from a SEPP to a SEPP, dstsepp may be included too, according to the policy of the operator. -/
abbrev seppMayNameTheNextSepp : Rule PeersSent where
  sources := [⟨"29.500", "5.2.3.2.21"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.sender = .sepp ∧ ∃ n ∈ x.next, n.1 = .sepp
  demands x := x.gives "dstsepp" = true
  respected := peersOfASepp
  broken := { sender := .sepp, parameters := parsed "srcinst=a; srcsepp=SEPP-sepp1.example.com", received := parsed "srcinst=a", originated := false, next := some (.sepp, "sepp2.example.com") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppMayNameTheNextSepp.watch : Watch seppMayNameTheNextSepp where read := inMessages peersSent

/-- dstfqdn is included only by a client, in a request, if it knows the FQDN of the destination NF and not its instance ID. srcfqdn is included only in a response that the NF originates to a request that had dstfqdn. -/
abbrev fqdnsAreForTheirMessages : Rule PeersSent where
  sources := [⟨"29.500", "5.2.3.2.21"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.puts "dstfqdn" = true ∨ x.puts "srcfqdn" = true
  demands x := (x.puts "dstfqdn" = true → x.isRequest = true ∧ x.fqdnKnown = true ∧ x.instanceKnown = false) ∧ (x.puts "srcfqdn" = true → x.isRequest = false ∧ x.sender = .nf ∧ x.originated = true ∧ x.askedByFqdn = true)
  respected := peersOfASepp
  broken := { sender := .nf, parameters := parsed "srcfqdn=nrf.example.com", isRequest := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fqdnsAreForTheirMessages.watch : Watch fqdnsAreForTheirMessages where read := inMessages peersSent

/-- 3gpp-Sbi-NF-Peer-Info contains the source peer. -/
abbrev sourceIsNamed : Rule PeersSent where
  sources := [⟨"29.500", "5.2.3.2.21"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies _ := True
  demands x := ∃ n ∈ ["srcinst", "srcscp", "srcsepp", "srcfqdn"], x.gives n = true
  respected := peersOfAnScp
  broken := { sender := .nf, parameters := parsed "dstinst=a" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceIsNamed.watch : Watch sourceIsNamed where read := inMessages peersSent

/-- 3gpp-Sbi-NF-Peer-Info contains the destination peer if it is available. -/
abbrev destinationIsNamed : Rule PeersSent where
  sources := [⟨"29.500", "5.2.3.2.21"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.instanceKnown = true ∨ x.fqdnKnown = true
  demands x := ∃ n ∈ ["dstinst", "dstfqdn", "dstscp", "dstsepp"], x.gives n = true
  respected := peersOfAnScp
  broken := { sender := .nf, parameters := parsed "srcinst=a", instanceKnown := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def destinationIsNamed.watch : Watch destinationIsNamed where read := inMessages peersSent

end FiveG.Sbi
