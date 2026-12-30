import FiveG.Sbi.Node

/-! Which headers a message carries (29.500 5.2.2.2, 5.2.3.2.1, 5.2.3.3.1). What the headers contain is in `Values.lean` and the files after it. -/
namespace FiveG.Sbi

/-! ## Who sends what -/

/-- A request that is not for a notification or a callback. -/
def SbiSent.isServiceRequest (x : SbiSent) : Bool := x.isRequest && !isCallback x.asked
def SbiSent.isServiceResponse (x : SbiSent) : Bool := !x.isRequest && !isCallback x.asked
def SbiSent.isCallbackRequest (x : SbiSent) : Bool := x.isRequest && isCallback x.asked
def SbiSent.from_ (x : SbiSent) (k : SbiNodeKind) : Bool := x.sender.kind == k
def SbiSent.fromScpOrSepp (x : SbiSent) : Bool := x.from_ .scp || x.from_ .sepp
def SbiSent.relayed (x : SbiSent) : Bool := x.carried.isSome
/-- The message goes to another PLMN or SNPN than that of its sender. -/
def SbiSent.toOtherNetwork (x : SbiSent) : Bool := (x.knows "target network").any (· != x.sender.network)
def SbiSent.receivedHeader (x : SbiSent) (name : String) : Option String := x.carried.bind (headerIn · name)
def SbiSent.hasMethod (x : SbiSent) (l : List String) : Bool := l.contains x.request.method

/-- A header, and the messages for which the text speaks of it.
From: 29.500 5.2.2.2, 29.500 5.2.3.2.1, 29.500 5.2.3.3.1 -/
structure HeaderUse where
  header : String
  inThese : SbiSent → Bool

/-! ## Headers that are required -/

/-- * User-Agent: in a request sent by indirect communication when the SCP has to select or reselect the target.
* Authorization: in a request that an access token obtained with the "Client Credentials" grant type authorizes.
* Content-Type: in a response with content.
* WWW-Authenticate: when an NF service producer rejects a request with 401. -/
def requiredStandardHeaders : List HeaderUse := [
  ⟨"user-agent", fun x => x.isRequest && isIndirect x.facts && x.facts.contains .selectionAtScp⟩,
  ⟨"authorization", fun x => x.isRequest && !(x.knows "access token").isEmpty⟩,
  ⟨"content-type", fun x => !x.isRequest && !x.body.isEmpty⟩,
  ⟨"www-authenticate", fun x => x.isServiceResponse && x.from_ .nf && x.originates && x.status == 401⟩]
/-- * 3gpp-Sbi-Message-Priority: when a priority has to be conveyed.
* 3gpp-Sbi-Callback: in a POST request for a callback, to another PLMN via the SEPP, or by indirect communication; and in the request that an SCP or a SEPP forwards, when the request received has it.
* 3gpp-Sbi-Originating-Network-Id: in a request that an NF originates towards another network; and in one that a SEPP sends on without having received the header, if it can determine the source network. -/
def requiredCustomHeaders : List HeaderUse := [
  ⟨"3gpp-sbi-message-priority", fun x => !(x.knows "message priority").isEmpty⟩,
  ⟨"3gpp-sbi-callback", fun x => x.isCallbackRequest && x.hasMethod ["POST"] && (x.toOtherNetwork && x.nextIs .sepp || isIndirect x.facts)⟩,
  ⟨"3gpp-sbi-callback", fun x => x.isRequest && x.fromScpOrSepp && (x.receivedHeader "3gpp-sbi-callback").isSome⟩,
  ⟨"3gpp-sbi-originating-network-id", fun x => x.isRequest && x.from_ .nf && x.originates && x.toOtherNetwork⟩,
  ⟨"3gpp-sbi-originating-network-id", fun x => x.isRequest && x.from_ .sepp && x.relayed && (x.receivedHeader "3gpp-sbi-originating-network-id").isNone && !(x.knows "source network").isEmpty⟩]
/-- * User-Agent: in every request that a client originates.
* Server: in an error response, by its originator. -/
def recommendedStandardHeaders : List HeaderUse := [
  ⟨"user-agent", fun x => x.isRequest && x.originates⟩,
  ⟨"server", fun x => x.isError && x.originates⟩]
/-- * 3gpp-Sbi-Callback: in the POST request of an event notification sent by direct communication.
* 3gpp-Sbi-NF-Peer-Info: in every request of a client and every response of a server; and in what an intermediary relays, when it received the header.
* 3gpp-Sbi-Originating-Network-Id: in the request that an SCP sends towards the SEPP without having received the header, if it can determine the source network. -/
def recommendedCustomHeaders : List HeaderUse := [
  ⟨"3gpp-sbi-callback", fun x => x.isCallbackRequest && x.hasMethod ["POST"] && x.facts.contains .eventNotification && routeOf x.facts == some .direct⟩,
  ⟨"3gpp-sbi-nf-peer-info", fun x => x.originates⟩,
  ⟨"3gpp-sbi-nf-peer-info", fun x => (x.receivedHeader "3gpp-sbi-nf-peer-info").isSome⟩,
  ⟨"3gpp-sbi-originating-network-id", fun x => x.isRequest && x.from_ .scp && x.nextIs .sepp && (x.receivedHeader "3gpp-sbi-originating-network-id").isNone && !(x.knows "source network").isEmpty⟩]

/-- One of these uses is that of the message. -/
def called (l : List HeaderUse) (x : SbiSent) : Bool := l.any (·.inThese x)
/-- The message has each header that these uses name for it. -/
def hasAllCalled (l : List HeaderUse) (x : SbiSent) : Bool := l.all fun u => !u.inThese x || x.hasHeader u.header
/-- The message has a header for one of these uses. -/
def hasOneCalled (l : List HeaderUse) (x : SbiSent) : Bool := l.any fun u => u.inThese x && x.hasHeader u.header

/-! ## Headers that are allowed -/

/-- The headers of tables 5.2.2.2-1 and 5.2.2.2-2 that may be used in some messages. If-Modified-Since and If-None-Match are for a conditional GET, If-Match for a conditional POST, PUT, DELETE or PATCH. An SCP or a SEPP may insert Via in a response that is not an error, and an originator Server in one that is not an error; HTTP proxies may insert Age when they return a cached response. -/
def allowedStandardHeaders : List HeaderUse := [
  ⟨"accept-encoding", fun x => x.isRequest⟩,
  ⟨"content-encoding", fun x => !x.body.isEmpty⟩,
  ⟨"cache-control", fun _ => true⟩,
  ⟨"if-modified-since", fun x => x.isRequest && x.hasMethod ["GET"]⟩,
  ⟨"if-none-match", fun x => x.isRequest && x.hasMethod ["GET"]⟩,
  ⟨"if-match", fun x => x.isRequest && x.hasMethod ["POST", "PUT", "DELETE", "PATCH"]⟩,
  ⟨"content-length", fun x => !x.isRequest⟩,
  ⟨"location", fun x => !x.isRequest⟩,
  ⟨"retry-after", fun x => !x.isRequest⟩,
  ⟨"last-modified", fun x => !x.isRequest⟩,
  ⟨"etag", fun x => !x.isRequest⟩,
  ⟨"age", fun x => !x.isRequest && !x.from_ .nf && x.facts.contains .fromCache⟩,
  ⟨"via", fun x => !x.isRequest && x.fromScpOrSepp && x.relayed && !x.isError⟩,
  ⟨"server", fun x => !x.isRequest && x.originates && !x.isError⟩]
/-- The uses that Table 5.2.3.2.1-1 gives to its headers, beside those that it requires or recommends.
* 3gpp-Sbi-Target-apiRoot: by a client that sends its request to an SCP; by an SCP that selected or reselected the server, in a response without Location; by a client towards its SEPP, or between SEPPs that use TLS with this header, for a server in another PLMN.
* 3gpp-Sbi-Oci: by an NF that is overloaded. 3gpp-Sbi-Lci: by an NF service producer. -/
def allowedMandatoryCustomHeaders : List HeaderUse := [
  ⟨"3gpp-sbi-target-apiroot", fun x => x.isRequest && isIndirect x.facts && x.nextIs .scp⟩,
  ⟨"3gpp-sbi-target-apiroot", fun x => !x.isRequest && x.from_ .scp && x.facts.contains .selected && !x.hasHeader "location"⟩,
  ⟨"3gpp-sbi-target-apiroot", fun x => x.isRequest && !x.from_ .sepp && x.nextIs .sepp && x.toOtherNetwork⟩,
  ⟨"3gpp-sbi-target-apiroot", fun x => x.isRequest && x.from_ .sepp && x.nextIs .sepp && x.toOtherNetwork && x.facts.contains .tlsWithTargetHeader⟩,
  ⟨"3gpp-sbi-scp-apiroot", fun x => x.isRequest && x.from_ .scp && isIndirect x.asked && x.toOtherNetwork && x.facts.contains .selectionInTargetNetwork⟩,
  ⟨"3gpp-sbi-routing-binding", fun x => x.isRequest⟩,
  ⟨"3gpp-sbi-binding", fun _ => true⟩,
  ⟨"3gpp-sbi-producer-id", fun x => x.isServiceResponse && x.from_ .scp && isIndirect x.asked⟩,
  ⟨"3gpp-sbi-producer-id", fun x => x.isServiceResponse && x.from_ .nf && x.status == 201 && x.facts.contains .createdElsewhere⟩,
  ⟨"3gpp-sbi-oci", fun x => x.from_ .nf && x.facts.contains .overloaded⟩,
  ⟨"3gpp-sbi-lci", fun x => x.from_ .nf && (x.isServiceResponse || x.isCallbackRequest)⟩,
  ⟨"3gpp-sbi-client-credentials", fun x => x.isServiceRequest⟩,
  ⟨"3gpp-sbi-source-nf-client-credentials", fun x => x.isServiceRequest⟩,
  ⟨"3gpp-sbi-nrf-uri", fun x => x.isRequest⟩,
  ⟨"3gpp-sbi-target-nf-id", fun x => x.status == 307 || x.status == 308⟩,
  ⟨"3gpp-sbi-max-forward-hops", fun x => x.isRequest⟩,
  ⟨"3gpp-sbi-access-scope", fun x => x.isServiceRequest && isIndirect x.facts⟩,
  ⟨"3gpp-sbi-access-token", fun x => x.isServiceResponse && x.from_ .scp && x.relayed⟩,
  ⟨"3gpp-sbi-target-nf-group-id", fun x => x.isServiceResponse && x.from_ .scp && routeOf x.asked == some .delegated⟩,
  ⟨"3gpp-sbi-nrf-uri-callback", fun x => x.isServiceRequest⟩]
/-- The uses that Table 5.2.3.3-1 gives to its headers.
* 3gpp-Sbi-Consumer-Info: in a request that creates a subscription, or that gives a callback URI. -/
def allowedOptionalCustomHeaders : List HeaderUse := [
  ⟨"3gpp-sbi-sender-timestamp", fun x => x.originates⟩,
  ⟨"3gpp-sbi-max-rsp-time", fun x => x.isRequest⟩,
  ⟨"3gpp-sbi-correlation-info", fun _ => true⟩,
  ⟨"3gpp-sbi-alternate-chf-id", fun _ => true⟩,
  ⟨"3gpp-sbi-request-info", fun x => x.isRequest⟩,
  ⟨"3gpp-sbi-notif-accepted-encoding", fun x => x.isServiceRequest⟩,
  ⟨"3gpp-sbi-consumer-info", fun x => x.isServiceRequest && x.facts.any fun | .createsSubscription | .givesCallback _ => true | _ => false⟩,
  ⟨"3gpp-sbi-response-info", fun x => !x.isRequest⟩,
  ⟨"3gpp-sbi-selection-info", fun x => x.isRequest && isIndirect x.facts⟩,
  ⟨"3gpp-sbi-interplmn-purpose", fun x => x.isRequest && x.toOtherNetwork⟩,
  ⟨"3gpp-sbi-retry-info", fun x => x.isRequest && isIndirect x.facts⟩,
  ⟨"3gpp-sbi-other-access-scopes", fun x => x.isServiceRequest && routeOf x.facts == some .delegated⟩,
  ⟨"3gpp-sbi-binding-indication-notify-restricted", fun x => x.isServiceRequest && x.facts.contains .createsSubscription && x.facts.contains .intermediate⟩]

/-! ## Examples -/

def instanceA : String := "54804518-4191-46b3-955c-ac631f953ed8"
def instanceB : String := "54804519-4191-46b3-955c-ac631f953ed2"
def anAmf : SbiNode := { nfType := "AMF", instanceId := instanceA, fqdn := "amf1.example.com", network := "123-45" }
def aUdm : SbiNode := { nfType := "UDM", instanceId := instanceB, fqdn := "udm1.example.com", network := "123-45" }
def anScp : SbiNode := { kind := .scp, fqdn := "scp1.example.com", network := "123-45" }
def aSepp : SbiNode := { kind := .sepp, fqdn := "sepp1.example.com", network := "123-45", represents := ["123-45"] }
def aProxy : SbiNode := { kind := .httpProxy, fqdn := "proxy.example.com" }
def aGet (headers : List (String × String) := []) : Http.Request := { method := "GET", path := ["nudm-sdm", "v2", "imsi-1"], query := none, headers := ("host", "udm1.example.com") :: headers, body := [] }
def aPost (headers : List (String × String) := []) : Http.Request := { method := "POST", path := ["notify", "7"], query := none, headers := [("host", "amf1.example.com"), ("content-type", "application/json")] ++ headers, body := ascii "{}" }
/-- A response with a JSON body, or without body. -/
def aResponse (status : Nat) (headers : List (String × String) := []) (body : String := "") : Http.Response :=
  { status := status, headers := (if body == "" then [] else [("content-type", if status < 400 then "application/json" else "application/problem+json")]) ++ headers, body := ascii body }

/-- An event notification to another PLMN by an SCP, with all that is asked of it. -/
def fullNotification : SbiSent :=
  let facts : List SbiFact := [.communication .indirect, .selectionAtScp, .callback "Nudm_SDM_Notification" 2, .eventNotification, .known "message priority" "5", .known "access token" "abc", .known "target network" "999-01", .overloaded]
  { sender := aUdm, next := some anScp, request := aPost [("user-agent", "UDM"), ("authorization", "Bearer abc"), ("3gpp-sbi-message-priority", "5"), ("3gpp-sbi-callback", "Nudm_SDM_Notification; apiversion=2"), ("3gpp-sbi-originating-network-id", "123-45"),
      ("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceB ++ "; dstscp=SCP-scp1.example.com"), ("accept-encoding", "gzip"), ("3gpp-sbi-target-apiroot", "https://amf1.example.com"), ("3gpp-sbi-sender-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")], asked := facts, facts := facts }
/-- A subscription of an intermediate AMF at a UDM of another PLMN, through an SCP, with all that is asked of it and much of what is allowed. -/
def fullSubscription : SbiSent :=
  let facts : List SbiFact := [.communication .delegated, .selectionAtScp, .createsSubscription, .intermediate, .exclusive, .givesCallback "https://amf1.example.com/abc/7", .givesCallback "https://amf1.example.com/8", .known "message priority" "5", .known "access token" "abc",
    .known "target network" "999-01", .known "bound NF set" "set1.amfset", .known "milliseconds that the client waits" "10000"]
  { sender := anAmf, next := some anScp, request := aPost [("user-agent", "AMF"), ("authorization", "Bearer abc"), ("3gpp-sbi-message-priority", "5"), ("3gpp-sbi-originating-network-id", "123-45"), ("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceA ++ "; dstscp=SCP-scp1.example.com"),
      ("accept-encoding", "gzip"), ("3gpp-sbi-target-apiroot", "https://udm1.example.com"), ("3gpp-sbi-max-rsp-time", "10000"), ("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-binding", "bl=nf-set; nfset=set1.amfset; callback-uri-prefix=\"/abc\""),
      ("3gpp-sbi-binding-indication-notify-restricted", "true;callback-uri-prefix=\"/abc\"")], asked := facts, facts := facts }
/-- An error response of an NF service producer, with as much as possible. -/
def full401 : SbiSent :=
  { sender := aUdm, next := some anAmf, request := aGet, response := some (aResponse 401 [("www-authenticate", "Bearer realm=\"udm\""), ("server", "UDM-" ++ instanceB), ("3gpp-sbi-message-priority", "5"), ("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceB), ("content-length", "2"), ("age", "7"),
      ("3gpp-sbi-lci", "x"), ("3gpp-sbi-discovery-target-nf-type", "AMF"), ("3gpp-sbi-binding", "bl=nf-set; nfset=set1.udmset"), ("3gpp-sbi-response-info", "no-retry=true")] "{}"),
    facts := [.known "message priority" "5", .known "bound NF set" "set1.udmset", .known "no retry at other servers" "true", .fromCache] }

/-! ## Rules -/

/-- A message has each standard header that the text requires for it (`requiredStandardHeaders`). -/
abbrev requiredStandardHeadersAreThere : Rule SbiSent where
  sources := [⟨"29.500", "5.2.2.2"⟩, ⟨"29.500", "6.7.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := called requiredStandardHeaders x = true
  demands x := hasAllCalled requiredStandardHeaders x = true
  respected := fullSubscription
  broken := { full401 with response := some (aResponse 401) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredStandardHeadersAreThere.watch : Watch requiredStandardHeadersAreThere where read := inMessages fun x => [x]

/-- A message has each custom header that the text requires for it (`requiredCustomHeaders`). -/
abbrev requiredCustomHeadersAreThere : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "6.10.3.3"⟩, ⟨"29.500", "6.10.5.2"⟩, ⟨"29.500", "6.10.7"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := called requiredCustomHeaders x = true
  demands x := hasAllCalled requiredCustomHeaders x = true
  respected := fullNotification
  broken := { fullNotification with request := aPost [("3gpp-sbi-message-priority", "5")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requiredCustomHeadersAreThere.watch : Watch requiredCustomHeadersAreThere where read := inMessages fun x => [x]

/-- A client puts User-Agent in every request, and the originator of an error response puts Server in it (`recommendedStandardHeaders`). -/
abbrev recommendedStandardHeadersAreThere : Rule SbiSent where
  sources := [⟨"29.500", "5.2.2.2"⟩, ⟨"29.500", "6.10.8.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := called recommendedStandardHeaders x = true
  demands x := hasAllCalled recommendedStandardHeaders x = true
  respected := full401
  broken := { sender := anAmf, request := aGet }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedStandardHeadersAreThere.watch : Watch recommendedStandardHeadersAreThere where read := inMessages fun x => [x]

/-- A message has each custom header that the text recommends for it (`recommendedCustomHeaders`). -/
abbrev recommendedCustomHeadersAreThere : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "6.13.3.1"⟩, ⟨"29.500", "6.13.3.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := called recommendedCustomHeaders x = true
  demands x := hasAllCalled recommendedCustomHeaders x = true
  respected := fullSubscription
  broken := { sender := anAmf, request := aGet }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recommendedCustomHeadersAreThere.watch : Watch recommendedCustomHeadersAreThere where read := inMessages fun x => [x]

/-- A message may have the standard headers that the text allows for it (`allowedStandardHeaders`). -/
abbrev standardHeadersMayBeUsed : Rule SbiSent where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := called allowedStandardHeaders x = true
  demands x := hasOneCalled allowedStandardHeaders x = true
  respected := fullSubscription
  broken := { sender := anAmf, request := aGet [("if-match", "\"1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def standardHeadersMayBeUsed.watch : Watch standardHeadersMayBeUsed where read := inMessages fun x => [x]

/-- A message may have the headers of Table 5.2.3.2.1-1 for the uses that this table gives (`allowedMandatoryCustomHeaders`). -/
abbrev mandatoryCustomHeadersMayBeUsed : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.2.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := called allowedMandatoryCustomHeaders x = true
  demands x := hasOneCalled allowedMandatoryCustomHeaders x = true
  respected := fullSubscription
  broken := { sender := anAmf, request := aGet [("3gpp-sbi-target-nf-id", "nfinst=" ++ instanceB)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryCustomHeadersMayBeUsed.watch : Watch mandatoryCustomHeadersMayBeUsed where read := inMessages fun x => [x]

/-- A message may have the headers of Table 5.2.3.3-1 for the uses that this table gives (`allowedOptionalCustomHeaders`). -/
abbrev optionalCustomHeadersMayBeUsed : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := called allowedOptionalCustomHeaders x = true
  demands x := hasOneCalled allowedOptionalCustomHeaders x = true
  respected := fullSubscription
  broken := { sender := anAmf, request := aGet [("3gpp-sbi-retry-info", "no-retries")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalCustomHeadersMayBeUsed.watch : Watch optionalCustomHeadersMayBeUsed where read := inMessages fun x => [x]

/-- Any message may have headers whose name begins with 3gpp-Sbi-Discovery-. -/
abbrev discoveryHeadersMayBeInAnyMessage : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.2.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies _ := True
  demands x := x.headers.any (fun h => isDiscovery h.1) = true
  respected := full401
  broken := { sender := anAmf, request := aGet }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryHeadersMayBeInAnyMessage.watch : Watch discoveryHeadersMayBeInAnyMessage where read := inMessages fun x => [x]

/-! ## What a relay does with a header -/

/-- How many entries the Via header of these headers has. -/
def viaEntries (headers : List (String × String)) : Nat := match headerIn headers "via" with | some v => (elementsOf v).length | none => 0

/-- A message that a proxy, an SCP or a SEPP sends on. `received`: the headers of the message that it received.
From: 29.500 5.2.2.2, 29.500 5.2.3.2.1
Also: forwarded message -/
structure RelayedMessage where
  relay : SbiNode
  received : List (String × String)
  sent : SbiSent
deriving DecidableEq
def relayedMessages (x : SbiSent) : List RelayedMessage := match x.carried with | some h => [⟨x.sender, h, x⟩] | none => []
/-- The parameters of 3gpp-Sbi-NF-Peer-Info that are not the same in the two messages. -/
def changedPeers (x : RelayedMessage) : List String :=
  let a := parametersIn x.received "3gpp-sbi-nf-peer-info"; let b := x.sent.parameters "3gpp-sbi-nf-peer-info"
  ((a.filter fun p => !b.contains p) ++ b.filter fun p => !a.contains p).map (·.1)

/-- A request that an SCP relays to the target that it selected. -/
def scpRelays (received sent : List (String × String)) (facts : List SbiFact := []) : RelayedMessage :=
  let received := ("host", "scp1.example.com") :: received
  ⟨anScp, received, { sender := anScp, next := some aUdm, request := aGet sent, asked := facts, facts := facts, carried := some received }⟩
/-- A response that an SCP relays. -/
def scpAnswers (status : Nat) (received sent : List (String × String)) : RelayedMessage :=
  ⟨anScp, received, { sender := anScp, next := some anAmf, request := aGet, response := some (aResponse status sent), carried := some received }⟩
def fullRelay : RelayedMessage :=
  let peers := "srcinst=" ++ instanceA ++ "; dstinst="
  scpRelays [("user-agent", "AMF-1"), ("via", "2.0 proxy"), ("3gpp-sbi-originating-network-id", "123-45"), ("3gpp-sbi-nf-peer-info", peers ++ instanceA)]
    [("user-agent", "AMF-1"), ("via", "2.0 proxy, 2.0 SCP-scp1.example.com"), ("3gpp-sbi-originating-network-id", "123-45"), ("3gpp-sbi-nf-peer-info", peers ++ instanceB ++ "; srcscp=SCP-scp1.example.com")] [.selected]

/-- HTTP proxies insert Via in what they relay; an SCP or a SEPP inserts it when it relays a request or an error response. -/
abbrev relaysInsertVia : Rule RelayedMessage where
  sources := [⟨"29.500", "5.2.2.2"⟩, ⟨"29.500", "6.10.8.3"⟩, ⟨"29.500", "6.10.10.3"⟩]
  strength := .must
  actors := ["HTTP proxy", "SCP", "SEPP"]
  applies x := x.relay.kind = .httpProxy ∨ (x.relay.kind = .scp ∨ x.relay.kind = .sepp) ∧ (x.sent.isRequest = true ∨ x.sent.isError = true)
  demands x := viaEntries x.received < viaEntries x.sent.headers
  respected := fullRelay
  broken := scpAnswers 404 [("via", "2.0 a")] [("via", "2.0 a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysInsertVia.watch : Watch relaysInsertVia where read := inMessages relayedMessages

/-- The Via entry that an SCP or a SEPP inserts, in a request or in a response, has the protocol "HTTP/2.0" or "2.0", then "SCP-" or "SEPP-" and its FQDN. -/
abbrev viaNamesTheRelay : Rule RelayedMessage where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .should
  actors := ["SCP", "SEPP"]
  applies x := (x.relay.kind = .scp ∨ x.relay.kind = .sepp) ∧ viaEntries x.received < viaEntries x.sent.headers
  demands x := ((x.sent.header "via").map fun v => ((elementsOf v).getLastD []).any fun p => ["HTTP/2.0 ", "2.0 "].any fun version => sameText p.1 (version ++ (if x.relay.kind == .scp then "SCP-" else "SEPP-") ++ x.relay.fqdn)) = some true
  respected := fullRelay
  broken := scpAnswers 404 [] [("via", "2.0 scp1.example.com")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def viaNamesTheRelay.watch : Watch viaNamesTheRelay where read := inMessages relayedMessages

/-- In a request that it forwards, the SCP leaves the User-Agent header that it received. -/
abbrev scpForwardsUserAgent : Rule RelayedMessage where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.relay.kind = .scp ∧ x.sent.isRequest = true ∧ (headerIn x.received "user-agent").isSome = true
  demands x := x.sent.header "user-agent" = headerIn x.received "user-agent"
  respected := fullRelay
  broken := scpRelays [("user-agent", "AMF-1")] [("user-agent", "SCP-1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpForwardsUserAgent.watch : Watch scpForwardsUserAgent where read := inMessages relayedMessages

/-- An SCP or a SEPP inserts 3gpp-Sbi-Originating-Network-Id only if the request does not have it: if it received the header, it sends no other value. -/
abbrev networkIdIsNotInsertedTwice : Rule RelayedMessage where
  sources := [⟨"29.500", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.relay.kind = .scp ∨ x.relay.kind = .sepp) ∧ x.sent.isRequest = true ∧ (headerIn x.received "3gpp-sbi-originating-network-id").isSome = true
  demands x := ∀ v ∈ x.sent.header "3gpp-sbi-originating-network-id", some v = headerIn x.received "3gpp-sbi-originating-network-id"
  respected := fullRelay
  broken := scpRelays [("3gpp-sbi-originating-network-id", "123-45")] [("3gpp-sbi-originating-network-id", "123-46")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkIdIsNotInsertedTwice.watch : Watch networkIdIsNotInsertedTwice where read := inMessages relayedMessages

/-- A relay may update the destination in 3gpp-Sbi-NF-Peer-Info if the receiver of the message is selected or reselected, and the SCPs and SEPPs that this header names as source or destination. -/
abbrev relaysMayUpdatePeers : Rule RelayedMessage where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "6.13.3.2"⟩]
  strength := .may
  actors := ["SCP", "SEPP"]
  applies x := (headerIn x.received "3gpp-sbi-nf-peer-info").isSome = true ∧ x.sent.hasHeader "3gpp-sbi-nf-peer-info" = true
  demands x := changedPeers x ≠ [] ∧ ∀ p ∈ changedPeers x, p ∈ ["srcscp", "srcsepp", "dstscp", "dstsepp"] ∨ SbiFact.selected ∈ x.sent.facts ∧ p ∈ ["dstinst", "dstservinst", "dstfqdn"]
  respected := fullRelay
  broken := scpRelays [("3gpp-sbi-nf-peer-info", "srcinst=a")] [("3gpp-sbi-nf-peer-info", "srcinst=b")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysMayUpdatePeers.watch : Watch relaysMayUpdatePeers where read := inMessages relayedMessages

/-! ## What User-Agent, Server and Age say -/

/-- The first part of a text up to a hyphen. -/
def beforeHyphen (s : String) : String := String.ofList (s.toList.takeWhile (· != '-'))

/-- User-Agent identifies the type of the NF that originates the request, with its name in the enumeration NFType, in any case. In a request that an SCP originates, it identifies the SCP. -/
abbrev userAgentTellsTheType : Rule SbiSent where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.isRequest = true ∧ x.originates = true ∧ x.hasHeader "user-agent" = true ∧ (x.sender.kind = .scp ∨ x.sender.kind = .nf ∧ x.sender.nfType ≠ "")
  demands x := ∃ v ∈ x.header "user-agent", if x.sender.kind = .scp then mentions v "SCP" = true else mentions v x.sender.nfType = true ∧ isNfType x.sender.nfType = true
  respected := fullSubscription
  broken := { sender := anScp, request := aGet [("user-agent", "AMF")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userAgentTellsTheType.watch : Watch userAgentTellsTheType where read := inMessages fun x => [x]

/-- User-Agent starts with the NF type, or "SCP" in a request that an SCP originates, followed by a hyphen and other information if needed. -/
abbrev userAgentStartsWithTheType : Rule SbiSent where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.isRequest = true ∧ x.originates = true ∧ x.hasHeader "user-agent" = true ∧ (x.sender.kind = .scp ∨ x.sender.kind = .nf ∧ x.sender.nfType ≠ "")
  demands x := ∃ v ∈ x.header "user-agent", sameText (beforeHyphen v) (if x.sender.kind = .scp then "SCP" else x.sender.nfType) = true
  respected := fullSubscription
  broken := { sender := anAmf, request := aGet [("user-agent", "5GC AMF")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userAgentStartsWithTheType.watch : Watch userAgentStartsWithTheType where read := inMessages fun x => [x]

/-- The Server header is "SCP-" or "SEPP-" and the FQDN when an SCP or a SEPP inserts it, and the NF type, a hyphen and the NF instance ID when an NF does. -/
abbrev serverHasTheFormat : Rule SbiSent where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.isRequest = false ∧ x.originates = true ∧ x.hasHeader "server" = true ∧ x.sender.kind ≠ .httpProxy ∧ (x.sender.kind = .nf → x.sender.nfType ≠ "" ∧ x.sender.instanceId ≠ "")
  demands x := ∃ v ∈ x.header "server", sameText v (match x.sender.kind with | .scp => "SCP-" ++ x.sender.fqdn | .sepp => "SEPP-" ++ x.sender.fqdn | _ => x.sender.nfType ++ "-" ++ x.sender.instanceId) = true
  respected := full401
  broken := { sender := aUdm, request := aGet, response := some (aResponse 404 [("server", "UDM")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverHasTheFormat.watch : Watch serverHasTheFormat where read := inMessages fun x => [x]

/-- The NF type that a Server value names when it follows the advised form of an NF: some text, a hyphen, then the NF instance ID of the sender. `none` when the value has another form, or the sender has no instance ID. -/
def serverTypePart (v id : String) : Option String :=
  if id != "" && v.endsWith ("-" ++ id) then some (String.ofList (v.toList.take (v.toList.length - id.toList.length - 1))) else none

/-- When the Server header of an NF follows the advised form, type, hyphen and NF instance ID, the type is one of the enumeration NFType, in any case. A value of another form names no type and is not judged here; the form itself is only advice: `serverHasTheFormat`. -/
abbrev serverNamesAKnownType : Rule SbiSent where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isRequest = false ∧ x.originates = true ∧ x.sender.kind = .nf ∧ ∃ v ∈ x.header "server", (serverTypePart v x.sender.instanceId).isSome = true
  demands x := ∃ v ∈ x.header "server", (serverTypePart v x.sender.instanceId).any isNfType = true
  respected := full401
  broken := { sender := aUdm, request := aGet, response := some (aResponse 404 [("server", "nginx-" ++ instanceB)]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverNamesAKnownType.watch : Watch serverNamesAKnownType where read := inMessages fun x => [x]

/-- A response has the Age header only if the origin server did not generate or validate it for this request: its sender takes it from a cache, or relays one that already had the header. -/
abbrev ageIsForCachedResponses : Rule SbiSent where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.isRequest = false ∧ x.hasHeader "age" = true
  demands x := SbiFact.fromCache ∈ x.facts ∨ (x.receivedHeader "age").isSome = true
  respected := full401
  broken := { sender := aUdm, request := aGet, response := some (aResponse 200 [("age", "7")] "{}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ageIsForCachedResponses.watch : Watch ageIsForCachedResponses where read := inMessages fun x => [x]

end FiveG.Sbi
