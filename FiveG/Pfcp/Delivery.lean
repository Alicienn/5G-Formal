import FiveG.Pfcp.FeatureReading

/-! How PFCP messages are delivered, bundled and written: 29.244 6.4, 6.5, 7.1, 7.2.1 and 7.2.1A. That a response has the number of its request is in `NodeExchanges.lean`, the flag FO in `Header.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 6.4 Reliable delivery -/

/-- A request that a PFCP entity sends, with what waits for a response at that time. `waiting`: its request to the same peer with the same sequence number. `elsewhere`: a request of it to another peer with this number waits.
From: 29.244 6.4 -/
structure RequestNumbered where
  request : Message
  waiting : Option Message := none
  elsewhere : Bool := false
deriving DecidableEq
def requestsNumbered (s : PfcpStep) : List RequestNumbered := match s.happens with
  | .passes m _ => if !isRequest m.message && m.message.responseKind.isNone then [] else
    let number := m.message.sequenceNumber.getD 0
    [⟨m.message, (s.before.waiting.get? (requestKey m)).map (·.2.message), s.before.nodes.toList.any fun (_, p) => p.name != m.target && (s.before.waiting.get? (both (oneWay m.source p.name) number)).isSome⟩]
  | _ => []

/-- While a request waits for its response, the same number goes to the same peer only with the same message, header included: it is a retransmission. -/
abbrev retransmissionIsTheSame : Rule RequestNumbered where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.waiting.isSome = true
  demands x := x.waiting = some x.request
  respected := ⟨aHeartbeat, some aHeartbeat, false⟩
  broken := ⟨aDeletion, some aHeartbeat, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmissionIsTheSame.watch : Watch retransmissionIsTheSame where read := observe requestsNumbered

/-- The sequence number of a request is not the one of a request to another peer that still waits for its response. -/
abbrev numbersAreUnique : Rule RequestNumbered where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.elsewhere = false
  respected := ⟨aHeartbeat, some aHeartbeat, false⟩
  broken := ⟨aHeartbeat, none, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def numbersAreUnique.watch : Watch numbersAreUnique where read := observe requestsNumbered

/-- What the rule below is about, and when. -/
def requestsAreHeldAndRepeated.table : List (RuleDeed × List Circumstance) := [(.queuesForEachPeer, [.requestToSend]), (.holdsTheRequest, [.requestWaits]), (.startsT1, [.requestJustSent]), (.takesTheRequestAsLost, [.t1Expired]), (.sendsItAgain, [.t1Expired, .triesLeft]), (.matchesTheResponse, [.responseComes]), (.discardsTheResponse, [.responseTwice]), (.discardsTheResponse, [.noSuchRequest])]
/-- A PFCP entity queues its requests for each peer, holds each until a response comes or it gives up, and starts T1 when it sends one. When T1 expires without response, it considers the request lost, and retransmits it as long as the retries are fewer than N1. It matches a response by its number, IP address and port, and discards one that comes twice or matches no request. -/
abbrev requestsAreHeldAndRepeated : Rule (Handling [.queuesForEachPeer, .holdsTheRequest, .startsT1, .takesTheRequestAsLost, .sendsItAgain, .matchesTheResponse, .discardsTheResponse]) where
  sources := [⟨"29.244", "6.4"⟩, ⟨"29.244", "7.6.5"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.due requestsAreHeldAndRepeated.table = true
  demands x := x.done = true
  respected := ⟨.queuesForEachPeer, [.requestToSend], true⟩
  broken := ⟨.discardsTheResponse, [.noSuchRequest], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsAreHeldAndRepeated.watch : Watch requestsAreHeldAndRepeated where read := observe (handlings [.queuesForEachPeer, .holdsTheRequest, .startsT1, .takesTheRequestAsLost, .sendsItAgain, .matchesTheResponse, .discardsTheResponse])

/-- When the retries have reached N1, the request is not sent again. -/
abbrev requestsAreNotRepeatedForEver : Rule (Handling [.sendsItAgain]) where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := .t1Expired ∈ x.known ∧ .noTriesLeft ∈ x.known
  demands x := x.done = false
  respected := ⟨.sendsItAgain, [.t1Expired, .noTriesLeft], false⟩
  broken := ⟨.sendsItAgain, [.t1Expired, .noTriesLeft], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsAreNotRepeatedForEver.watch : Watch requestsAreNotRepeatedForEver where read := observe (handlings [.sendsItAgain])

/-- Retransmissions aside, a request gets a single response. -/
abbrev requestHasOneResponse : Rule (Handling [.answersAgain]) where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := .requestAnswered ∈ x.known
  demands x := x.done = false
  respected := ⟨.answersAgain, [.requestAnswered], false⟩
  broken := ⟨.answersAgain, [.requestAnswered], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasOneResponse.watch : Watch requestHasOneResponse where read := observe (handlings [.answersAgain])

/-- When it detects that a request could not be transferred, the PFCP entity informs its application layer. -/
abbrev failureShouldBeTold : Rule (Handling [.tellsTheApplicationLayer]) where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .should
  actors := ["CP function", "UP function"]
  applies x := .transferFailed ∈ x.known
  demands x := x.done = true
  respected := ⟨.tellsTheApplicationLayer, [.transferFailed], true⟩
  broken := ⟨.tellsTheApplicationLayer, [.transferFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureShouldBeTold.watch : Watch failureShouldBeTold where read := observe (handlings [.tellsTheApplicationLayer])

/-- What the rule below is about, and when. -/
def severalRequestsMayWait.table : List (RuleDeed × List Circumstance) := [(.hasOthersWaiting, [.requestWaits]), (.choosesT1AndN1, [])]
/-- A PFCP entity may have several requests that wait for responses; T1 and N1 are its own choice. -/
abbrev severalRequestsMayWait : Rule (Handling [.hasOthersWaiting, .choosesT1AndN1]) where
  sources := [⟨"29.244", "6.4"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.due severalRequestsMayWait.table = true
  demands x := x.done = true
  respected := ⟨.hasOthersWaiting, [.requestWaits], true⟩
  broken := ⟨.choosesT1AndN1, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalRequestsMayWait.watch : Watch severalRequestsMayWait where read := observe (handlings [.hasOthersWaiting, .choosesT1AndN1])

/-! ## 6.5, 7.2.1A Bundling -/

/-- A message in its UDP packet. `bundled`: another PFCP message is in the same packet. `announced`: both functions announced BUNDL; `none`: this is not known.
From: 29.244 6.5, 29.244 7.2.1A -/
structure MessageInPacket where
  message : Message
  bundled : Bool
  announced : Option Bool := some true
deriving DecidableEq
def messagesInPackets (s : PfcpStep) : List MessageInPacket := match s.happens with
  | .passes m _ =>
    let earlier := (s.before.node m.source).lastSent.any fun q => q.number == m.number && q.target == m.target
    let both := match s.before.featuresOf .cp m.source m.target, s.before.featuresOf .up m.source m.target with | some c, some u => some (cpHas c .bundling && upHas u .bundling) | _, _ => none
    [⟨m.message, m.message.foFlag || earlier, both⟩]
  | _ => []

/-- Only session related messages share a UDP packet, and only if both functions announced the bundling. -/
abbrev onlySessionMessagesAreBundled : Rule MessageInPacket where
  sources := [⟨"29.244", "6.5"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.bundled = true
  demands x := x.message.sessionRelated = true ∧ x.announced ≠ some false
  respected := ⟨aDeletion, true, some true⟩
  broken := ⟨aHeartbeat, true, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlySessionMessagesAreBundled.watch : Watch onlySessionMessagesAreBundled where read := observe messagesInPackets

/-- When both functions announced the bundling, requests and responses about one or several sessions of the same peer may share a UDP packet. -/
abbrev sessionMessagesMayBeBundled : Rule MessageInPacket where
  sources := [⟨"29.244", "6.5"⟩, ⟨"29.244", "7.2.1A"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.announced = some true ∧ x.message.sessionRelated = true
  demands x := x.bundled = true
  respected := ⟨aDeletion, true, some true⟩
  broken := ⟨aDeletion, false, some true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMessagesMayBeBundled.watch : Watch sessionMessagesMayBeBundled where read := observe messagesInPackets

/-- A message after which another one comes in the same UDP packet has the flag FO set to 1; the last one of the packet is followed by nothing. -/
abbrev followedMessageIsFlagged : Rule InPacket where
  sources := [⟨"29.244", "7.2.1A"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := 8 ≤ x.after.length ∧ number ((x.after.drop 2).take 2) + 4 ≤ x.after.length
  demands x := x.message.foFlag = true
  respected := ⟨compose 0x25 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0, aDeletion.octets⟩
  broken := ⟨aDeletion, aDeletion.octets⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def followedMessageIsFlagged.watch : Watch followedMessageIsFlagged where read es := (passed es).map fun p => (p.number, ⟨p.message, if p.message.foFlag then p.after else p.message.octets.drop (p.message.lengthField + 4)⟩)

/-- Messages for different peer PFCP entities are not bundled together. -/
abbrev peersAreNotMixed : Rule (Handling [.putsThemTogether]) where
  sources := [⟨"29.244", "6.5"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := .differentPeers ∈ x.known
  demands x := x.done = false
  respected := ⟨.putsThemTogether, [.differentPeers], false⟩
  broken := ⟨.putsThemTogether, [.differentPeers], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peersAreNotMixed.watch : Watch peersAreNotMixed where read := observe (handlings [.putsThemTogether])

/-- Each bundled message is handled as if it had come in its own UDP packet. -/
abbrev bundledMessagesAreOrdinary : Rule (Handling [.treatsItAsAlone]) where
  sources := [⟨"29.244", "6.5"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := .messageBundled ∈ x.known
  demands x := x.done = true
  respected := ⟨.treatsItAsAlone, [.messageBundled], true⟩
  broken := ⟨.treatsItAsAlone, [.messageBundled], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bundledMessagesAreOrdinary.watch : Watch bundledMessagesAreOrdinary where read := observe (handlings [.treatsItAsAlone])

/-! ## 7.1, 7.2.1 Octets and bits -/

/-- A field of several octets, or of one: the value that its sender means, and the octets sent, the first one first.
From: 29.244 7.1 -/
structure FieldWritten where
  value : Nat
  octets : Octets
deriving DecidableEq
def fieldsWritten (s : PfcpStep) : List FieldWritten := match s.happens with | .acts _ (.writesField v o) => [⟨v, o⟩] | _ => []

/-- A PFCP message is sent in network octet order, octet 1 first. Bit 8 is the most significant bit of an octet, and the first octet of a field is the most significant one, unless the text says otherwise for the field. -/
abbrev mostSignificantOctetComesFirst : Rule FieldWritten where
  sources := [⟨"29.244", "7.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := number x.octets = x.value
  respected := ⟨258, [1, 2]⟩
  broken := ⟨258, [2, 1]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mostSignificantOctetComesFirst.watch : Watch mostSignificantOctetComesFirst where read := observe fieldsWritten

end FiveG.Pfcp
