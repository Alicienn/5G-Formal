import FiveG.UserPlane.Paths

/-! What single clauses of 23.501 5.8.2 ask besides: which notifications follow the end of an N4 session, why a PDU session is released and with which cause, where a short prefix comes from, what detects the traffic of each type of session, when a MAC address is reported as gone, and buffering in the UPF. The acts are of a vocabulary of their own; as those of `PlaneEvents.lean`, they change no state: each says by itself all that it is judged on. -/
namespace FiveG.UserPlane
open FiveG.NrRlc (Octets)
open FiveG.Gtpu (Packs Said pack unpack join partsOf part packsIn)

/-! ## What a node says -/

/-- What a notification of the UPF event exposure service carries: the end of the subscription, data collected before the N4 session was released and not sent yet, or an event of the subscription.
From: 23.501 5.8.2.17 -/
inductive NoticeContent where
  | endOfSubscription
  | dataLeft
  | subscribedEvent
deriving DecidableEq
instance : Packs NoticeContent := packsIn [.endOfSubscription, .dataLeft, .subscribedEvent] .subscribedEvent

/-- From where an SMF takes a prefix shorter than /64: a pool provisioned in it, the PSA UPF, or the external data network.
From: 23.501 5.8.2.2.4 -/
inductive PrefixOrigin where
  | localPool
  | anchorUpf
  | externalNetwork
deriving DecidableEq
def PrefixOrigin.all : List PrefixOrigin := [.localPool, .anchorUpf, .externalNetwork]
instance : Packs PrefixOrigin := packsIn PrefixOrigin.all .localPool

/-- The kinds of detection information that a PDR may have: the CN tunnel information, the network instance, the QFI, the IP or Ethernet packet filter set, the application identifier, and the FQDN filter for DNS queries.
From: 23.501 5.8.2.4.2 -/
inductive DetectedBy where
  | cnTunnel
  | instanceOfNetwork
  | flowIdentifier
  | ipFilters
  | applicationIdentifier
  | fqdnFilter
  | ethernetFilters
deriving DecidableEq
instance : Packs DetectedBy := packsIn [.cnTunnel, .instanceOfNetwork, .flowIdentifier, .ipFilters, .applicationIdentifier, .fqdnFilter, .ethernetFilters] .cnTunnel

/-- What a node says that it did.
From: 23.501 5.8.2 -/
inductive PlaneNote where
  /-- The UPF sends an event notification to a consumer. `released`: the N4 session of the subscription has been released before. -/
  | notifies (what : NoticeContent) (released : Bool)
  /-- The SMF releases a PDU session because the static address or prefix of the subscription was added, removed or changed. `asksAnother`: the cause that it gives asks for the PDU session to be established again. -/
  | releasesForStaticAddress (asksAnother : Bool)
  /-- The UPF allocates a UE IP address and gives the SMF the addresses of these DNS servers. `ofTarget`: those that its configuration has for the target network instance. -/
  | givesDnsServers (servers ofTarget : List Nat)
  /-- The SMF takes a prefix shorter than /64 for a PDU session. `configured`: the origins that its configuration tells it to use for such a session. -/
  | takesShortPrefix (origin : PrefixOrigin) (configured : List PrefixOrigin)
  /-- The SMF gives the UPF a PDR with detection information of these kinds. `ethernet`: the PDU session is of type Ethernet; otherwise it is of type IPv4, IPv6 or IPv4v6. -/
  | givesDetection (ethernet : Bool) (kinds : List DetectedBy)
  /-- The UPF reports to the SMF that a MAC address of the UE is no longer used. `silentFor`: the time without traffic of this address; `inactivityTime`: the value given by the SMF; both in seconds. -/
  | reportsMacGone (silentFor inactivityTime : Nat)
deriving DecidableEq
instance : Said PlaneNote where
  words
    | .notifies .. => "User plane: notifies a consumer"
    | .releasesForStaticAddress .. => "User plane: releases for a static address"
    | .givesDnsServers .. => "User plane: gives DNS servers"
    | .takesShortPrefix .. => "User plane: takes a short prefix"
    | .givesDetection .. => "User plane: gives detection information"
    | .reportsMacGone .. => "User plane: reports a MAC address gone"
  data
    | .notifies w r => join [pack w, pack r]
    | .releasesForStaticAddress a => join [pack a]
    | .givesDnsServers g t => join [pack g, pack t]
    | .takesShortPrefix p c => join [pack p, pack c]
    | .givesDetection e k => join [pack e, pack k]
    | .reportsMacGone s i => join [pack s, pack i]
  ofWords w o := let l := partsOf o; match w with
    | "User plane: notifies a consumer" => some (.notifies (part l 0) (part l 1))
    | "User plane: releases for a static address" => some (.releasesForStaticAddress (part l 0))
    | "User plane: gives DNS servers" => some (.givesDnsServers (part l 0) (part l 1))
    | "User plane: takes a short prefix" => some (.takesShortPrefix (part l 0) (part l 1))
    | "User plane: gives detection information" => some (.givesDetection (part l 0) (part l 1))
    | "User plane: reports a MAC address gone" => some (.reportsMacGone (part l 0) (part l 1))
    | _ => none
/-- The event in which `node` says this. The time is the number. -/
def planeNotes (node : String) (a : PlaneNote) (n : Nat) : Event := FiveG.Gtpu.say n n node a
/-- What `f` finds in each of these acts, with the number of the event. -/
def observePlaneNotes {α : Type} (f : PlaneNote → List α) (es : List Event) : List (Nat × α) := es.flatMap fun
  | .inside n _ _ what data => match (Said.ofWords what data : Option PlaneNote) with
    | some a => (f a).map (n, ·)
    | none => []
  | .packet _ => []

/-! ## Addresses -/

/-- A release of a PDU session because the static address or prefix of the subscription has changed. `asksAnother`: its cause asks for the PDU session to be established again.
From: 23.501 5.8.2.2.1 -/
structure ReleasedForStatic where
  asksAnother : Bool
deriving DecidableEq
/-- When the SMF releases a PDU session because the static address or prefix in the subscription was added, removed or changed, the cause that it includes asks for the PDU session to be established again. -/
abbrev releaseForStaticAddressSaysWhy : Rule ReleasedForStatic where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.asksAnother = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseForStaticAddressSaysWhy.watch : Watch releaseForStaticAddressSaysWhy where read := observePlaneNotes fun
  | .releasesForStaticAddress a => [(⟨a⟩ : ReleasedForStatic)]
  | _ => []

/-- The DNS servers that a UPF gives to the SMF with a UE IP address, and those that its configuration has for the target network instance.
From: 23.501 5.8.2.2.1 -/
structure DnsServersGiven where
  servers : List Nat
  ofTarget : List Nat
deriving DecidableEq
/-- The DNS server information that the UPF gives when it allocates a UE IP address is that of the target network instance. -/
abbrev dnsServersAreOfTheTargetInstance : Rule DnsServersGiven where
  sources := [⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.servers ≠ []
  demands x := ∀ s ∈ x.servers, s ∈ x.ofTarget
  respected := ⟨[53], [53, 54]⟩
  broken := ⟨[55], [53, 54]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnsServersAreOfTheTargetInstance.watch : Watch dnsServersAreOfTheTargetInstance where read := observePlaneNotes fun
  | .givesDnsServers g t => [(⟨g, t⟩ : DnsServersGiven)]
  | _ => []

/-- One of the origins from which the SMF may take a prefix shorter than /64, for a session that gets one. `configured`: the configuration tells the SMF to use this origin; `used`: the SMF took the prefix from there.
From: 23.501 5.8.2.2.4 -/
structure PrefixTaken where
  origin : PrefixOrigin
  configured : Bool
  used : Bool
deriving DecidableEq
def prefixesTaken : PlaneNote → List PrefixTaken
  | .takesShortPrefix p c => PrefixOrigin.all.map fun o => ⟨o, c.contains o, o == p⟩
  | _ => []
/-- The SMF may take a prefix shorter than /64 from a pool provisioned in it, from the PSA UPF, or from the external data network, each when its configuration says so. -/
abbrev shortPrefixMayComeFrom : Rule PrefixTaken where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.configured = true
  demands x := x.used = true
  respected := ⟨.anchorUpf, true, true⟩
  broken := ⟨.anchorUpf, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortPrefixMayComeFrom.watch : Watch shortPrefixMayComeFrom where read := observePlaneNotes prefixesTaken

/-- The SMF takes such a prefix only from an origin that its configuration tells it to use. -/
abbrev shortPrefixComesFromTheConfiguredOrigin : Rule PrefixTaken where
  sources := [⟨"23.501", "5.8.2.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.used = true
  demands x := x.configured = true
  respected := ⟨.localPool, true, true⟩
  broken := ⟨.externalNetwork, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shortPrefixComesFromTheConfiguredOrigin.watch : Watch shortPrefixComesFromTheConfiguredOrigin where read := observePlaneNotes prefixesTaken

/-! ## Detection and MAC addresses -/

/-- The kinds of detection information that a PDR has, with the type of its PDU session.
From: 23.501 5.8.2.4.2 -/
structure DetectionGiven where
  ethernet : Bool
  kinds : List DetectedBy
deriving DecidableEq
/-- The kinds of detection information for a PDU session of type Ethernet, or of an IP type. -/
def kindsForSession (ethernet : Bool) : List DetectedBy := [.cnTunnel, .instanceOfNetwork, .flowIdentifier] ++ if ethernet then [.ethernetFilters] else [.ipFilters, .applicationIdentifier, .fqdnFilter]
/-- The detection information of a PDR combines, for an IPv4, IPv6 or IPv4v6 PDU session, the CN tunnel information, the network instance, the QFI, an IP packet filter set, an application identifier and an FQDN filter for DNS queries; for an Ethernet one, the CN tunnel information, the network instance, the QFI and an Ethernet packet filter set. It has some of these and nothing else. -/
abbrev detectionFitsTheSessionType : Rule DetectionGiven where
  sources := [⟨"23.501", "5.8.2.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies _ := True
  demands x := x.kinds ≠ [] ∧ ∀ k ∈ x.kinds, k ∈ kindsForSession x.ethernet
  respected := ⟨true, [.cnTunnel, .ethernetFilters]⟩
  broken := ⟨true, [.cnTunnel, .ipFilters]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectionFitsTheSessionType.watch : Watch detectionFitsTheSessionType where read := observePlaneNotes fun
  | .givesDetection e k => [(⟨e, k⟩ : DetectionGiven)]
  | _ => []

/-- A report that a MAC address of the UE is no longer used: the time without its traffic, and the inactivity time given by the SMF, in seconds.
From: 23.501 5.8.2.12 -/
structure MacGone where
  silentFor : Nat
  inactivityTime : Nat
deriving DecidableEq
/-- The UPF reports that a MAC address of the UE is removed only once it has seen no traffic of this address during the inactivity time that the SMF gave. -/
abbrev macIsGoneAfterTheInactivityTime : Rule MacGone where
  sources := [⟨"23.501", "5.8.2.12"⟩]
  strength := .must
  actors := ["UPF"]
  applies _ := True
  demands x := x.inactivityTime ≤ x.silentFor
  respected := ⟨60, 60⟩
  broken := ⟨59, 60⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macIsGoneAfterTheInactivityTime.watch : Watch macIsGoneAfterTheInactivityTime where read := observePlaneNotes fun
  | .reportsMacGone s i => [(⟨s, i⟩ : MacGone)]
  | _ => []

/-! ## Buffering and notifications -/

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def upfBufferingMayBeActivated.table : List (Line PlaneDeed PlaneCase) := [(.asksToBuffer, [.upConnectionDeactivated], [])]
/-- When the UP connection of a PDU session is deactivated, the SMF may activate buffering in the UPF. -/
abbrev upfBufferingMayBeActivated : Rule (Conduct PlaneDeed PlaneCase [.asksToBuffer]) where
  sources := [⟨"23.501", "5.8.2.19.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.called upfBufferingMayBeActivated.table = true
  demands x := x.done = true
  respected := ⟨.asksToBuffer, [.upConnectionDeactivated], true⟩
  broken := ⟨.asksToBuffer, [.upConnectionDeactivated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfBufferingMayBeActivated.watch : Watch upfBufferingMayBeActivated where read := planeConducts [.asksToBuffer]

/-- An event notification that the UPF sends to a consumer. `released`: the N4 session of the subscription has been released before.
From: 23.501 5.8.2.17 -/
structure NoticeSent where
  what : NoticeContent
  released : Bool
deriving DecidableEq
/-- The release of the N4 session ends the subscriptions for the UE: after it, the UPF sends for them only the notification of their end and the data collected before and not sent yet, no notification of an event. -/
abbrev endedSubscriptionsAreSilent : Rule NoticeSent where
  sources := [⟨"23.501", "5.8.2.17"⟩]
  strength := .must
  actors := ["UPF"]
  applies x := x.released = true
  demands x := x.what ≠ .subscribedEvent
  respected := ⟨.endOfSubscription, true⟩
  broken := ⟨.subscribedEvent, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedSubscriptionsAreSilent.watch : Watch endedSubscriptionsAreSilent where read := observePlaneNotes fun
  | .notifies w r => [(⟨w, r⟩ : NoticeSent)]
  | _ => []

/-! ## The subject -/

/-- Each rule of this file meets each of its cases once, and is followed. -/
def planeNotesCourse : List Event := [
  planeNotes "smf" (.releasesForStaticAddress true) 1,
  planeNotes "upf" (.givesDnsServers [53] [53, 54]) 2,
  planeNotes "smf" (.takesShortPrefix .localPool [.localPool]) 3,
  planeNotes "smf" (.takesShortPrefix .anchorUpf [.anchorUpf]) 4,
  planeNotes "smf" (.takesShortPrefix .externalNetwork [.externalNetwork]) 5,
  planeNotes "smf" (.givesDetection false [.cnTunnel, .instanceOfNetwork, .flowIdentifier, .ipFilters, .applicationIdentifier, .fqdnFilter]) 6,
  planeNotes "smf" (.givesDetection true [.cnTunnel, .instanceOfNetwork, .flowIdentifier, .ethernetFilters]) 7,
  planeNotes "upf" (.reportsMacGone 61 60) 8,
  planeSays 9 "smf" .asksToBuffer [.upConnectionDeactivated] true,
  planeNotes "upf" (.notifies .subscribedEvent false) 10,
  planeNotes "upf" (.notifies .dataLeft true) 11,
  planeNotes "upf" (.notifies .endOfSubscription true) 12]

def planeNotesSubject : Subject where
  title := "23.501: what single clauses on the user plane ask besides"
  members := [⟨releaseForStaticAddressSaysWhy.watch⟩, ⟨dnsServersAreOfTheTargetInstance.watch⟩, ⟨shortPrefixMayComeFrom.watch⟩, ⟨shortPrefixComesFromTheConfiguredOrigin.watch⟩,
    ⟨detectionFitsTheSessionType.watch⟩, ⟨macIsGoneAfterTheInactivityTime.watch⟩, ⟨upfBufferingMayBeActivated.watch⟩, ⟨endedSubscriptionsAreSilent.watch⟩]
  scenario := planeNotesCourse
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
