import FiveG.NrRlc.Pdu

/-! What can happen to a UE and to the network that serves it, seen from the 5GS mobility management of 24.501, and how to write it down.
Every rule about NAS reads its situations from this vocabulary and from nothing else.

## Writing a course of events

A course of events is a `List Event`. Each event concerns **one node**: a UE, or the network as it serves one UE (its AMF and its SMF together). Any name will do, as long as it stands for one of these only: `"UE"` and `"NW"`, or `"UE1"`, `"NW1"`, `"UE2"`, `"NW2"`.

    holds 1 0 "UE" isUe,
    holds 2 0 "UE" (registered .gpp),
    happens 3 10 "UE" (isToDeregister disabling5gs),
    does 4 20 "UE" (sends .gpp (ueRequest false [.gpp] 0 gutiExample)),
    does 5 20 "UE" (starts t3521),
    happens 6 30 "UE" (receives .gpp networkAccept),
    does 7 30 "UE" (stops t3521),
    omits 8 30 "UE" (stops t3519),
    settles 9 90 "UE"

`number` increases from event to event. `time` is in microseconds. There are six things to say:

* `happens`: a **cause**. Something reaches the node or starts in it: a message arrives, a timer expires, the user or the operator decides something, lower layers indicate something.
* `does`: a **deed**. The node does this because of the last cause. `omits`: it does *not* do it, and somebody checked.
* `holds`: a **fact**. From now on this is true of the node. `ceases`: from now on it is false.
* `settles`: the node has had all the time that it needs. A message that it had to send because of what came before, and did not send, it will not send.

What is said is an `Act`. The lists below give all of them: causes, deeds, facts. Say `holds _ _ node isUe` or `holds _ _ node isNetwork` first: a node without it is never judged, so the peer of a tester needs none.

## Order

**Deeds are written after their cause, and before the next cause of the same node.** Only a message may come later: it answers any cause that came since the last `settles`.
Facts are written before the cause for which they matter. A fact lasts until the contrary is said.
A message that one node sends and the other receives is either one event, `passes number time from to access message`, or two, `does (sends ..)` and `happens (receives ..)`. Never both.
Put `settles` where a test checks that something was sent or was not, before each expiry of a timer that counts, and at the end. Nothing is deduced from the time of the events, but for the five seconds of a UE that is switched off.

## What is not written

* **The messages are complete**: once `settles` is said, a message that is not written was not sent.
* **All other deeds are optional**: what is not written is unknown, and no rule is judged on it. To say that something was not done, use `omits`.
  A deed with one value among several needs no more: when the UE enters a state, or gives a value to an update status, the other states or values are understood as omitted. Always say for which access a state is entered.
* **Facts are of two sorts.** Those of `usually` have a value from the start, that of an ordinary phone and an ordinary cell: say only what differs. All others are unknown until said, and a rule whose condition is unknown is silent.
* What follows from the events needs no fact: that a timer runs (`starts`, `stops`, `expires`), that a de-registration procedure is under way and for which accesses (the messages), that the UE is no longer registered (it entered 5GMM-DEREGISTERED or 5GMM-NULL, or got DEREGISTRATION ACCEPT).

## Messages

A message is a `Message`, a list of octets: the plain 5GS NAS message, from the extended protocol discriminator on, **before it is protected or after it is deciphered**. The content of a NAS message container is readable too.
`ueRequest`, `networkAccept`, `networkRequest`, `ueAccept` write the four de-registration messages, `registrationRequest` and `otherMessage` the ones that they collide with. A test may also write octets of its own, right or wrong.
In a capture, a message is a packet of protocol `nas-5gs` over 3GPP access, `nas-5gs-n3gpp` over non-3GPP access.

## Things of which there are several

A PDU session, an S-NSSAI, a TAI: an act that is about one of them names it with `.of`, as in `(releases.of (session 5))` or `(storesRejected forPlmn).of [1, 0, 0, 7]`.
A PDU session is given by its identity, an S-NSSAI by the octets SST and SD (or SST alone), as in the message, without the mapped one; a TAI by its six octets: PLMN, then TAC.

## Extending it

An act is a verb and names, not a constructor of a closed list. A new procedure adds definitions of acts, facts and messages, here at the end or in a file of its own, and changes none of those that exist. Use the words of the text, and give each act a verb that no other act has with another meaning.
The service request procedure (5.6.1), then the generic UE configuration update, paging and notification (5.4.4, 5.6.2, 5.6.3), were added this way: their sections, at the end, say how to write them. So were the common procedures and the faulty messages (5.4.2, 5.4.3, 5.4.6, 5.4.7, 7), and the primary authentication (5.4.1), with nodes for its EAP servers, and the NAS transport (5.4.5, 8.2.10, 8.2.11).
The general part of session management (6.1, 6.2) has its own file, `FiveG/Nas/Session/Vocabulary.lean`, which imports this one and only adds to it: what comes to the 5GSM entity, what it does, the PDU session and PDN connection facts, and the coordination with ESM; its header says how to write them, for the procedures of 6.3 to 6.6 too.
The general part of mobility management (5.3) has its own file too, `FiveG/Nas/Mobility/Vocabulary.lean`, which imports the session vocabulary and only adds to it: what comes to the 5GMM entity (`mmCause`), what it does (`mmDeed`), and the facts of 5.3, each set before the cause; its header says how to write them.
The general clauses 4.6 to 4.30 have theirs, `FiveG/Nas/General/Vocabulary.lean`, which imports the mobility vocabulary and only adds to it: what reaches a node or starts in it (`genCause`), what it does (`genDeed`), and the facts of those clauses; its header says how to write them.
The registration procedure (5.5.1) has its own too, `FiveG/Nas/Registration/Vocabulary.lean`, which imports the general one and only adds to it: what reaches a node or starts in it (`regCause`), what it does (`regDeed`), and the facts of 5.5.1. The refusal of a registration, that the rules about the other refusals read too, is in `FiveG/Nas/Registration/Rejection.lean`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets octets)

/-- The access of a UE to the 5GS: 3GPP access, or non-3GPP access. Wireline access counts as non-3GPP access.
From: 24.501 4.7.1, 24.501 9.11.2.1A
Also: Access type -/
inductive Access where
  | gpp
  | non
deriving DecidableEq

def Access.all : List Access := [.gpp, .non]
def Access.other : Access → Access | .gpp => .non | .non => .gpp

/-- The octets of a plain 5GS NAS message.
From: 24.501 9.1.1
Differs: FiveG.NrRlc.Octets, the same octets with the name that says what they are; FiveG.Diameter.Message, a message of another protocol; FiveG.Pfcp.Message, a message of another protocol; FiveG.Http.Message, a message of another protocol -/
abbrev Message := Octets

/-- One thing that can be said of a node: a cause, a deed or a fact. `verb`: what it is, `name`: of what, in the words of the text, `value`: which one of several that exclude each other, such as a state.
`access`: for which access, when it matters. `about`: the message, the PDU session, the S-NSSAI or the TAI concerned.
From: none, it is the form of everything that this vocabulary says
Differs: FiveG.NrRlc.Act, the closed list of what an RLC entity does, where this is open to other procedures -/
structure Act where
  verb : String
  name : String := ""
  value : String := ""
  access : Option Access := none
  about : Octets := []
deriving DecidableEq

def Act.over (a : Act) (x : Access) : Act := { a with access := some x }
def Act.of (a : Act) (thing : Octets) : Act := { a with about := thing }

/-- How an act is meant: cause, deed done, deed omitted, fact that holds, fact that ceases, all is settled.
From: none, it is how this vocabulary uses an act -/
inductive Saying where
  | cause
  | deed
  | omission
  | fact
  | noFact
  | settled
deriving DecidableEq

def Saying.all : List Saying := [.cause, .deed, .omission, .fact, .noFact, .settled]

/-! ## Acts as events

In a capture, an act is a line with `inside` as protocol, the node as source, the verb as destination and `payload` as data: the place of the saying in its list, the access (0, 1 for 3GPP, 2 for non-3GPP), then the length of the name and the name, the length of the value and the value, and `about`. Names are ASCII. -/

def letters (s : String) : Octets := s.toList.map (·.toNat.toUInt8)
def word (o : Octets) : String := String.ofList (o.map (Char.ofNat ·.toNat))
def Act.payload (a : Act) (s : Saying) : Octets :=
  (Saying.all.idxOf s).toUInt8 :: (match a.access with | none => 0 | some .gpp => 1 | some .non => 2) :: a.name.length.toUInt8 :: letters a.name ++ a.value.length.toUInt8 :: letters a.value ++ a.about

def say (s : Saying) (number time : Nat) (node : String) (a : Act) : Event := .inside number time node a.verb (a.payload s)
def happens := say .cause
def does := say .deed
def omits := say .omission
def holds := say .fact
def ceases := say .noFact
def settles (number time : Nat) (node : String) : Event := say .settled number time node { verb := "settles" }

/-- A message seen on its way: `sender` sends it and `receiver` receives it. -/
def passes (number time : Nat) (sender receiver : String) (x : Access) (m : Message) : Event :=
  .packet ⟨number, time, match x with | .gpp => "nas-5gs" | .non => "nas-5gs-n3gpp", sender, receiver, m, none⟩

/-- Several things said of one node in a row, numbered from `first`. The time is the number. -/
def story (first : Nat) (node : String) (l : List (Saying × Act)) : List Event := l.zipIdx.map fun ((s, a), i) => say s (first + i) (first + i) node a

def Act.read (verb : String) (o : Octets) : Option (Saying × Act) := match o with
  | s :: x :: n :: r => (Saying.all[s.toNat]?).bind fun s =>
    let name := r.take n.toNat
    match r.drop n.toNat with
    | k :: r => some (s, ⟨verb, word name, word (r.take k.toNat), if x == 1 then some .gpp else if x == 2 then some .non else none, r.drop k.toNat⟩)
    | [] => none
  | _ => none

/-! ## Messages as acts -/

/-- A deed: the node hands this message to lower layers, over this access. -/
def sends (x : Access) (m : Message) : Act := { verb := "sends", access := some x, about := m }
/-- A cause: the node receives this message, over this access. -/
def receives (x : Access) (m : Message) : Act := { verb := "receives", access := some x, about := m }

/-! ### Writing messages -/

/-- An optional information element of format TLV. -/
def tlv (iei : UInt8) (value : Octets) : Octets := iei :: value.length.toUInt8 :: value
/-- One of format TLV-E. -/
def tlvE (iei : UInt8) (value : Octets) : Octets := iei :: octets 2 value.length ++ value
/-- The 5GMM cause IE, of format TV. -/
def causeIe (cause : Nat) : Octets := [0x58, cause.toUInt8]

def accessBits (l : List Access) : Nat := (if .gpp ∈ l then 1 else 0) + (if .non ∈ l then 2 else 0)

/-- DEREGISTRATION REQUEST from the UE. `accesses`: its access type. `ksi`: the NAS key set identifier, with its TSC bit. `identity`: the contents of the 5GS mobile identity IE. `ies`: the optional IEs, one after the other. -/
def ueRequest (switchOff : Bool) (accesses : List Access) (ksi : Nat) (identity : Octets) (ies : Octets := []) : Message :=
  [0x7e, 0x00, 0x45, (ksi * 16 + (if switchOff then 8 else 0) + accessBits accesses).toUInt8] ++ octets 2 identity.length ++ identity ++ ies
/-- DEREGISTRATION ACCEPT from the network. -/
def networkAccept : Message := [0x7e, 0x00, 0x46]
/-- DEREGISTRATION REQUEST from the network. `reregister`: "re-registration required". -/
def networkRequest (reregister : Bool) (accesses : List Access) (ies : Octets := []) : Message :=
  [0x7e, 0x00, 0x47, ((if reregister then 4 else 0) + accessBits accesses).toUInt8] ++ ies
/-- DEREGISTRATION ACCEPT from the UE. -/
def ueAccept : Message := [0x7e, 0x00, 0x48]
/-- REGISTRATION REQUEST, as far as the 5GS mobile identity. `type`: the 5GS registration type value: 1 initial, 2 mobility updating, 3 periodic updating, 4 emergency, 5 SNPN onboarding, 6 disaster roaming mobility, 7 disaster roaming initial. -/
def registrationRequest (type : Nat) (identity : Octets) (ies : Octets := []) : Message := [0x7e, 0x00, 0x41, (0x70 + type).toUInt8] ++ octets 2 identity.length ++ identity ++ ies
/-- Another 5GMM message, by its message type (24.501 9.7), with all that follows the message type. -/
def otherMessage (type : UInt8) (rest : Octets := []) : Message := [0x7e, 0x00, type] ++ rest

/-- The contents of a 5GS mobile identity IE with a 5G-GUTI. -/
def gutiIdentity (plmn : Octets) (rest : Octets) : Octets := 0xf2 :: plmn ++ rest
def gutiExample : Octets := gutiIdentity [0x00, 0xf1, 0x10] [1, 0, 0x40, 0, 0, 0, 1]
def suciExample : Octets := [0x01, 0x00, 0xf1, 0x10, 0xf0, 0xff, 0, 0, 0x21, 0x43]
def imeiExample : Octets := [0x3b, 0x21, 0x43, 0x65, 0x87, 0x09, 0x21, 0x43]

/-! ## Facts -/

def fact (name : String) : Act := { verb := "is", name := name }
/-- The node is a UE. -/
def isUe := fact "a UE"
/-- The node is the network that serves one UE: AMF and SMF. The facts below about the UE are then what the AMF knows of the UE. -/
def isNetwork := fact "the network"

/-! ### Registration -/

/-- The UE is in 5GMM-REGISTERED for this access. -/
def registered (x : Access) : Act := (fact "registered").over x
/-- The UE is in 5GMM-REGISTERED-INITIATED for this access. -/
def registering (x : Access) : Act := (fact "registering").over x
/-- The UE is registering or has registered to the same PLMN over both accesses. -/
def samePlmnOnBoth := fact "registered in the same PLMN over both accesses"
/-- The UE is in 5GMM-CONNECTED mode for this access; it is in 5GMM-IDLE mode when this ceases. -/
def connected (x : Access) : Act := (fact "in 5GMM-CONNECTED mode").over x
def registeredForEmergency := fact "registered for emergency services"
def registeredForOnboarding := fact "registered for onboarding services in SNPN"
/-- The UE is performing initial registration for onboarding services in SNPN. -/
def registeringForOnboarding := fact "performing initial registration for onboarding services in SNPN"
def registeredForDisasterRoaming := fact "registered for disaster roaming services"
/-- The subscription only allows for configuration of SNPN subscription parameters in PLMN via the user plane. -/
def onlyForSnpnConfiguration := fact "allowed by its subscription only configuration of SNPN subscription parameters in PLMN via the user plane"
/-- The UE has a valid 5G-GUTI. `gutiIs`: this is the one, as the contents of a 5GS mobile identity IE. -/
def hasValidGuti := fact "in possession of a valid 5G-GUTI"
def gutiIs (identity : Octets) : Act := (fact "known by the 5G-GUTI").of identity
/-- The UE has a valid SUCI, or can generate one. -/
def hasValidSuci := fact "in possession of a valid SUCI"
/-- The SUCI stored with timer T3519. Without this fact it is the last SUCI that the UE sent in a DEREGISTRATION REQUEST or a REGISTRATION REQUEST. -/
def storedSuciIs (identity : Octets) : Act := (fact "known by the stored SUCI").of identity

/-! ### What the UE is, supports and is configured for -/

/-- The UE operates in single-registration mode. -/
def singleRegistration := fact "operating in single-registration mode"
def n1ModeOnly := fact "supporting N1 mode only"
def supportsS1 := fact "supporting S1 mode"
def supportsAGbOrIu := fact "supporting A/Gb or Iu mode"
/-- The UE operates in SNPN access operation mode. -/
def snpnMode := fact "operating in SNPN access operation mode"
/-- The UE supports access to an SNPN using credentials from a credentials holder. -/
def supportsCredentialsHolder := fact "supporting access to an SNPN using credentials from a credentials holder"
def supportsEquivalentSnpns := fact "supporting equivalent SNPNs"
/-- The UE supports access to an SNPN providing access for localized services in SNPN, and this access has been enabled. -/
def localizedServicesEnabled := fact "enabled for access for localized services in SNPN"
/-- EAP based primary authentication using EAP-AKA' or 5G AKA was performed in the current SNPN. -/
def akaInSnpn := fact "authenticated in the current SNPN with EAP-AKA' or 5G AKA"
def supportsExtendedRejectedNssai := fact "supporting extended rejected NSSAI"
def supportsExtendedCagList := fact "supporting extended CAG information list"
def supportsCag := fact "supporting CAG"
def supportsMint := fact "supporting MINT"
def supportsUtilizationControl := fact "supporting access technology utilization control"
/-- The UE supports UAS services. `requestsUas`: it requested UAS services. -/
def supportsUas := fact "supporting UAS services"
def requestsUas := fact "requesting UAS services"
/-- The UE has indicated "NonSATLSP supported". -/
def nonSatLspSupported := fact "one that indicated NonSATLSP supported"
/-- The UE also supports the registration procedure over the other access than the one of the de-registration. -/
def supportsOtherAccess := fact "supporting the registration procedure over the other access"
/-- The same, to the same PLMN. -/
def supportsOtherAccessToSamePlmn := fact "supporting the registration procedure over the other access to the same PLMN"
/-- The UE is configured to use timer T3245. -/
def usesT3245 := fact "configured to use timer T3245"
def iabNode := fact "operating as an IAB-node"
def is5gRg := fact "a 5G-RG"
/-- At least one AUN3 device connected to the 5G-RG has not been successfully de-registered. An AUN3 device for which the 5G-RG acts is a node of its own. -/
def hasRegisteredAun3 := fact "connected to an AUN3 device that is still registered"
/-- The node is the W-AGF acting on behalf of the FN-BRG. -/
def actsForFnBrg := fact "the W-AGF acting on behalf of the FN-BRG"
/-- Event-triggered unavailability: the UE is able to store its 5GMM and 5GSM contexts. -/
def canStoreContexts := fact "able to store its 5GMM and 5GSM contexts"
/-- The network indicated support for the unavailability period in the last registration procedure. -/
def unavailabilitySupported := fact "told that the network supports the unavailability period"
/-- The use of the unavailability period is due to NR satellite access discontinuous coverage. -/
def discontinuousCoverage := fact "in NR satellite access discontinuous coverage"
/-- The UE needs to send IEs that are not cleartext IEs. -/
def needsNonCleartext := fact "in need of sending non-cleartext IEs"
/-- The conditions of 23.122 annex C for leaving the PLMN due to SOR are met. -/
def annexCConditions := fact "under the conditions of 23.122 annex C"
/-- One or more Tsor-cm timers were running and have stopped. -/
def tsorTimersStopped := fact "one whose running Tsor-cm timers have stopped"
/-- The UE is in a suitable cell, or moves to one. -/
def inSuitableCell := fact "in or moving to a suitable cell"
/-- The de-registration is still needed, or required. -/
def stillNeeded := fact "still in need of the de-registration"
/-- Mapped S-NSSAIs are required for the S-NSSAIs that are rejected, as 4.6.1 says. -/
def mappedRequired := fact "in need of mapped S-NSSAIs"

/-! ### The cell and the PLMN -/

/-- The current cell belongs to an SNPN. -/
def snpnCell := fact "in a cell belonging to an SNPN"
/-- The SNPN has a globally-unique SNPN identity. -/
def globallyUniqueSnpn := fact "in an SNPN with a globally-unique SNPN identity"
/-- The SNPN is an SNPN selected for localized services in SNPN. -/
def localizedSnpn := fact "in an SNPN selected for localized services in SNPN"
/-- The UE has a valid subscription for the SNPN. -/
def hasSnpnSubscription := fact "in possession of a valid subscription for the SNPN"
def cagCell := fact "in a CAG cell"
/-- A CAG-ID of the cell is authorized based on the "allowed CAG list" of the UE for the current PLMN. -/
def cellCagAuthorized := fact "in a cell with a CAG-ID authorized by the allowed CAG list"
/-- The entry for the current PLMN in the "CAG information list" exists; it exists once the list is updated. -/
def hasCagEntry := fact "in possession of a CAG information list entry for the current PLMN"
def hasUpdatedCagEntry := fact "left with a CAG information list entry for the current PLMN"
/-- The UE has a stored "CAG information list". -/
def hasCagList := fact "in possession of a CAG information list"
/-- This entry has an "indication that the UE is only allowed to access 5GS via CAG cells". Say it as it is once the list is updated. -/
def onlyViaCag := fact "only allowed to access 5GS via CAG cells"
/-- One or more CAG-IDs are authorized based on the "allowed CAG list" for the current PLMN, once it is updated. -/
def someCagAuthorized := fact "authorized for one or more CAG-IDs of the current PLMN"
/-- The current PLMN is the HPLMN or an EHPLMN. -/
def inHomePlmn := fact "in the HPLMN or an EHPLMN"
/-- The CAG information received contains an entry for the serving VPLMN. -/
def cagListHasServingEntry := fact "given a CAG information list with an entry for the serving VPLMN"
/-- The access is satellite NG-RAN access. -/
def satelliteAccess := fact "in satellite NG-RAN access"
/-- The access is NG-RAN access where the PLMN supports selected features normally applied in the satellite access. -/
def satelliteFeatures := fact "in NG-RAN access with selected satellite features"
def wirelineAccess := fact "in a wireline access network"
/-- The PLMN is a forbidden PLMN of the UE; it is an allowable PLMN when this ceases. -/
def forbiddenPlmn := fact "in a forbidden PLMN"
/-- Serving PLMN, and an equivalent PLMN: three octets as in a TAI. -/
def servingPlmn (plmn : Octets) : Act := (fact "served by the PLMN").of plmn
def equivalentPlmn (plmn : Octets) : Act := (fact "given the equivalent PLMN").of plmn
/-- The current TAI is in the TAI list. -/
def inTaiList := fact "in a tracking area of its TAI list"
/-- With `.of` a TAI: it is already in the list for roaming, or for regional provision of service. -/
def alreadyForRoaming := fact "aware of the TAI as forbidden for roaming"
def alreadyForRegional := fact "aware of the TAI as forbidden for regional provision of service"
/-- The access category with which the access attempt was associated. -/
def accessCategory (n : Nat) : Act := (fact "attempting access with the category").of [n.toUInt8]
/-- General NAS level mobility management congestion control is active. -/
def congestionControl := fact "under general NAS level mobility management congestion control"
/-- The AMF has a new disaster return wait range, or a new "CAG information list" (or its deletion), for the UE. -/
def hasNewWaitRange := fact "to be given a new disaster return wait range"
def hasNewCagList := fact "to be given a new CAG information list"

/-! ### PDU sessions. All of them with `.of (session n)` -/

def session (n : Nat) : Octets := [n.toUInt8]
/-- The PDU session exists and has user plane resources established on this access. A PDU session that is not an MA PDU session is over one access. -/
def sessionOn (x : Access) : Act := (fact "a PDU session on").over x
def maSession := fact "an MA PDU session"
/-- The MA PDU session has a PDN connection as a user-plane resource. -/
def pdnLeg := fact "an MA PDU session with a PDN connection as a user-plane resource"
/-- The PDU session is associated with one or more multicast MBS sessions. -/
def inMulticast := fact "a PDU session associated with a multicast MBS session"
/-- The PDU session is an emergency PDU session. -/
def emergencySession := fact "an emergency PDU session"

/-! ### Slices -/

/-- The UE has an allowed NSSAI for the current PLMN or SNPN; a configured NSSAI. -/
def hasAllowedNssai := fact "in possession of an allowed NSSAI"
def hasConfiguredNssai := fact "in possession of a configured NSSAI"
/-- An S-NSSAI of the allowed NSSAI or of the configured NSSAI is not in the rejected NSSAI. -/
def someSliceNotRejected := fact "left with an S-NSSAI of the allowed or configured NSSAI that is not rejected"
/-- An S-NSSAI of the default configured NSSAI is not rejected. -/
def someDefaultNotRejected := fact "left with an S-NSSAI of the default configured NSSAI that is not rejected"
/-- An S-NSSAI is rejected due to "S-NSSAI not available in the current registration area". -/
def someRejectedInArea := fact "refused an S-NSSAI for the current registration area"
/-- Each S-NSSAI of the configured NSSAI if available or, without allowed and configured NSSAI, of the default configured NSSAI, was rejected for the current PLMN or SNPN or for a failed or revoked NSSAA. -/
def allRejectedForGood := fact "refused every S-NSSAI for the PLMN or for a failed or revoked NSSAA"
/-- The UE has rejected NSSAI for the maximum number of UEs reached, and wants to obtain services in the current serving cell without a PLMN or SNPN selection. -/
def waitsForRoom := fact "waiting for S-NSSAIs rejected for the maximum number of UEs"

/-- The facts that have a value from the start: those of an ordinary phone in an ordinary cell. All others are unknown until said. -/
def usually : List (Act × Bool) :=
  ([registeredForEmergency, registeredForOnboarding, registeringForOnboarding, registeredForDisasterRoaming, onlyForSnpnConfiguration, snpnMode, supportsCredentialsHolder, supportsEquivalentSnpns, localizedServicesEnabled,
    akaInSnpn, supportsUas, iabNode, is5gRg, hasRegisteredAun3, actsForFnBrg, discontinuousCoverage, tsorTimersStopped, snpnCell, cagCell, onlyViaCag, congestionControl, localizedSnpn, satelliteAccess, satelliteFeatures, wirelineAccess] : List Act).map (·, false)

/-! ## Causes

Besides `receives`. -/

/-- The node is to de-register the UE, for this reason: the user, upper layers, the operator or another procedure wants it. Say before for which accesses, with `wanted`. -/
def isToDeregister (reason : String) : Act := { verb := "is to de-register", name := reason }
/-- The de-registration that is wanted is for this access, or not. -/
def wanted (x : Access) : Act := (fact "to be de-registered").over x

/-! ### Reasons of the UE -/
def switchOff := "switch off"
def usimRemoval := "USIM removal"
def eCallInactivity := "eCall inactivity procedure"
def disabling5gs := "disabling of 5GS services"
/-- An event would make the UE unavailable for a certain period. -/
def unavailability := "unavailability of the UE"
/-- The UE determines to obtain service on a higher priority PLMN due to SOR: the last running Tsor-cm timer expired or was stopped (23.122 annex C). -/
def steering := "steering of roaming"
/-- The UE received "Disaster roaming is disabled in the UE" in a UE parameters update transparent container. -/
def disasterRoamingDisabled := "disaster roaming disabled in the UE"
/-- The UE, registered for disaster roaming over 3GPP access, has successfully registered over non-3GPP access on another PLMN. -/
def registeredElsewhere := "registered over non-3GPP access on another PLMN"
/-- Upper layers indicate that emergency services are no longer required. -/
def emergencyOver := "emergency services no longer required"
/-- The UE has completed the configuration of one or more entries of the "list of subscriber data". -/
def subscriberDataConfigured := "list of subscriber data configured"
def otherReason := "another reason"
def ueReasons : List String := [switchOff, usimRemoval, eCallInactivity, disabling5gs, unavailability, steering, disasterRoamingDisabled, registeredElsewhere, emergencyOver, subscriberDataConfigured, otherReason]

/-! ### Reasons of the network -/
/-- Failure or revocation of network slice-specific authentication and authorization (4.6.2.4). -/
def nssaaFailure := "NSSAA failure or revocation"
/-- Mobility management based network slice admission control (4.6.2.5). -/
def sliceAdmission := "network slice admission control"
def cagRestrictions := "CAG restrictions"
/-- The UE is in a location where the network is not allowed to operate. -/
def locationNotAllowed := "location where the PLMN is not allowed to operate"
/-- The AMF needs to update the access technology utilization control information. -/
def utilizationUpdate := "access technology utilization control update"
/-- Unsuccessful outcome of an ongoing UUAA-MM procedure; UUAA revocation notified by the UAS-NF; change of the aerial UE subscription information. -/
def uuaaFailure := "unsuccessful UUAA-MM"
def uuaaRevocation := "UUAA revocation"
def aerialSubscription := "change of the aerial UE subscription"
/-- A disaster condition no longer applies in the current location of the UE. -/
def disasterOver := "end of the disaster condition"
/-- Every TAI that the satellite NG-RAN gave is forbidden, for roaming or for regional provision of service. -/
def satelliteTaisForbidden := "all TAIs of the satellite NG-RAN forbidden"
def iabNotAuthorized := "IAB-node operation not authorized"
/-- The UE is no longer allowed to operate as MBSR; it becomes allowed. -/
def mbsrNoLonger := "MBSR operation no longer allowed"
def mbsrNow := "MBSR operation becoming allowed"
/-- The implementation specific timer expires for a UE that stays registered for onboarding, or for configuration of SNPN subscription parameters only. -/
def onboardingTooLong := "expiry of the implementation specific timer for onboarding"
/-- Any other; also the answer to a DEREGISTRATION REQUEST of a UE that is not authorized in its cell, for which it is not necessary to say anything. -/
def otherNetworkReason := "another reason of the network"
def networkReasons : List String := [nssaaFailure, sliceAdmission, cagRestrictions, locationNotAllowed, utilizationUpdate, uuaaFailure, uuaaRevocation, aerialSubscription, disasterOver, satelliteTaisForbidden, iabNotAuthorized, mbsrNoLonger, mbsrNow, onboardingTooLong, otherNetworkReason]

/-- What the network has decided for the de-registration: the UE should re-register; the UE is allowed to operate as a UE, though not as MBSR; a 5GMM cause is provided, this one. -/
def reregistrationNeeded := fact "to re-register to the network"
def allowedAsUe := fact "allowed to operate as a UE"
def causeProvided := fact "to be given a 5GMM cause"
/-- The network needs to inform the UE that it is deregistered, and does not only de-register it locally; it informs the UE of S-NSSAIs that were rejected. -/
def toBeInformed := fact "to be informed of the de-registration"
def rejectsSlices := fact "to be informed of rejected S-NSSAIs"

/-! ### Timers and lower layers -/

def expires (timer : String) : Act := { verb := "expires", name := timer }
/-- For a timer that is associated with an S-NSSAI, such as T3526, add `.of`. -/
def t3245 := "T3245"
def t3346 := "T3346"
def t3396 := "T3396"
def t3502 := "T3502"
def t3519 := "T3519"
def t3521 := "T3521"
def t3522 := "T3522"
def t3526 := "T3526"
def t3584 := "T3584"
def t3585 := "T3585"
/-- 5GSM back-off timers not related to congestion control (24.501 6.2.12); ESM ones (24.301 6.3.6). -/
def backOff5gsm := "5GSM back-off timers not related to congestion control"
def backOffEsm := "ESM back-off timers not related to congestion control"
/-- The implementation-dependent time that a UE waits once the RRC connection has been suspended. -/
def ueWait := "implementation-dependent time"
/-- The timer associated with an entry of the list of PLMNs, or LSP PLMNs, not allowed to operate at the present UE location (4.23.2). -/
def locationTimer := "timer of the PLMN not allowed at the present UE location"
def timers : List String := [t3245, t3346, t3396, t3502, t3519, t3521, t3522, t3584, t3585, backOff5gsm, backOffEsm, ueWait]

def indication (name : String) : Act := { verb := "is told", name := name }
/-- Lower layer failure, or release of the N1 NAS signalling connection. For the normal release that follows a procedure, it is the same cause. -/
def lowerLayerFailure := indication "lower layer failure"
def n1Released := indication "N1 NAS signalling connection released"
/-- The access attempt is barred; the barring is alleviated for its access category. -/
def accessBarred := indication "access attempt barred"
def barringAlleviated := indication "barring alleviated"
/-- Access barring is applicable for all access categories except 0 and 2, or except 0. The category of the attempt is the fact `accessCategory`. -/
def allBarredBut02 := indication "all access categories barred except 0 and 2"
def allBarredBut0 := indication "all access categories barred except 0"
/-- Lower layers indicate that the DEREGISTRATION REQUEST, or the DEREGISTRATION ACCEPT, could not be transmitted. Say with `inTaiList` whether the current TAI is still in the list. -/
def requestNotTransmitted := indication "transmission failure of DEREGISTRATION REQUEST"
def acceptNotTransmitted := indication "transmission failure of DEREGISTRATION ACCEPT"
def rrcSuspended := indication "RRC connection suspended"
/-- The UE is now in a cell whose TAI is not in its TAI list. -/
def leavesTaiList := indication "current TAI not in the TAI list"
/-- A registration procedure of the UE is successfully completed over this access. For a mobility or periodic update, it is the same cause. -/
def registrationSucceeds (x : Access) : Act := (indication "registration completed").over x
/-- Upper layers request establishing an emergency PDU session. -/
def emergencySessionAsked := indication "emergency PDU session requested"

/-! ### What ends an invalidity or a rejection -/

/-- The UE is off, or its UICC is out. For the wish to switch it off, or the removal that starts a procedure, use `isToDeregister`. -/
def isOff := indication "power off"
def uiccRemoved := indication "UICC removed"
/-- The entry of the "list of subscriber data" that the UE uses, with the SNPN identity of the current SNPN, is updated. -/
def subscriberDataUpdated := indication "list of subscriber data updated"
def leavesRegistrationArea := indication "out of the current registration area"
/-- The UE is now served by another PLMN or SNPN. -/
def changesPlmn := indication "another PLMN or SNPN"

/-! ## Deeds

Besides `sends`. -/

def starts (timer : String) : Act := { verb := "starts", name := timer }
/-- The timer starts with the value that the message received gives for it. Say it together with `starts`. -/
def startsAsReceived (timer : String) : Act := { verb := "starts with the received value", name := timer }
/-- The timer starts with a value that is implementation specific. -/
def startsOwnValue (timer : String) : Act := { verb := "starts with its own value", name := timer }
def stops (timer : String) : Act := { verb := "stops", name := timer }

/-- The node enters a 5GMM state for an access. Give the substate where the text does: `"5GMM-DEREGISTERED.PLMN-SEARCH"`. -/
def enters (state : String) : Act := { verb := "enters the state", value := state }
def deregistered := "5GMM-DEREGISTERED"
def deregisteredInitiated := "5GMM-DEREGISTERED-INITIATED"
def nullState := "5GMM-NULL"
def normalService := "5GMM-DEREGISTERED.NORMAL-SERVICE"
def limitedService := "5GMM-DEREGISTERED.LIMITED-SERVICE"
def attemptingRegistration := "5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION"
def plmnSearch := "5GMM-DEREGISTERED.PLMN-SEARCH"
def noSupi := "5GMM-DEREGISTERED.NO-SUPI"
def states : List String := [deregistered, deregisteredInitiated, nullState, normalService, limitedService, attemptingRegistration, plmnSearch, noSupi, "5GMM-DEREGISTERED.NO-CELL-AVAILABLE", "5GMM-DEREGISTERED.eCALL-INACTIVE",
  "5GMM-DEREGISTERED.INITIAL-REGISTRATION-NEEDED", "5GMM-REGISTERED", "5GMM-REGISTERED-INITIATED", "5GMM-SERVICE-REQUEST-INITIATED"]
def entersEmm (state : String) : Act := { verb := "enters the EMM state", value := state }
def emmDeregistered := "EMM-DEREGISTERED"

/-- The UE sets its 5GS update status, or its EPS update status. -/
def setsUpdateStatus (status : String) : Act := { verb := "sets the 5GS update status", value := status }
def notUpdated := "5U2 NOT UPDATED"
def roamingNotAllowed := "5U3 ROAMING NOT ALLOWED"
def setsEpsStatus (status : String) : Act := { verb := "sets the EPS update status", value := status }
def epsNotUpdated := "EU2 NOT UPDATED"
def epsRoamingNotAllowed := "EU3 ROAMING NOT ALLOWED"
/-- The UE stores its 5GS update status as 5.1.3.2.2 says. -/
def storesUpdateStatus : Act := { verb := "stores", name := "5GS update status" }

/-- Say `deletes` also when there was nothing left to delete. -/
def deletes (item : String) : Act := { verb := "deletes", name := item }
def guti5g := "5G-GUTI"
def lastTai := "last visited registered TAI"
def taiList := "TAI list"
def ngKsi := "ngKSI"
def equivalentPlmns := "list of equivalent PLMNs"
def equivalentSnpns := "list of equivalent SNPNs"
def suciItem := "stored SUCI"
def guti4g := "4G-GUTI"
def epsLastTai := "EPS last visited registered TAI"
def epsTaiList := "EPS TAI list"
def eKsi := "eKSI"
def rejectedNssai := "rejected NSSAI as 4.6.2.2 says"
def waitRange := "disaster return wait range"
def aun3Contexts := "contexts of the AUN3 devices behind the 5G-RG"
def radioCapability := "UE radio capability information or UE radio capability ID"

def stores (item : String) : Act := { verb := "stores", name := item }
/-- The UE stores the current TAI in a list; "of the SNPN": for the current SNPN and the selected PLMN subscription or the selected entry of the "list of subscriber data"; "with GINs": along with the GINs broadcast by the SNPN, if any. -/
def currentTaiRoaming := "current TAI in 5GS forbidden tracking areas for roaming"
def currentTaiRegional := "current TAI in 5GS forbidden tracking areas for regional provision of service"
def currentTaiRoamingSnpn := "current TAI in 5GS forbidden tracking areas for roaming, of the SNPN"
def currentTaiRegionalSnpn := "current TAI in 5GS forbidden tracking areas for regional provision of service, of the SNPN"
def currentTaiRoamingGin := "current TAI in 5GS forbidden tracking areas for roaming, of the SNPN, with GINs"
def currentTaiRegionalGin := "current TAI in 5GS forbidden tracking areas for regional provision of service, of the SNPN, with GINs"
/-- The TAIs of the current registration area in the list for roaming, remembering that this is for a rejected S-NSSAI; for an SNPN, and for its selected entry. -/
def areaTaisRoaming := "TAIs of the registration area in 5GS forbidden tracking areas for roaming, for a rejected S-NSSAI"
def areaTaisRoamingSnpn := "TAIs of the registration area in 5GS forbidden tracking areas for roaming, for a rejected S-NSSAI, of the SNPN"
def areaTaisRoamingEntry := "TAIs of the registration area in 5GS forbidden tracking areas for roaming, for a rejected S-NSSAI, of the selected entry"
def plmnForbidden := "PLMN identity in the forbidden PLMN list as 5.3.13A says"
/-- The lists of forbidden SNPNs, for the access of the message. "of the entry": for the selected entry of the "list of subscriber data" or the selected PLMN subscription. -/
def snpnTemporarily := "SNPN identity in temporarily forbidden SNPNs"
def snpnTemporarilyEntry := "SNPN identity in temporarily forbidden SNPNs, of the entry"
def snpnTemporarilyGin := "SNPN identity in temporarily forbidden SNPNs, of the entry, with GINs"
def snpnTemporarilyLocalized := "SNPN identity in temporarily forbidden SNPNs for access for localized services, of the entry"
def snpnTemporarilyLocalizedGin := "SNPN identity in temporarily forbidden SNPNs for access for localized services, of the entry, with GINs"
def snpnTemporarilyOnboarding := "SNPN identity in temporarily forbidden SNPNs for onboarding services"
def snpnPermanently := "SNPN identity in permanently forbidden SNPNs, of the entry"
def snpnPermanentlyGin := "SNPN identity in permanently forbidden SNPNs, of the entry, with GINs"
def snpnPermanentlyLocalized := "SNPN identity in permanently forbidden SNPNs for access for localized services, of the entry"
def snpnPermanentlyLocalizedGin := "SNPN identity in permanently forbidden SNPNs for access for localized services, of the entry, with GINs"
def snpnPermanentlyOnboarding := "SNPN identity in permanently forbidden SNPNs for onboarding services"
def utilizationWithPlmn := "access technology utilization control with the PLMN in PLMNs with associated access technology restrictions"
/-- For satellite NG-RAN access; for NG-RAN access. The current geographical location is stored with it if it is known. -/
def plmnAtLocation := "PLMN in PLMNs not allowed to operate at the present UE location"
def lspPlmnAtLocation := "PLMN and access technology in LSP PLMNs not allowed to operate at the present UE location"
def suciSent := "SUCI sent"
/-- One TAI of the message, given with `.of`, in one of the two lists. -/
def taiForRoaming := "TAI in 5GS forbidden tracking areas for roaming"
def taiForRegional := "TAI in 5GS forbidden tracking areas for regional provision of service"

/-- With `.of` the S-NSSAI: the UE puts it in the rejected NSSAI for the current PLMN or SNPN, the current registration area, the failed or revoked NSSAA, the maximum number of UEs reached; the UE takes it out, as 4.6.1 and 4.6.2.2 say. -/
def storesRejected (list : String) : Act := { verb := "stores the rejected S-NSSAI", name := list }
def removesRejected (list : String) : Act := { verb := "removes the rejected S-NSSAI", name := list }
def forPlmn := "rejected NSSAI for the current PLMN or SNPN"
def forArea := "rejected NSSAI for the current registration area"
def forNssaa := "rejected NSSAI for the failed or revoked NSSAA"
def forMaximum := "rejected NSSAI for the maximum number of UEs reached"
/-- With `.of` the S-NSSAI, over an access: the UE attempts to use it, in the PLMN or SNPN where it is. -/
def attemptsToUse (x : Access) : Act := { verb := "attempts to use the S-NSSAI", access := some x }

/-- The UE considers this as invalid; it considers it as valid again. -/
def invalidates (item : String) : Act := { verb := "considers as invalid", name := item }
def revalidates (item : String) : Act := { verb := "considers as valid again", name := item }
def usimFor5gs := "USIM for 5GS services"
def usimForNonEps := "USIM for non-EPS services"
def usimForSnpn := "USIM for the current SNPN"
/-- The selected entry of the "list of subscriber data" having the SNPN identity of the current SNPN; the selected entry, for 3GPP access. -/
def subscriberEntry := "selected entry of the list of subscriber data"
def subscriberEntryFor3gpp := "selected entry of the list of subscriber data for 3GPP access"

def resets (counter : String) : Act := { verb := "resets", name := counter }
def registrationCounter := "registration attempt counter"
def attachCounter := "attach attempt counter"

/-- A task that the node performs, in the words of the text. -/
def performs (task : String) : Act := { verb := "performs", name := task }
def localDeregistration := "local de-registration"
def plmnSelection := "PLMN selection"
/-- SNPN selection; SNPN selection or SNPN selection for onboarding services, one of the two; PLMN selection or SNPN selection, one of the two. -/
def snpnSelection := "SNPN selection"
def snpnSelectionAny := "SNPN selection or SNPN selection for onboarding services"
def plmnOrSnpnSelection := "PLMN selection or SNPN selection"
/-- Network selection for non-3GPP access, as 24.502 says. -/
def networkSelection := "network selection for non-3GPP access"
/-- The UE searches for a suitable cell in another tracking area; in one outside the current registration area; with the updated CAG information. -/
def cellSearch := "search for a suitable cell in another tracking area"
def cellSearchOutsideArea := "search for a suitable cell outside the current registration area"
def cellSearchCag := "search for a suitable cell with the updated CAG information list"
def plmnSelectionCag := "PLMN selection with the updated CAG information list"
def staysInCell := "stay in the current serving cell"
def cellReselection := "normal cell reselection process"
/-- The UE selects a different core network type (EPC or 5GCN). -/
def coreNetworkChange := "selection of a different core network type"
def higherPriorityPlmn := "attempt to obtain service on a higher priority PLMN"
def eutranSelection := "attempt to select E-UTRAN and the appropriate EMM specific procedures"
def n1Release := "local release of the N1 NAS signalling connection"
/-- The UE handles the parameters and the state of the other access as the 5GMM cause received says. -/
def otherAccessLikewise := "the same handling of 5GMM parameters and state for the other access"
/-- What 5.3.19A.1 says once T3245 is started; what 5.3.23 says; what 24.301 5.5.2.2.2 says for DETACH ACCEPT. -/
def t3245Handling := "handling of 5.3.19A.1"
def wirelineHandling := "handling of 5.3.23"
def asDetachAccept := "handling of 24.301 5.5.2.2.2 for DETACH ACCEPT"
/-- The UE handles this EMM parameter as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". -/
def emmState := "EMM state"
def epsStatus := "EPS update status"
def asDetachRequest (parameter : String) : Act := { verb := "handles as for DETACH REQUEST", name := parameter }
def freshSuci := "generation of a fresh SUCI"
/-- The UE starts an initial registration with a requested NSSAI of S-NSSAIs that are not rejected; with the default configured NSSAI. -/
def registrationWithOtherSlices := "initial registration with S-NSSAIs that are not rejected"
def registrationWithDefaultSlices := "initial registration with the default configured NSSAI"
/-- After their removal, the UE attempts to use in the current cell the S-NSSAIs rejected for the maximum number of UEs. -/
def useAfterRoom := "attempt to use S-NSSAIs rejected for the maximum number of UEs after their removal"
def reregistration := "re-registration to regain normal services"

/-- The UE disables its N1 mode capability for an access; for the current PLMN or SNPN. -/
def disablesN1 (x : Access) : Act := { verb := "disables the N1 mode capability", access := some x }
def disablesN1ForPlmn : Act := { verb := "disables the N1 mode capability for the current PLMN or SNPN" }

/-- The node aborts a procedure, goes on with it, considers it completed. -/
def aborts (procedure : String) : Act := { verb := "aborts", name := procedure }
def continues (procedure : String) : Act := { verb := "continues", name := procedure }
def completes (procedure : String) : Act := { verb := "considers as completed", name := procedure }
def ueDeregistration := "UE-initiated de-registration"
def networkDeregistration := "network-initiated de-registration"
def commonProcedure := "5GMM common procedure"
def serviceProcedure := "service request"
def registrationProcedure := "registration"
/-- The same, but only after the PDU sessions associated with the access of the REGISTRATION REQUEST have been deleted. -/
def registrationAfterSessions := "registration, once the PDU sessions of the access are deleted"
/-- The node ignores the message just received; its 5GMM cause IE; with `.of`, one TAI in it. -/
def ignores (what : String) : Act := { verb := "ignores", name := what }
def theMessage := "the message"
def theCause := "the 5GMM cause"
def theTai := "the TAI"
/-- In the REGISTRATION REQUEST just sent, the UE includes the service-level device ID set to the CAA-level UAV ID. -/
def includesUavId : Act := { verb := "includes the CAA-level UAV ID" }

/-! ### PDU sessions. All of them with `.of (session n)` -/

/-- The UE performs a local release of the PDU session. The AMF triggers the SMF to do it. -/
def releases : Act := { verb := "releases the PDU session" }
/-- The UE releases locally the user plane resources of the MA PDU session on this access, or considers them as released. The AMF triggers the SMF to release them. -/
def releasesUserPlane (x : Access) : Act := { verb := "releases the user plane resources", access := some x }
/-- The UE locally leaves the associated multicast MBS sessions. The SMF considers the UE as removed from them. -/
def leavesMulticast : Act := { verb := "leaves the multicast MBS sessions" }
/-- After a re-registration: the UE re-establishes the PDU session or MA PDU session; its user plane resources on this access. -/
def reestablishes : Act := { verb := "re-establishes the PDU session" }
def reestablishesUserPlane (x : Access) : Act := { verb := "re-establishes the user plane resources", access := some x }

/-! ### The "CAG information list" -/

def updatesCag (how : String) : Act := { verb := "updates the CAG information list", name := how }
/-- It is replaced with the received one; only the serving VPLMN's entry is replaced with the received one; this entry is removed. -/
def wholeList := "replaced"
def servingEntry := "serving VPLMN's entry replaced"
def servingEntryRemoved := "serving VPLMN's entry removed"
/-- The CAG-IDs of the cell are deleted from the "allowed CAG list" for the current PLMN. -/
def cellIdsDeleted := "CAG-IDs of the cell deleted"
/-- The entry for the current PLMN gets the "indication that the UE is only allowed to access 5GS via CAG cells"; the entry is added; the list is created. -/
def indicationStored := "only via CAG cells"
def entryAdded := "entry added"
def listCreated := "list created"

/-! ### The network -/

/-- The UE is marked as inactive in the AMF for 5GS services for this access. -/
def marksInactive (x : Access) : Act := { verb := "marks the UE as inactive", access := some x }
/-- The AMF indicates to the SMF to release all non-emergency PDU sessions (23.502). -/
def releasesNonEmergency : Act := { verb := "releases all non-emergency PDU sessions" }
/-- The AMF provides the UE with a non-3GPP de-registration timer. Say `omits` only if it never did. -/
def providesNon3gppTimer : Act := { verb := "provides the non-3GPP de-registration timer" }

/-! ## The service request procedure (24.501 5.6.1)

What follows was added for this procedure and changes nothing above. How to write it:

* **The request.** `serviceRequest`, `controlPlaneRequest`, `serviceAccept`, `serviceReject` write the four messages. What a message contains is read from its octets: no deed says it again.
* **Why the UE requests service** is the cause `isToRequestService`, with one name for each of the cases a) to q) of 5.6.1.1. The name says all the conditions of the case, the 5GMM mode included. A paging is told with `paged`, a NOTIFICATION also as the message that it is. The case counts until the next one.
  The AMF does not know the case from the message alone: where a rule about the network depends on it, say the case as a fact, `serviceFor caseA`.
* **The procedure is under way** at the UE from the SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST that it sends, at the network from the one that it receives, until the answer, the expiry of T3517, the loss of the connection, or `aborts serviceProcedure`. Whether it was triggered in 5GMM-IDLE mode is what `connected` said when the message was sent.
* **The integrity protection** of a message received is a fact, `integrityProtected`, said before the message arrives: it was protected, and successfully checked. `ceases` says that it was not. Unknown until said.
* **The service request attempt counter** follows the deeds `increments serviceCounter` and `resets serviceCounter`, 5U1 UPDATED the deeds `setsUpdateStatus`.
* Say `settles` before a timer or an indication that lets a request start that was not allowed before. -/

/-! ### Messages -/

/-- A 5G-S-TMSI as the contents of a 5GS mobile identity IE; the one of `gutiExample`. -/
def sTmsiExample : Octets := [0xf4, 0, 0x40, 0, 0, 0, 1]
/-- SERVICE REQUEST. `type`: the service type value (24.501 9.11.3.50): 0 signalling, 1 data, 2 mobile terminated services, 3 emergency services, 4 emergency services fallback, 5 high priority access, 6 elevated signalling. The ngKSI is 0. -/
def serviceRequest (type : Nat) (ies : Octets := []) (sTmsi : Octets := sTmsiExample) : Message := [0x7e, 0x00, 0x4c, (type * 16).toUInt8] ++ octets 2 sTmsi.length ++ sTmsi ++ ies
/-- CONTROL PLANE SERVICE REQUEST. `type`: the control plane service type value (24.501 9.11.3.18D): 0 mobile originating request, 1 mobile terminating request, 2 emergency services, 3 emergency services fallback. -/
def controlPlaneRequest (type : Nat) (ies : Octets := []) : Message := [0x7e, 0x00, 0x4f, type.toUInt8] ++ ies
def serviceAccept (ies : Octets := []) : Message := [0x7e, 0x00, 0x4e] ++ ies
def serviceReject (cause : Nat) (ies : Octets := []) : Message := [0x7e, 0x00, 0x4d, cause.toUInt8] ++ ies

/-! ### Causes -/

/-- The UE meets one of the criteria of 5.6.1.1 to invoke the service request procedure, this one, whether or not it is allowed to. -/
def isToRequestService (case : String) : Act := { verb := "is to request service", name := case }
/-- a) In 5GMM-IDLE mode over 3GPP access, the UE receives a paging request. -/
def caseA := "a: paging"
/-- b) In 5GMM-CONNECTED mode over 3GPP access, it receives a notification with access type non-3GPP access. -/
def caseB := "b: notification for non-3GPP access"
/-- c) In 5GMM-IDLE mode over 3GPP access, it has uplink signalling pending, except in case i. d) The same with uplink user data, except in case j. -/
def caseC := "c: uplink signalling"
def caseD := "d: uplink user data"
/-- e) In 5GMM-CONNECTED mode, with RRC inactive indication or not, it has user data pending due to no user-plane resources established for the PDU sessions. -/
def caseE := "e: user data without user-plane resources"
/-- f) In 5GMM-IDLE mode over non-3GPP access, with T3346 not active or expired, it receives or has received the indication that the access stratum connection is established. -/
def caseF := "f: non-3GPP access stratum connection established"
/-- g) In 5GMM-IDLE mode over 3GPP access and 5GMM-CONNECTED mode over non-3GPP access, it receives a notification with access type 3GPP access. -/
def caseG := "g: notification for 3GPP access"
/-- h) Upper layers request emergency services fallback, and the UE performs it. -/
def caseH := "h: emergency services fallback"
/-- i) In 5GMM-CONNECTED mode over 3GPP access, a fallback indication or "RRC Connection failure" comes with a pending NAS procedure other than registration, service request and de-registration. j) The same with no such procedure, but uplink user data pending for PDU sessions whose user-plane resources are already established. -/
def caseI := "i: fallback or RRC failure with a pending NAS procedure"
def caseJ := "j: fallback or RRC failure with pending uplink user data"
/-- k) In 5GMM-CONNECTED mode with a NAS signalling connection only, a UE using 5GS services with control plane CIoT 5GS optimization has user data to send via user-plane resources. -/
def caseK := "k: user data via user-plane resources beside control plane CIoT"
/-- l), la) In 5GMM-IDLE mode over 3GPP access, the UE has to request resources for V2X communication over PC5; for A2X communication over PC5. -/
def caseL := "l: V2X communication over PC5"
def caseLa := "la: A2X communication over PC5"
/-- m) The network supports the paging restriction, and the MUSIM UE in 5GMM-IDLE mode requests to remove it. -/
def caseM := "m: removal of the paging restriction"
/-- n) In 5GMM-IDLE mode over 3GPP access, the UE has to request resources for 5G ProSe direct discovery or communication over PC5, or acts as a 5G ProSe layer-2 UE-to-network relay UE that lower layers trigger. -/
def caseN := "n: 5G ProSe over PC5 or relay"
/-- o) The network supports the N1 NAS signalling connection release, and the MUSIM UE in 5GMM-CONNECTED mode, with RRC inactive indication or not, requests it. -/
def caseO := "o: release of the NAS signalling connection"
/-- p) The network supports the reject paging request, and the MUSIM UE in 5GMM-IDLE mode rejects the paging. -/
def caseP := "p: rejection of the paging"
/-- q) The UE in 5GMM-IDLE mode, requested to reconnect upon a change in the RAN timing synchronization status, receives an indication of such a change. -/
def caseQ := "q: change in the RAN timing synchronization status"
def serviceCases : List String := [caseA, caseB, caseC, caseD, caseE, caseF, caseG, caseH, caseI, caseJ, caseK, caseL, caseLa, caseM, caseN, caseO, caseP, caseQ]

/-- A registration procedure for mobility and periodic registration update is triggered in the UE. -/
def updateTriggered := indication "registration for mobility and periodic registration update triggered"
/-- The UE has changed to S1 mode; to E-UTRA connected to 5GCN. -/
def changesToS1 := indication "changed to S1 mode"
def changesToEutraN1 := indication "changed to E-UTRA connected to 5GCN"
/-- Lower layers indicate that the SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST could not be transmitted. Say with `inTaiList` whether the current TAI is still in the list. -/
def serviceNotTransmitted := indication "transmission failure of SERVICE REQUEST"
/-- Lower layers indicate that the RRC connection has been released. -/
def rrcReleased := indication "RRC connection released"
/-- Access for localized services in SNPN is disabled, or the validity information for the selected SNPN is no longer met. -/
def localizedServicesOver := indication "access for localized services in the current SNPN no longer allowed"
/-- The UE enters an allowed area or leaves a non-allowed area. -/
def entersAllowedArea := indication "allowed area entered or non-allowed area left"
/-- The AMF has delivered to the UE the next downlink data transmission received after the uplink data. -/
def downlinkDelivered := indication "next downlink data delivered"
def t3447 := "T3447"
def t3448 := "T3448"
def t3517 := "T3517"
def t3525 := "T3525"
def t3540 := "T3540"
def serviceTimers : List String := [t3447, t3448, t3517, t3525, t3540]

/-! ### Facts: the request -/

/-- This is the case of 5.6.1.1 for which the service was last requested. -/
def serviceFor (case : String) : Act := (fact "requesting service for").of [(serviceCases.idxOf case).toUInt8]
/-- The 5GS update status is 5U1 UPDATED. True from the start. -/
def updated := fact "5U1 UPDATED"
/-- A 5GMM specific procedure is ongoing. -/
def specificProcedure := fact "in a 5GMM specific procedure"
/-- The message received was integrity protected, and successfully checked by the NAS. -/
def integrityProtected := fact "given an integrity protected message"
/-- The UE uses 5GS services with control plane CIoT 5GS optimization; it supports it. -/
def usesControlPlane := fact "using 5GS services with control plane CIoT 5GS optimization"
def supportsControlPlane := fact "supporting control plane CIoT 5GS optimization"
/-- The UE has indicated support for CIoT optimizations. -/
def indicatedCiot := fact "one that indicated support for CIoT optimizations"
def highPriority := fact "configured for high priority access in the selected PLMN or SNPN"
/-- The network indicates "High priority access UEs are not exempt from service area restrictions". -/
def highPriorityNotExempt := fact "told that high priority access UEs are not exempt from service area restrictions"
/-- The UE is in a non-allowed area or is not in an allowed area (5.3.5). -/
def nonAllowedArea := fact "in a non-allowed area or outside the allowed area"
def nbN1 := fact "in NB-N1 mode"
def wbN1 := fact "in WB-N1 mode"
/-- The UE is asked to transmit user data related to an exceptional event, and is allowed to use exception data reporting. `noExceptionBackOff`: T3346 was not started when the N1 NAS signalling connection was established with "mo-ExceptionData". -/
def exceptionData := fact "allowed exception data reporting for an exceptional event"
def noExceptionBackOff := fact "one whose T3346 was not started with mo-ExceptionData"
/-- The service is requested by upper layers for emergency services, or to initiate an emergency PDU session: the pending UL NAS TRANSPORT, if any, has Request type "initial emergency request" or "existing emergency PDU session". It is not emergency services fallback. -/
def forEmergency := fact "requesting service for emergency services or an emergency PDU session"
/-- The emergency services ended less than the implementation-specific time ago. -/
def recentEmergency := fact "just out of emergency services"
/-- There is an emergency PDU session over the access that is not the current one; the request is for its handover to the current access. -/
def emergencyOnOther := fact "in an emergency PDU session over the non-current access"
def emergencyHandover := fact "to hand the emergency PDU session over to the current access"
/-- The uplink signalling pending indicates a change of 3GPP PS data off UE status; it is a PDU session management procedure for a PDU session for LADN out of its service area, other than its release or the modification that indicates this change. -/
def dataOffChange := fact "to indicate a change of 3GPP PS data off UE status"
/-- Of this signalling, what may still be sent from outside the area. -/
def ladnReleaseOrDataOff := fact "to release the PDU session for LADN, or to modify it only to indicate a change of 3GPP PS data off UE status"
def signallingForDistantLadn := fact "to signal for a PDU session for LADN outside the LADN service area"
/-- The user data to be sent, CIoT user data via the control plane included, is for a PDU session for LADN while the UE is outside the LADN service area. -/
def dataForDistantLadn := fact "to send user data for a PDU session for LADN outside the LADN service area"
/-- The UE is registered in a PLMN or SNPN other than the one where T3525 started. The UE receives, in 5GMM-CONNECTED mode, mobile terminated signalling, or downlink data over the user plane. -/
def onNewPlmn := fact "registered in a new PLMN or SNPN since T3525 started"
def reachedWhileConnected := fact "receiving mobile terminated signalling or downlink data in 5GMM-CONNECTED mode"
/-- Uplink user data is pending, to be sent via user-plane resources over the access of the request. -/
def uplinkPending := fact "holding uplink user data for user-plane resources"
/-- The paging request, or the notification, indicates non-3GPP access type. -/
def pagedForNon3gpp := fact "paged for non-3GPP access"
/-- Non-3GPP access is available and the UE is in 5GMM-REGISTERED.NORMAL-SERVICE over it. -/
def normalOverNon3gpp := fact "in normal service over an available non-3GPP access"
/-- The MUSIM UE; it wants the network to restrict paging; it wants the release of the connection with the removal of the restriction. -/
def musimUe := fact "a MUSIM UE"
def wantsPagingRestriction := fact "to request the network to restrict paging"
/-- The UE needs to indicate the PDU sessions that are active in it. -/
def needsSessionStatus := fact "to indicate its active PDU sessions"
/-- Some PDU session is not associated with control plane only indication; some is. -/
def hasOtherThanControlPlaneOnly := fact "in a PDU session not associated with control plane only indication"
def hasControlPlaneOnly := fact "in a PDU session associated with control plane only indication"
/-- With 5GMM-CONNECTED mode over 3GPP access: with RRC inactive indication. -/
def rrcInactive := fact "in 5GMM-CONNECTED mode with RRC inactive indication"
/-- Numbers of PDU sessions with user-plane resources: how many are established now, the maximum that the UE supports. -/
def establishedUserPlanes (n : Nat) : Act := (fact "holding user-plane resources for this many PDU sessions").of [n.toUInt8]
def maximumUserPlanes (n : Nat) : Act := (fact "supporting user-plane resources for this many PDU sessions").of [n.toUInt8]

/-- The only uplink thing to be sent in a CONTROL PLANE SERVICE REQUEST: CIoT user data, SMS or a location services message, by its Data type value (0, 1, 2). `fitsSmallContainer`: its size is not more than 254 octets and there is no other optional IE to include. -/
def onlyToSend (dataType : Nat) : Act := (fact "to send only the data of type").of [dataType.toUInt8]
def ciotUserData := 0
/-- The small data container holds an SMS.
Differs: FiveG.Gtpu.echoRequestType, a message type of another protocol that has the same number -/
def smsData := 1
/-- The small data container holds a location services message.
Differs: FiveG.Gtpu.echoResponseType, a message type of another protocol that has the same number -/
def locationData := 2
def fitsSmallContainer := fact "to send at most 254 octets and no other optional IE"
/-- Upper layers provide the routing information; the UE has this value of Downlink data expected (DDX): 1 no further uplink and no further downlink data, 2 only a single downlink data transmission. The AMF keeps it from the request until the connection is released. -/
def hasRouting := fact "given routing information by upper layers"
def ddxAvailable (n : Nat) : Act := (fact "one that knows the Downlink data expected").of [n.toUInt8]
/-- The UE has an optional IE to send in the message. -/
def hasOptionalIe := fact "to send an optional IE"
/-- The user data to be sent is transported via the control plane. -/
def viaControlPlane := fact "to transport user data via the control plane"
/-- The service is still needed. -/
def serviceNeeded := fact "still in need of the service"

/-! ### Facts: after the request -/

/-- The registration that is completed is one for mobility and periodic registration update. -/
def byUpdate := fact "completing a registration for mobility and periodic registration update"
/-- The UE received a CONFIGURATION UPDATE COMMAND during the service request procedure. -/
def gotConfigurationUpdate := fact "given a CONFIGURATION UPDATE COMMAND during the service request"
/-- The UE is in the same selected PLMN where the last service request was attempted; it is camped there on an NR or E-UTRA cell connected to 5GCN. -/
def samePlmnAsAttempt := fact "in the selected PLMN of the last service request"
def campedOn5gcn := fact "camped on an NR or E-UTRA cell connected to 5GCN"
/-- The UE attempts to select an E-UTRA cell connected to EPC or 5GCN as 5.6.1.5 says; it finds a suitable one. -/
def attemptsEutra := fact "attempting to select an E-UTRA cell connected to EPC or 5GCN"
def foundEutra := fact "in a suitable E-UTRA cell found after the refusal"
/-- SERVICE REJECT with #28 came for a request with "elevated signalling"; with "high priority access" when such UEs are not exempt. The UE has not entered an allowed area nor left a non-allowed area since. -/
def refusedElevated := fact "refused elevated signalling in this area"
def refusedHighPriority := fact "refused high priority access in this area"
/-- After losses of the connection, the UE has already retried 5 times to request the removal of its paging restriction. -/
def noRetryLeft := fact "out of retries to remove its paging restriction"
/-- The UE maintains the counter that the rule is about. -/
def maintainsCounters := fact "maintaining the counter"
def eutraDisabled := fact "one with a disabled E-UTRA capability"

/-! ### Facts: PDU sessions. All of them with `.of (session n)` -/

/-- User data is pending for the PDU session; it is an always-on PDU session; its user-plane resources are established; they were active before the fallback indication or "RRC Connection failure". -/
def dataPending := fact "a PDU session with uplink user data pending"
def alwaysOn := fact "an always-on PDU session"
def userPlaneOn := fact "a PDU session with established user-plane resources"
def userPlaneBefore := fact "a PDU session with user-plane resources before the fallback"
/-- It is a PDU session for LADN; the UE is outside the LADN service area. -/
def ladnSession := fact "a PDU session for LADN"
def outsideLadn := fact "a PDU session for LADN outside its service area"
/-- Its S-NSSAI has location validity information, or is served in a part of the network slice only: the UE is outside the NS-AoS; its S-NSSAI is in the partially allowed NSSAI and the current TA is not in the list of TAs for which it is allowed. -/
def outsideNsAos := fact "a PDU session of an S-NSSAI outside its NS-AoS"
def outsideSliceTas := fact "a PDU session of a partially allowed S-NSSAI outside its TAs"
/-- Its S-NSSAI is in the allowed NSSAI for 3GPP access, or in the partially allowed one with the current TAI in the list of TAs. -/
def sliceAllowed := fact "a PDU session of an S-NSSAI allowed for 3GPP access here"
/-- The UE allows its user-plane resources to be re-established over 3GPP access. -/
def allowedOver3gpp := fact "a PDU session that the UE allows over 3GPP access"
/-- The 3GPP PS data off UE status is "activated" for it; the UE uses it to send uplink IP packets for a 3GPP PS data off exempt service. -/
def dataOff := fact "a PDU session with 3GPP PS data off activated"
def dataOffExempt := fact "a PDU session used for a 3GPP PS data off exempt service"
/-- It is in 5GSM state PDU SESSION ACTIVE PENDING. -/
def activePending := fact "a PDU session in PDU SESSION ACTIVE PENDING"
/-- The SMF has indicated pending downlink signalling; pending downlink data. -/
def downlinkSignalling := fact "a PDU session with pending downlink signalling"
def downlinkData := fact "a PDU session with pending downlink data"
/-- The user-plane resources that the UE requested, or allowed, cannot be re-established; have been. -/
def userPlaneFailed := fact "a PDU session whose user-plane resources cannot be established"
def userPlaneRestored := fact "a PDU session whose user-plane resources have been re-established"
/-- Why they cannot. The first four are what the SMF indicated to the AMF. -/
def failsBecause (why : String) : Act := { verb := "is", name := "a PDU session without user-plane resources because", value := why }
def outOfLadnArea := "UE out of the LADN service area"
def onlyPrioritized := "only prioritized services allowed"
def upfFull := "resource not available in the UPF"
def nsacUnavailable := "S-NSSAI unavailable due to NSAC"
def tooManyInNb := "user-plane resources for more than two PDU sessions in NB-N1 mode"
def outsideAos := "UE outside the NS-AoS"
def otherFailure := "another cause"

/-! ### Facts: the network -/

/-- The service request cannot be accepted. -/
def cannotAccept := fact "refused the service request"
/-- The user-plane resources of some PDU session that the UE asked for, or allowed, cannot be re-established. -/
def someResourcesNotBack := fact "unable to re-establish the user-plane resources of some PDU session of the request"
/-- The service request rejected is one for mobile originated services. -/
def forOriginated := fact "rejecting a service request for mobile originated services"
/-- Why the AMF rejects the service request. The names of the reasons of the network for a de-registration serve here too: `cagRestrictions`, `locationNotAllowed`, `utilizationUpdate`, `disasterOver`, `satelliteTaisForbidden`. The first ones are about a request for mobile originated services. -/
def rejectedBecause (why : String) : Act := { verb := "is", name := "refused the service because", value := why }
def generalCongestion := "general NAS level mobility management congestion control"
/-- The same congestion control, for the SNPN selected for localized services in SNPN. -/
def localizedCongestion := "congestion control for the SNPN selected for localized services"
/-- Operator determined barring in NB-N1 mode. -/
def operatorBarring := "operator determined barring in NB-N1 mode"
/-- T3447 is running in the AMF. -/
def serviceGap := "service gap control"
/-- Uplink data came in a CONTROL PLANE SERVICE REQUEST, the AMF does not forward it and activates the congestion control for transport of user data via the control plane. -/
def controlPlaneCongestion := "congestion control for transport of user data via the control plane"
def epcRedirection := "core network redirection for CIoT optimizations"
def areaRestriction := "service area restrictions"
def protocolError := "protocol error"
/-- The message has a protocol error. -/
def malformed := fact "given a message with a protocol error"
/-- Service area restrictions are applicable for high priority access, based on operator policy. -/
def restrictsHighPriority := fact "one that restricts the service area for high priority access"
/-- The congestion control for transport of user data via the control plane is active; the AMF decides to activate it, to deactivate it. -/
def dataCongestion := fact "under congestion control for transport of user data via the control plane"
def endsDataCongestion := fact "out of congestion control for transport of user data via the control plane"
/-- The AMF forwards the uplink data of the CONTROL PLANE SERVICE REQUEST: it decides so, and it can. -/
def forwardsData := fact "one whose uplink data can be forwarded"
/-- The AMF needs to initiate PDU session status synchronization. -/
def needsSynchronization := fact "in need of PDU session status synchronization"
/-- Downlink signalling or data is pending for the UE. -/
def downlinkPending := fact "waited for by downlink signalling or data"
/-- The UE asks for user-plane resources for more PDU sessions than its maximum. -/
def exceedsMaximum := fact "asking for too many PDU sessions with user-plane resources"
/-- At least one PDU session of the Allowed PDU session status can have its user-plane resources re-established over 3GPP access. -/
def someRestorable := fact "in an allowed PDU session that can be re-established over 3GPP access"
/-- Because of regional subscription or access restrictions, the UE is not allowed to access the TA. Because of CAG restrictions, it is not allowed to access the cell: none of the CAG-IDs of the CAG cell is authorized, or the cell is no CAG cell and the subscription only allows CAG cells. -/
def taNotAllowed := fact "not allowed to access the TA"
def cellNotAllowed := fact "not allowed to access the cell due to CAG restrictions"
/-- The emergency PDU session is associated with 3GPP access. -/
def emergencyOver3gpp := fact "in an emergency PDU session over 3GPP access"
/-- The AMF has this for the current TAI or cell of the UE, not yet provided to the UE. -/
def toBeProvided (item : String) : Act := { verb := "is", name := "to be provided with", value := item }
def serviceAreaList := "service area list"
def ladnInformation := "LADN information"
def locationValidity := "S-NSSAI location validity information"
/-- The AMF accepts the paging restriction asked for; it rejects it when this ceases. -/
def restrictionAccepted := fact "granted the paging restriction"
/-- TAIs received from the satellite NG-RAN are forbidden, by subscription and preferences, for roaming; for regional provision of service. `allTaisForbidden`: all of them are. -/
def roamingTaisForbidden := fact "in satellite NG-RAN TAIs forbidden for roaming"
def regionalTaisForbidden := fact "in satellite NG-RAN TAIs forbidden for regional provision of service"
def allTaisForbidden := fact "in satellite NG-RAN TAIs that are all forbidden"
/-- The message conveys an EAP-failure message. -/
def conveysEapFailure := fact "to be given an EAP-failure message"
/-- The secure exchange of NAS messages is established. -/
def secureExchange := fact "in secure exchange of NAS messages"
/-- The AMF had initiated a paging procedure, or the connection was triggered by paging. -/
def pagingUnderWay := fact "being paged"
/-- The AMF has no PDU session routing context for the PDU session ID and the UE, or failed to forward the data; the PDU session of the CIoT user data is inactive in the network. -/
def noRoute := fact "one whose user data found no route"
def dataForInactiveSession := fact "sending user data for a PDU session inactive in the network"
/-- The AMF has no SMSF address for the UE or cannot forward to it; it cannot forward to the LMF of the routing information; the UE registered via a satellite NG-RAN cell that is not allowed at the present location; the content is related to PRU without valid subscription information. -/
def noSmsf := fact "one whose SMS cannot be forwarded to an SMSF"
def noLmf := fact "one whose location message cannot be forwarded to the LMF"
def satelliteNotAllowedHere := fact "registered via a satellite NG-RAN cell not allowed at its location"
def pruWithoutSubscription := fact "sending PRU content without valid PRU subscription information"
def supportsServiceGap := fact "supporting service gap control"

/-- The facts of the service request procedure that have a value from the start. -/
def usuallyInService : List (Act × Bool) :=
  (updated, true) :: ([specificProcedure, usesControlPlane, supportsControlPlane, indicatedCiot, highPriority, highPriorityNotExempt, nonAllowedArea, nbN1, exceptionData, forEmergency, recentEmergency, emergencyOnOther, emergencyHandover,
    dataOffChange, signallingForDistantLadn, dataForDistantLadn, onNewPlmn, reachedWhileConnected, noRetryLeft, pagedForNon3gpp, musimUe, rrcInactive, viaControlPlane, refusedElevated, refusedHighPriority, eutraDisabled, malformed] : List Act).map (·, false)

/-! ### Deeds -/

def registeredState := "5GMM-REGISTERED"
def serviceInitiated := "5GMM-SERVICE-REQUEST-INITIATED"
def registeredLimited := "5GMM-REGISTERED.LIMITED-SERVICE"
def registeredPlmnSearch := "5GMM-REGISTERED.PLMN-SEARCH"
def registeredNonAllowed := "5GMM-REGISTERED.NON-ALLOWED-SERVICE"
/-- The states that exclude each other once more than those of `states` are told apart. -/
def serviceStates : List String := [registeredLimited, registeredPlmnSearch, registeredNonAllowed]
def emmRegistered := "EMM-REGISTERED"
def serviceCounter := "service request attempt counter"
def increments (counter : String) : Act := { verb := "increments", name := counter }
/-- The timer starts with a random value from the default range that the text names. -/
def startsRandom (timer : String) : Act := { verb := "starts with a random value", name := timer }
/-- The UE sets the counter to its implementation-specific maximum value. -/
def setsToMaximum (counter : String) : Act := { verb := "sets to the maximum", name := counter }
def usimCounter := "counter for SIM/USIM considered invalid for GPRS services events"
def usimCounterNon3gpp := "counter for USIM considered invalid for 5GS services over non-3GPP access events"
def nonGprsCounter := "counter for SIM/USIM considered invalid for non-GPRS services"
def entryCounter := "counter for the entry for the current SNPN considered invalid for 3GPP access events"
def entryCounterNon3gpp := "counter for the entry for the current SNPN considered invalid for non-3GPP access events"
def plmnCounter := "PLMN-specific attempt counter"
def plmnCounterNon3gpp := "PLMN-specific attempt counter for non-3GPP access"
def n1Counter := "PLMN-specific N1 mode attempt counter for 3GPP access"
def n1CounterNon3gpp := "PLMN-specific N1 mode attempt counter for non-3GPP access"
def snpnCounter := "SNPN-specific attempt counter for 3GPP access"
def snpnCounterNon3gpp := "SNPN-specific attempt counter for non-3GPP access"
/-- The text says "the SNPN-specific attempt counter" only, for #3, #6 and #7. -/
def snpnCounterAny := "SNPN-specific attempt counter"

/-- The UE handles this EMM parameter as 24.301 says when the service request procedure is rejected with the EMM cause of the same value. -/
def asServiceReject (parameter : String) : Act := { verb := "handles as for a rejected service request", name := parameter }
/-- The UE memorizes that it stored the current TAI in this list for a non-integrity protected NAS reject message. -/
def memorizes (item : String) : Act := { verb := "memorizes for a non-integrity protected reject message", name := item }
def currentTaiInTaiList := "current TAI in the TAI list"
/-- With `.of` a TAI of the message: that TAI, if the TAI list has it. -/
def taiInTaiList := "TAI in the TAI list"
def mappedContext := "mapped 5G NAS security context"
def partialContext := "partial native 5G NAS security context"
/-- The node enters 5GMM-IDLE mode for an access, or stays in it; it stays in 5GMM-CONNECTED mode. -/
def entersIdle : Act := { verb := "enters 5GMM-IDLE mode" }
def staysConnected : Act := { verb := "stays in 5GMM-CONNECTED mode" }
def enablesEutra : Act := { verb := "enables the E-UTRA capability" }
/-- Tasks of the UE, for `performs`. -/
def resourceRelease := "local release of the resources allocated for the service request"
/-- The UE tells upper layers that the service request was not accepted, or not initiated, due to congestion; that it was not initiated because T3525 is started; that the procedure failed; that the network cannot be accessed. -/
def congestionNotice := "notification to upper layers of the congestion"
def t3525Notice := "notification to upper layers of the start of T3525"
def failureNotice := "information of upper layers of the failure"
/-- One of the two: informing upper layers of the failure, or a local de-registration, if not de-registered already, with an attempt of initial registration for emergency services. -/
def failureNoticeOrEmergencyRegistration := "information of upper layers of the failure, or local de-registration and initial registration for emergency services"
def eutraCellSelection := "attempt to select an E-UTRA cell connected to EPC or 5GCN"
/-- An E-UTRA cell connected to EPC, or another suitable cell of another RAT. -/
def otherRatSelection := "attempt to select an E-UTRA cell connected to EPC or a suitable cell of another RAT"
def eutraProcedures := "appropriate EMM or 5GMM procedures in the E-UTRA cell"
def authenticationRejectHandling := "handling of AUTHENTICATION REJECT of 5.4.1"
def connectionReleaseWait := "wait for the release of the N1 NAS signalling connection"
/-- What 5.3.5.2 says for the Uplink data status IE, for the Allowed PDU session status IE; what 5.5.1.3.2 says for the Follow-on request indicator. -/
def uplinkStatusRestrictions := "restrictions of 5.3.5.2 for the Uplink data status IE"
def allowedStatusRestrictions := "setting of 5.3.5.2 for the Allowed PDU session status IE"
def followOnHandling := "handling of 5.5.1.3.2 for the Follow-on request indicator"
def considersTransport (outcome : String) : Act := { verb := "considers the transport of user data via the control plane as", value := outcome }
def successful := "successful"
def unsuccessful := "unsuccessful"
def t3448Ie := "the T3448 value IE"
def utilizationIe := "the Access technology utilization control IE"

/-- With `.of (session n)`. The UE determines that the CIoT user data of the PDU session was not successfully sent. The node considers the PDU session to be associated with this access. -/
def considersUnsent : Act := { verb := "determines that the CIoT user data was not sent" }
def associates (x : Access) : Act := { verb := "considers the PDU session associated", access := some x }
/-- With `.of (session n)`, the AMF: requests the SMF to release locally the PDU session, its user plane resources on this access; indicates to it to re-establish the user-plane resources; forwards to it the UE presence in LADN service area, once determined; notifies it that the reactivation of the user-plane resources can, cannot be performed; forwards the 5GSM message via 3GPP access to the UE, after SERVICE ACCEPT is sent; discards it. -/
def asksSmfRelease : Act := { verb := "requests the SMF to release the PDU session" }
def asksSmfUserPlaneRelease (x : Access) : Act := { verb := "requests the SMF to release the user plane resources", access := some x }
def asksSmfUserPlane : Act := { verb := "indicates to the SMF to re-establish the user-plane resources" }
def forwardsLadnPresence : Act := { verb := "forwards the presence in LADN service area to the SMF" }
def notifiesSmf (reactivation : String) : Act := { verb := "notifies the SMF of the reactivation", value := reactivation }
def possible := "can be performed"
def impossible := "cannot be performed"
def forwards5gsm : Act := { verb := "forwards the 5GSM message via 3GPP access" }
def discards5gsm : Act := { verb := "discards the 5GSM message" }

/-- Tasks of the AMF, for `performs`. -/
def containerProcessing := "processing of the message obtained from the NAS message container"
def commonInitiation := "initiation of 5GMM common procedures"
def cagCheck := "check for CAG restrictions"
def emergencyFallback := "emergency services fallback procedure"
def connectionRelease := "release of the N1 NAS signalling connection by the network"
/-- The generic UE configuration update procedure before SERVICE ACCEPT, with this in the CONFIGURATION UPDATE COMMAND. -/
def updatesConfiguration (item : String) : Act := { verb := "provides by a configuration update before the answer", name := item }
def pagingRestriction := "paging restriction"
def restrictionEnforcement := "enforcement of the paging restriction"
def restrictionStop := "stop of restricting paging"
def restrictionDiscard := "discard of the received paging restriction"
/-- The network behaves as if the UE is registered for emergency services. -/
def emergencyTreatment := "treatment of the UE as registered for emergency services"
def integrityProtection := "integrity protection of the message sent"
def controlPlaneBackOff := "stored control plane data back-off time"
/-- The AMF deciphers this; forwards the uplink data of the CONTROL PLANE SERVICE REQUEST to this node; discards it; sends it back to the UE as 5.4.5.3.1 says. -/
def deciphers (item : String) : Act := { verb := "deciphers", name := item }
def smallContainer := "CIoT small data container"
def nasContainer := "NAS message container"
def forwardsTo (node : String) : Act := { verb := "forwards the uplink data to", name := node }
def smf := "SMF"
def smsf := "SMSF"
def lmf := "LMF of the routing information"
def locationApplication := "location services application"
def discardsData : Act := { verb := "discards the uplink data" }
def returnsData : Act := { verb := "sends the uplink data back to the UE" }
/-- The new service request, when another is under way; the 5GMM context, of which the SMF is told; the new REGISTRATION REQUEST. -/
def newServiceRequest := "new service request"
def previousServiceRequest := "previous service request"
def mmContext := "5GMM context, with an indication to the SMF"
/-- The AMF treats the message as a paging response. -/
def pagingResponse := "treatment of the message as a paging response"

/-! ## Generic UE configuration update, paging and notification (24.501 5.4.4, 5.6.2, 5.6.3)

What follows was added for these procedures and changes nothing above. How to write it:

* **The messages.** `configurationCommand`, `configurationComplete`, `notification`, `notificationResponse`. What they contain is read from their octets: no deed says it again. `configurationIndication` writes the Configuration update indication IE.
* **Why the AMF updates the configuration** is the cause `isToUpdate`, with one of the items below: the AMF has something to give to the UE, or to ask from it, by this procedure. The CONFIGURATION UPDATE COMMAND comes after it, at once or later: say `settles` once it is sent, before the answer of the UE. Several causes may wait for the same command, and several commands may answer them.
  Some items name what they are about with `.of`: the S-NSSAI for the slice items, the octets themselves for `uavIdGiven`, `payloadGiven` and `payloadTypeGiven`. `nssaaSucceeded` also says with `.over` the access of the requested S-NSSAI.
* **The update is under way** at the network from the CONFIGURATION UPDATE COMMAND that it sends until the CONFIGURATION UPDATE COMPLETE, the fifth expiry of T3555, `aborts configurationUpdate`, or a message of the UE that overtakes it. At the UE a CONFIGURATION UPDATE COMMAND changes at once what is known of it: 5G-GUTI, SUCI, emergency registration, unless the UE has to ignore it.
* **Paging.** The UE receives it as the cause `isPagedFor`, with the access type that the paging indicates; a paging with a TMGI is `isPagedByTmgi`. The case a) of 5.6.1.1 that follows from it is still `isToRequestService caseA`. The network pages with the deed `pages`, because of the cause `isToReach`: something is pending for the UE.
* **A NOTIFICATION** waits for its answer at the network from the moment when it is sent until SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST, REGISTRATION REQUEST, NOTIFICATION RESPONSE, DEREGISTRATION REQUEST, `resumeRequested` or the fifth expiry of T3565. -/

/-! ### Messages -/

/-- CONFIGURATION UPDATE COMMAND, with its optional IEs one after the other. -/
def configurationCommand (ies : Octets := []) : Message := [0x7e, 0x00, 0x54] ++ ies
/-- Its Configuration update indication IE: "acknowledgement requested", "registration requested". -/
def configurationIndication (acknowledgement registration : Bool) : Octets := [(0xd0 + (if acknowledgement then 1 else 0) + if registration then 2 else 0 : Nat).toUInt8]
def configurationComplete : Message := [0x7e, 0x00, 0x55]
/-- NOTIFICATION with this access type. -/
def notification (x : Access) : Message := [0x7e, 0x00, 0x65, (accessBits [x]).toUInt8]
def notificationResponse (ies : Octets := []) : Message := [0x7e, 0x00, 0x66] ++ ies
/-- REGISTRATION ACCEPT with this 5GS registration result. -/
def registrationAccept (result : UInt8) (ies : Octets := []) : Message := [0x7e, 0x00, 0x42, 1, result] ++ ies

/-! ### Timers and indications -/

def t3513 := "T3513"
def t3555 := "T3555"
def t3565 := "T3565"
def reachTimers : List String := [t3513, t3555, t3565]
/-- The slice deregistration inactivity timer of an S-NSSAI: add `.of`. -/
def sliceTimer := "slice deregistration inactivity timer"
/-- The local timer of the AMF for an S-NSSAI rejected because the maximum number of UEs was reached: add `.of`. -/
def localSliceTimer := "local timer of the AMF for a rejected S-NSSAI"
/-- Lower layers indicate that the CONFIGURATION UPDATE COMPLETE could not be transmitted. Say with `inTaiList` whether the current TAI is still in the list. -/
def completeNotTransmitted := indication "transmission failure of CONFIGURATION UPDATE COMPLETE"
/-- The network is told by lower layers that they received the NGAP UE context resume request or path switch request. -/
def resumeRequested := indication "NGAP UE context resume request or path switch request received"
/-- Lower layers of the UE confirm that the signalling connection is established. -/
def connectionEstablished := indication "signalling connection established"
/-- The emergency PDU session of the UE is released. -/
def emergencySessionReleased := indication "emergency PDU session released"
/-- The UE selects a PLMN or an SNPN that is not equivalent to the registered one. -/
def selectsOtherPlmn := indication "non-equivalent PLMN or SNPN selected"
/-- A paging with this access type reaches the UE; one with a TMGI as paging identity. -/
def isPagedFor (x : Access) : Act := (indication "paging").over x
def isPagedByTmgi := indication "paging with a TMGI"

/-! ### What the AMF has to update -/

/-- The AMF uses, or needs to use, the generic UE configuration update procedure for this item. -/
def isToUpdate (item : String) : Act := { verb := "is to update the UE configuration", name := item }
/-- Parameters. The names serve for what is considered as valid, stored or deleted too. `guti5g`, `taiList`, `serviceAreaList`, `ladnInformation`, `locationValidity`, `waitRange` above belong here. -/
def truncatedTmsi := "truncated 5G-S-TMSI configuration"
def nitzInformation := "NITZ information"
def extendedLadn := "extended LADN information"
def allowedNssai := "allowed NSSAI"
def configuredNssai := "configured NSSAI"
def rejectedNssaiItem := "rejected NSSAI"
def nssrgInformation := "NSSRG information"
def timeValidity := "S-NSSAI time validity information"
def partiallyAllowed := "partially allowed NSSAI"
def partiallyRejected := "partially rejected NSSAI"
def onDemandNssai := "on-demand NSSAI"
def nsagInformation := "NSAG information"
def alternativeNssai := "alternative NSSAI"
def pendingNssai := "pending NSSAI"
def cagInformation := "CAG information list"
def radioCapabilityId := "UE radio capability ID"
def t3447Value := "T3447 value"
def peipsInformation := "PEIPS assistance information"
def utilizationInformation := "access technology utilization control information"
def lpWuspsInformation := "LP-WUSPS assistance information"
def lpWusStatus := "LP-WUS status"
def disasterPlmns := "list of PLMN(s) to be used in disaster condition"
def roamingWaitRange := "disaster roaming wait range"
def coverageOffset := "discontinuous coverage maximum time offset"
def accessCategories := "operator-defined access category definitions"
def smsIndication := "SMS indication"
def registrationResult := "5GS registration result"
def mpsIndicator := "MPS indicator"
def mcsIndicator := "MCS indicator"
/-- The UE is to delete the network-assigned UE radio capability IDs. -/
def radioCapabilityRemoval := "deletion of the network-assigned UE radio capability IDs"
/-- The user's network slicing subscription has changed in the UDM. -/
def sliceSubscription := "network slicing subscription"
/-- The UE does not support network slice usage control, the slice deregistration inactivity timer has expired, and the AMF removes the on-demand S-NSSAI from the allowed NSSAI. -/
def onDemandRemoved := "allowed NSSAI without an on-demand S-NSSAI whose timer expired"
/-- The information is to be removed from the UE. All the replaced S-NSSAIs are available again. -/
def utilizationRemoval := "removal of the access technology utilization control information"
def lpWuspsRemoval := "removal of the LP-WUSPS assistance information"
def allReplacedAvailable := "availability of all the replaced S-NSSAIs"
/-- The UE is to be told that it is registered for emergency services: also because it is registered for disaster roaming services and has an emergency PDU session (4.24). -/
def emergencyIndication := "registration for emergency services"
/-- What asks for a registration procedure: re-negotiation of parameters; an AMF relocation, because of the allowed NSSAI, the supported S-NSSAIs re-configured in the AMF, the partially allowed or the configured NSSAI; new NSSRG information that leaves no value common to all the S-NSSAIs of the allowed NSSAI;
changes to the allowed NSSAI only, that require a registration, when the AMF is unable to determine an allowed NSSAI; a change in the restriction on enhanced coverage or CE mode B; the end of the disaster condition for a UE in 5GMM-CONNECTED mode registered for disaster roaming services; a redirection to EPC; a change of the SMSF. -/
def renegotiation := "parameter re-negotiation"
def allowedRelocation := "allowed NSSAI that requires an AMF relocation"
def reconfiguredRelocation := "re-configuration of supported S-NSSAIs that requires an AMF relocation"
def partialRelocation := "partially allowed NSSAI that requires an AMF relocation"
def configuredRelocation := "configured NSSAI that requires an AMF relocation"
def nssrgWithoutCommonValue := "NSSRG information that requires a new requested NSSAI"
def undeterminedAllowed := "changes to the allowed NSSAI only, without an allowed NSSAI determined"
def enhancedCoverage := "restriction on the use of enhanced coverage or CE mode B"
def redirectionToEpc := "redirection to EPC"
def smsfChange := "change of the SMSF"
/-- UUAA-MM has succeeded; has failed; is revoked. With `.of`: the CAA-level UAV ID, the payload, the payload type that the UAS-NF provides. The C2 authorization of a payload of type "C2 authorization payload" was successful, or was not or is revoked. UAS services become enabled. -/
def uuaaSucceeded := "successful UUAA-MM"
def uuaaFailed := "failed UUAA-MM"
def uuaaRevoked := "UUAA revocation notification"
def uavIdGiven := "service-level device ID"
def payloadGiven := "service-level-AA payload"
def payloadTypeGiven := "service-level-AA payload type"
def c2Authorized := "successful C2 authorization"
def c2Refused := "unsuccessful or revoked C2 authorization"
def uasEnabled := "UAS services enabled"
/-- The use of access identity 1, of access identity 2, is valid; is no longer valid. -/
def identityIsValid (n : Nat) : String := if n = 1 then "access identity 1 valid" else "access identity 2 valid"
def identityIsNotValid (n : Nat) : String := if n = 1 then "access identity 1 no longer valid" else "access identity 2 no longer valid"
/-- The operator policy on the exemption of UEs from service area restrictions; the RAN timing synchronization status. `mbsrNoLonger` and `mbsrNow`, above, serve here too. -/
def exemptionPolicy := "operator policy on UE exemption for service area restrictions"
def ranTiming := "RAN timing synchronization"
/-- The AMF, which only has the extended LADN information, decides to provide it as LADN information to a UE that does not support LADN per DNN and S-NSSAI. -/
def ladnFromExtended := "LADN information made from the extended LADN information"
/-- With `.of` the S-NSSAI. Its NSSAA is completed as a success, over the access of the requested S-NSSAI given with `.over`; as a failure; its authorization is revoked while it is in the allowed NSSAI. The maximum number of UEs is reached for this S-NSSAI of the allowed NSSAI.
This alternative S-NSSAI is to replace another one. This replaced S-NSSAI is available again; is not supported because the UE moved out of its NS-AoS, while the alternative one is available. -/
def nssaaSucceeded := "successful NSSAA"
def nssaaFailed := "failed NSSAA"
def nssaaRevoked := "revoked NSSAA"
def maximumReached := "maximum number of UEs reached"
def newAlternative := "alternative S-NSSAI for a replaced one"
def replacedAvailable := "replaced S-NSSAI available again"
def replacedOutsideAos := "replaced S-NSSAI outside its NS-AoS"
def sliceItems : List String := [nssaaSucceeded, nssaaFailed, nssaaRevoked, maximumReached, newAlternative, replacedAvailable, replacedOutsideAos]
def updateItems : List String := [guti5g, taiList, truncatedTmsi, serviceAreaList, nitzInformation, ladnInformation, extendedLadn, allowedNssai, configuredNssai, rejectedNssaiItem, nssrgInformation, locationValidity, timeValidity, partiallyAllowed, partiallyRejected, onDemandNssai, nsagInformation,
  alternativeNssai, cagInformation, radioCapabilityId, t3447Value, peipsInformation, utilizationInformation, lpWuspsInformation, sliceSubscription, onDemandRemoved, utilizationRemoval, lpWuspsRemoval, allReplacedAvailable, emergencyIndication, renegotiation, allowedRelocation,
  reconfiguredRelocation, partialRelocation, configuredRelocation, nssrgWithoutCommonValue, undeterminedAllowed, enhancedCoverage, disasterOver, redirectionToEpc, smsfChange, uuaaSucceeded, uuaaFailed, uuaaRevoked, uavIdGiven, payloadGiven, payloadTypeGiven, c2Authorized, c2Refused, uasEnabled,
  identityIsValid 1, identityIsNotValid 1, identityIsValid 2, identityIsNotValid 2, exemptionPolicy, ranTiming, ladnFromExtended, radioCapabilityRemoval, mbsrNoLonger, mbsrNow]

/-! ### Facts: what the UE supports, as it has indicated it to the network -/

def supportsNssrg := fact "supporting NSSRG"
def supportsTimeValidity := fact "supporting S-NSSAI time validity information"
def supportsLocationValidity := fact "supporting S-NSSAI location validity information"
def supportsPartialSlice := fact "supporting partial network slice"
def supportsUsageControl := fact "supporting network slice usage control"
def supportsReplacement := fact "supporting network slice replacement"
def supportsLadnPerSlice := fact "supporting LADN per DNN and S-NSSAI"
def supportsNsag := fact "supporting NSAG"
def supportsRacs := fact "supporting RACS"
def supportsMintEps := fact "supporting MINT-EPS"
def supportsDiscontinuousCoverage := fact "supporting discontinuous coverage"
def supportsPeips := fact "supporting PEIPS assistance information"
def supportsLpWusps := fact "supporting LP-WUSPS assistance information"
def supportsLpWusDisabling := fact "supporting LP-WUS disabling"
def supportsMpsUpdate := fact "supporting MPS indicator update via the UE configuration update procedure"
def supportsMcsUpdate := fact "supporting MCS indicator update via the UE configuration update procedure"
def supportsRanTiming := fact "supporting reconnection due to RAN timing synchronization status change"
def supportsHpaep := fact "supporting HPAEP"
/-- The MUSIM UE supports the paging indication for voice services; the network has indicated "paging indication for voice services supported" to it. -/
def supportsVoiceIndication := fact "supporting the paging indication for voice services"
def voiceIndicationOffered := fact "told that the paging indication for voice services is supported"
/-- The UE operates as an MBSR; it is registered for UAS services. -/
def operatesAsMbsr := fact "operating as an MBSR"
def registeredForUas := fact "registered for UAS services"

/-! ### Facts: what the AMF knows and decides -/

/-- The network supports and accepts the use of the PEIPS, of the LP-WUSPS assistance information for the UE. -/
def acceptsPeips := fact "granted the PEIPS assistance information"
def acceptsLpWusps := fact "granted the LP-WUSPS assistance information"
/-- LP-WUS is disabled for the UE; it is enabled when this ceases. -/
def lpWusDisabled := fact "one with LP-WUS disabled"
/-- The allowed NSSAI changes in a way that calls for a new registration of the UE, and the AMF finds no allowed NSSAI to give. -/
def allowedUnknown := fact "in need of a registration without an allowed NSSAI determined"
/-- The subscription information includes the NSSRG information. With `.of` an S-NSSAI: `nssrgValue v`: this is one of its NSSRG values; `defaultSlice`: it is a default S-NSSAI; `subscribedSlice`: it is subscribed; `pendingSlice`: it is in the pending NSSAI. `allSubscribedAllowed`: the UDM indicated that all subscribed S-NSSAIs can be given. -/
def subscribedNssrg := fact "one whose subscription includes NSSRG information"
def nssrgValue (v : Nat) : Act := { verb := "is", name := "one whose S-NSSAI has the NSSRG value", value := toString v }
def defaultSlice := fact "subscribed to the default S-NSSAI"
def subscribedSlice := fact "subscribed to the S-NSSAI"
def pendingSlice := fact "waiting for the pending S-NSSAI"
def allSubscribedAllowed := fact "one to which the UDM lets all subscribed S-NSSAIs be given"
/-- With `.of` an S-NSSAI: it is subject to NSAC; EAC mode is activated for it, deactivated when this ceases. The alternative S-NSSAI is already in the current allowed or partially allowed NSSAI, in the current configured NSSAI. -/
def subjectToNsac := fact "concerned by NSAC for the S-NSSAI"
def eacMode := fact "concerned by EAC mode for the S-NSSAI"
def alreadyAllowed := fact "in possession of the S-NSSAI in its allowed or partially allowed NSSAI"
def alreadyConfigured := fact "in possession of the S-NSSAI in its configured NSSAI"
/-- The UE is subscribed to the LADN DNN for a single S-NSSAI only; the AMF has LADN information, extended LADN information. -/
def singleSliceLadn := fact "subscribed to the LADN DNN for a single S-NSSAI"
def amfHasLadn := fact "one for which the AMF has LADN information"
def amfHasExtendedLadn := fact "one for which the AMF has extended LADN information"
/-- The update removed CAG-IDs authorized for the serving PLMN or an equivalent one; it set for one of them the indication that the UE is only allowed to access 5GS via CAG cells, which was not set before. -/
def cagIdsRemoved := fact "deprived of authorized CAG-IDs by the update"
def cagOnlyNow := fact "newly only allowed to access 5GS via CAG cells"
/-- The AMF asked the SMF for the release of the non-emergency PDU sessions over 3GPP access because of the updated "CAG information list". -/
def otherSessionsReleased := fact "left with its emergency PDU session because of the updated CAG information list"
/-- The service request that led to the connection was triggered by 5GSM downlink signalling pending; this signalling has been transported. -/
def forSessionSignalling := fact "reached for 5GSM downlink signalling"
def signallingTransported := fact "given the 5GSM downlink signalling"
/-- Before the update, the UE had another PEIPS assistance information, LP-WUSPS assistance information, access technology utilization control information, LP-WUS status. -/
def hadOther (item : String) : Act := { verb := "is", name := "previously assigned a different", value := item }
/-- The response of the UE to paging comes from a tracking area within the old and the new TAI list. -/
def inBothTaiLists := fact "in a tracking area of the old and of the new TAI list"
/-- No user-plane resources of PDU sessions need to be re-established. -/
def noUserPlaneNeeded := fact "in no need of user-plane resources"

/-! ### Facts: what the UE has -/

/-- The registration area contains TAIs of different PLMNs, which are equivalent PLMNs. The UE has this item stored: an NSSAI. -/
def areaOfSeveralPlmns := fact "in a registration area with TAIs of several equivalent PLMNs"
def hasStored (item : String) : Act := { verb := "is", name := "in possession of the stored", value := item }
/-- The UE is not in N1 mode. -/
def outsideN1 := fact "in another mode than N1 mode"
/-- The UE has the access identity 1 or 2 from its USIM or its configuration too, whatever the network indicates (24.501 4.5.2, 4.5.2A). -/
def identityOfItsOwn (n : Nat) : Act := { verb := "is", name := "configured by itself for the access identity", value := toString n }
/-- The substate of 5GMM-REGISTERED over 3GPP access. -/
def inSubstate (state : String) : Act := { verb := "is", name := "over 3GPP access in the state", value := state }
def registeredNormal := "5GMM-REGISTERED.NORMAL-SERVICE"
def attemptingUpdate := "5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE"
def noCellAvailable := "5GMM-REGISTERED.NO-CELL-AVAILABLE"
def updateNeeded := "5GMM-REGISTERED.UPDATE-NEEDED"
/-- The 5GMM-IDLE mode over 3GPP access is with suspend indication. -/
def suspended := fact "in 5GMM-IDLE mode with suspend indication"
/-- The UE is in MICO mode; the unavailability period is activated, or about to be. -/
def micoMode := fact "in MICO mode"
def unavailabilityActive := fact "in an activated unavailability period"
def unavailabilityNear := fact "about to activate the unavailability period"
/-- The MUSIM UE is not able to answer the NOTIFICATION by a service request or a registration; it decides not to accept the paging; the network supports the rejection of paging. -/
def unableToAnswer := fact "not able to answer the notification as asked"
def declinesPaging := fact "one that decides not to accept the paging"
def pagingRejectionSupported := fact "told that the reject paging request is supported"
/-- The UE has joined the multicast MBS session of the TMGI of the paging. -/
def joinedTmgi := fact "in the multicast MBS session of the TMGI"
/-- A local release was performed in the UE for its single access PDU sessions associated with 3GPP access, or for the user plane resources on 3GPP access of its MA PDU sessions. -/
def releasedOver3gpp := fact "one that locally released PDU sessions or user plane resources over 3GPP access"

/-! ### Facts: PDU sessions. All of them with `.of (session n)` -/

/-- It is associated with an S-NSSAI that is not in the new allowed NSSAI. It is the PDU session for OAM access of the MBSR. -/
def sliceNoLongerAllowed := fact "in a PDU session of an S-NSSAI that is not in the new allowed NSSAI"
def oamSession := fact "in the PDU session for OAM access"

/-! ### Paging and notification: what is pending -/

/-- This is pending for the UE. Add `.over .non` when it is associated with non-3GPP access. -/
def isToReach (kind : String) : Act := { verb := "is to reach the UE", name := kind }
def pendingData := "user data"
def pendingVoice := "user data related to voice service"
def pendingMm := "5GMM signalling"
def pendingSm := "5GSM signalling"
def pendingVoiceSm := "5GSM signalling of the PDU session of voice service"
def pendingSms := "mobile terminating SMS"
def pendingKinds : List String := [pendingData, pendingVoice, pendingMm, pendingSm, pendingVoiceSm, pendingSms]
/-- The type of the paging restriction stored in the AMF (24.501 9.11.3.77): 1 all paging, 2 except voice service, 3 except specified PDU sessions, 4 except both; 0: none is stored. True for 0 from the start. `sessionNotRestricted`: what is pending is for a PDU session for which paging is not restricted. -/
def restrictionIs (type : Nat) : Act := { verb := "is", name := "under the paging restriction of type", value := toString type }
def sessionNotRestricted := fact "waited for in a PDU session whose paging is not restricted"
/-- The UE uses eDRX; its paging time window is open now; its eDRX cycle is longer than 5.12 seconds in an E-UTRA cell, 10.24 seconds in an NR cell, connected to 5GCN. -/
def usesEdrx := fact "using eDRX"
def windowOpen := fact "within its paging time window"
def longCycle := fact "in an eDRX cycle beyond the limit of its cell"
/-- All the PDU sessions over 3GPP access are associated with control plane only indication; the S-NSSAIs of the PDU sessions are not in the allowed nor in the partially allowed NSSAI for 3GPP access. -/
def onlyControlPlaneSessions := fact "one whose PDU sessions over 3GPP access are all control plane only"
def slicesNotFor3gpp := fact "one whose PDU sessions have S-NSSAIs not allowed for 3GPP access"
/-- The downlink signalling or data is associated with priority user-plane resources, or is an MT SMS with priority for MPS for messaging; the local policy allows paging priority. The paging under way was sent with paging priority. -/
def hasPriority := fact "waited for by something with priority"
def priorityAllowed := fact "one for which paging priority is allowed by local policy"
def pagedWithPriority := fact "being paged with priority"
/-- The security mode control or authentication procedure performed during the registration has completed successfully. -/
def securityCompleted := fact "successfully through security mode control or authentication"

/-- The facts of these procedures that have a value from the start. -/
def usuallyReached : List (Act × Bool) :=
  (restrictionIs 0, true) :: ([suspended, micoMode, unavailabilityActive, unavailabilityNear, outsideN1, declinesPaging, unableToAnswer, usesEdrx, onlyControlPlaneSessions, slicesNotFor3gpp, hasPriority, subscribedNssrg, allowedUnknown, otherSessionsReleased, registeredForUas, operatesAsMbsr, releasedOver3gpp, areaOfSeveralPlmns, identityOfItsOwn 1, identityOfItsOwn 2] : List Act).map (·, false)

/-! ### Deeds of both sides -/

/-- The node considers what it has received or given for this item as valid, what was there before as invalid, as still valid. -/
def considersNewValid (item : String) : Act := { verb := "considers the new one as valid", name := item }
def considersOldInvalid (item : String) : Act := { verb := "considers the old one as invalid", name := item }
def considersOldValid (item : String) : Act := { verb := "considers the old one as valid", name := item }
/-- The node manages this parameter independently for each access type; commonly for both. -/
def manages (item way : String) : Act := { verb := "manages", name := item, value := way }
def perAccess := "per access type"
def forBoth := "commonly for both access types"
def configurationUpdate := "generic UE configuration update"
def notificationProcedure := "notification"
/-- The node uses the T3447 value the next time that the timer is started. -/
def usesNext (timer : String) : Act := { verb := "uses the new value at the next start", name := timer }

/-! ### Deeds of the UE -/

/-- The UE uses this information, the one received or the one that it has. -/
def uses (item : String) : Act := { verb := "uses", name := item }
/-- Its network-assigned UE radio capability IDs, for `deletes`: those associated with the RPLMN or RSNPN, for the selected entry of the "list of subscriber data" or the selected PLMN subscription where 5.4.4.3 says so. -/
def assignedRadioIds := "network-assigned UE radio capability IDs"
/-- The UE stores the item in the one of each PLMN of the registration area. -/
def storesForEach (item : String) : Act := { verb := "stores for each PLMN of the registration area", name := item }
/-- The slicing information and the NSSAI inclusion mode of every PLMN and SNPN but the current one; the TAIs of the list for roaming that were added for S-NSSAIs rejected for the registration area. -/
def otherSlicing := "network slicing information and NSSAI inclusion mode of the other PLMNs and SNPNs"
def sliceTais := "tracking areas in 5GS forbidden tracking areas for roaming added for rejected S-NSSAIs"
/-- The UE indicates this to its lower layers; passes it to its upper layers. -/
def tellsLower (what : String) : Act := { verb := "indicates to lower layers", name := what }
def tellsUpper (what : String) : Act := { verb := "passes to upper layers", name := what }
def gutiFor3gpp := "5G-GUTI, for 3GPP access"
def wusEnabledStatus := "LP-WUS enabled"
def wusDisabledStatus := "LP-WUS disabled"
def mbsrStatus := "status of the MBSR authorization"
def serviceLevelContainer := "service-level-AA container"
def serviceLevelResponse := "service-level-AA response"
def serviceLevelStatus := "service-level-AA service status indication"
/-- The UE considers SMS over NAS as not allowed by the network; itself as registered for emergency services. -/
def considersNoSms : Act := { verb := "considers SMS over NAS as not allowed" }
def considersEmergency : Act := { verb := "considers itself registered for emergency services" }
/-- The UE acts as a UE with access identity 1 configured for MPS, 2 configured for MCS: in all NG-RAN, `.over .gpp`, or in non-3GPP access, `.over .non`, of the registered PLMN or SNPN and its equivalent ones. -/
def actsWithIdentity (n : Nat) : Act := { verb := "acts as a UE with the access identity", value := toString n }
/-- Tasks of the UE, for `performs`: 5.3.1.4, 5.5.1.3.2 and 5.6.1.1 for the RAN timing synchronization; 5.3.1.5 after a paging or a NOTIFICATION in 5GMM-IDLE mode with suspend indication. -/
def ranTimingHandling := "handling of the RAN timing synchronization status change"
def resumeHandling := "handling of 5.3.1.5"
def specificProcedureName := "5GMM specific procedure"
def thePaging := "the paging"
def theNotification := "the NOTIFICATION"
def cagListContent := "the content of the CAG information list IE"

/-! ### Deeds of the network -/

/-- The AMF requests the lower layer to start paging. `.over .gpp` or `.over .non` says in which access, if it matters. -/
def pages : Act := { verb := "requests the start of paging" }
/-- What it says or asks with it: an indication for the lower layer; the identities and the TAI list that it uses. -/
def pagesWith (what : String) : Act := { verb := "pages with", name := what }
def forNon3gpp := "association with non-3GPP access"
def edrxParameters := "eDRX cycle length and paging time window length"
def voiceIndication := "Voice Service Indication"
def pagingPriority := "paging priority"
def allowedCag := "allowed CAG list and CAG-only indication"
/-- The start comes T time ahead of the beginning of the next paging time window. -/
def aheadOfWindow := "start ahead of the next paging time window"
/-- After an update that may not have reached the UE: the 5G-S-TMSI of the old 5G-GUTI, with the old paging subgroup IDs and LP-WUS status if any; the new ones; the area of the old, of the new TAI list. -/
def oldIdentity := "old 5G-S-TMSI"
def newIdentity := "new 5G-S-TMSI"
def oldArea := "area of the old TAI list"
def newArea := "area of the new TAI list"
/-- The AMF notifies the SMF that the UE is unreachable; that it was reachable but did not accept to re-establish the user-plane resources. -/
def unreachableNotice := "notification to the SMF that the UE is unreachable"
def notAcceptedNotice := "notification to the SMF that the UE did not accept the user-plane resources"
/-- The AMF starts the identification procedure; performs NSAC for the S-NSSAI given with `.of`. -/
def identificationProcedure := "identification procedure"
def performsNsac : Act := { verb := "performs NSAC for the S-NSSAI" }
/-- With `.of (session n)`: the AMF notifies the SMF to initiate the network-requested PDU session release procedure. -/
def notifiesForRelease : Act := { verb := "notifies the SMF to release the PDU session by the network-requested procedure" }

/-! ## Common procedures and faulty messages (24.501 5.4.2, 5.4.3, 5.4.6, 5.4.7, 7)

What follows was added for the security mode control, the identification, the 5GMM status, the network slice-specific authentication and authorization (NSSAA), and for the unknown, unforeseen and erroneous protocol data. It changes nothing above. How to write it:

* **The messages** are those of the next section. What a message contains is read from its octets: no deed says it again. The replayed capabilities, the message that comes back in a NAS message container and the S-NSSAI of an EAP message are compared with what came before.
* **A common procedure is wanted** with `isToInitiate`; an EAP message that the AMF or the UE has to relay for an S-NSSAI comes with `(isGivenEap ..).of`. It is under way from the request that the network sends until the answer, the fifth expiry of its timer, the loss of the connection, or `aborts`.
* **The deeds after a message is sent** (its timer, its protection) are written before the next cause, as the message itself.
* **What an AMF or UE knows of the security contexts** is said by facts before the cause. Those of `usuallyCommon` have a value from the start.
* **A security mode command that can be accepted** is the fact `canAccept`, said before the message comes: it is the result of the checks of 5.4.2.3.
* **T3575 runs for each S-NSSAI**: `(starts t3575).of [1]`, `(aborts nssaaProcedure).of [1]`. An S-NSSAI is given without its length.
* **A 5GSM message** is written with `sessionMessage`, alone or inside `ulTransport` or `dlTransport`. The faults that its octets show (length, message type, identities) need no fact. For the others, say the fault with `hasFault` before the message comes, and take it back with `ceases` after; it is that of the 5GSM message if there is one inside. -/

/-! ### Messages -/

def identityRequest (type : Nat) : Message := otherMessage 0x5b [type.toUInt8]
/-- `identity`: the contents of the 5GS mobile identity IE; `noIdentity`: the one that says "No identity". -/
def identityResponse (identity : Octets) : Message := otherMessage 0x5c (octets 2 identity.length ++ identity)
def noIdentity : Octets := [0]
def imeisvExample : Octets := [0x35, 0x21, 0x43, 0x65, 0x87, 0x09, 0x21, 0x43, 0xf5]
def macExample : Octets := [0x06, 1, 2, 3, 4, 5, 6]
def eui64Example : Octets := [0x07, 1, 2, 3, 4, 5, 6, 7, 8]
/-- `algorithms`: ciphering in the high four bits, integrity in the low four, 0 is the null algorithm. `ksi`: with its TSC bit, 8 for a mapped context. -/
def securityCommand (algorithms ksi : Nat) (ies : Octets := []) (capabilities : Octets := [0xe0, 0xe0]) : Message :=
  otherMessage 0x5d ([algorithms.toUInt8, ksi.toUInt8, capabilities.length.toUInt8] ++ capabilities ++ ies)
def securityComplete (ies : Octets := []) : Message := otherMessage 0x5e ies
def securityReject (cause : Nat) : Message := otherMessage 0x5f [cause.toUInt8]
def mmStatus (cause : Nat) : Message := otherMessage 0x64 [cause.toUInt8]
/-- An EAP message of RFC 3748: `code` 1 request, 2 response, 3 success, 4 failure. -/
def eapMessage (code : Nat) (rest : Octets := []) : Octets := [code.toUInt8, 1] ++ octets 2 (4 + rest.length) ++ rest
/-- NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND, COMPLETE, RESULT. -/
def nssaaMessage (type : UInt8) (slice eap : Octets) : Message := otherMessage type (slice.length.toUInt8 :: slice ++ octets 2 eap.length ++ eap)
def nssaaCommand := nssaaMessage 0x50
def nssaaComplete := nssaaMessage 0x51
def nssaaResult := nssaaMessage 0x52
/-- A 5GSM message, by its message type (24.501 9.7): PDU session identity, procedure transaction identity, and all that follows the message type. -/
def sessionMessage (type : UInt8) (session pti : Nat) (rest : Octets := []) : Message := [0x2e, session.toUInt8, pti.toUInt8, type] ++ rest
/-- UL NAS TRANSPORT, DL NAS TRANSPORT with this 5GSM message as payload. -/
def ulTransport (payload : Message) (ies : Octets := []) : Message := otherMessage 0x67 (1 :: octets 2 payload.length ++ payload ++ ies)
def dlTransport (payload : Message) (ies : Octets := []) : Message := otherMessage 0x68 (1 :: octets 2 payload.length ++ payload ++ ies)

/-! ### Causes -/

def t3510 := "T3510"
def t3560 := "T3560"
def t3570 := "T3570"
/-- T3575 runs for one S-NSSAI, given with `.of`. -/
def t3575 := "T3575"
def commonTimers : List String := [t3510, t3560, t3570, t3575]

/-- The network initiates this common procedure over an access. -/
def isToInitiate (procedure : String) : Act := { verb := "is to initiate", name := procedure }
def securityModeControl := "security mode control"
def nssaaProcedure := "network slice-specific authentication and authorization"
/-- The AMF has one of the reasons of 5.4.2.1 to perform a security mode control. -/
def hasReasonToSecure (why : String) : Act := { verb := "has a reason for security mode control", name := why }
def changeOfAlgorithms := "change of the 5G NAS security algorithms of the current 5G NAS security context"
def changeOfUplinkCount := "change of the uplink NAS COUNT used in the latest SECURITY MODE COMPLETE"
def provisionOfEps := "provision of the Selected EPS NAS security algorithms to the UE"
/-- With `.of` the S-NSSAI: the AMF has an EAP-request message (its own or that of the AAA-S), or the EAP-success or EAP-failure message of the AAA-S; the upper layers of the UE provide an EAP-response message. -/
def isGivenEap (kind : String) : Act := { verb := "is given", name := kind }
def eapRequest := "EAP-request message"
def eapResponse := "EAP-response message"
def eapSuccess := "EAP-success message"
def eapFailure := "EAP-failure message"
/-- The UE registers over the other access to the PLMN where it is registered already, and the AMF decides to skip the primary authentication and key agreement. -/
def skipsAuthentication : Act := { verb := "skips the primary authentication of a UE registered to the same PLMN over the other access" }
def handoverCompleted := indication "intra AMF handover successfully completed"
def handoverFailed := indication "failure of the handover procedure"
def securityAnswerLost := indication "transmission failure of SECURITY MODE COMPLETE or SECURITY MODE REJECT"
def identityAnswerLost := indication "transmission failure of IDENTITY RESPONSE"
def nssaaAnswerLost := indication "transmission failure of NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE"
def arrivesFromS1 := indication "inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode"
/-- The UE verifies a SOR transparent container or a UE parameters update transparent container that it received. -/
def verifiesContainer : Act := { verb := "is to verify a SOR or UE parameters update transparent container" }

/-! ### Facts: security -/

/-- For the AMF, what the next SECURITY MODE COMMAND is for; for the UE, what the one that comes is for. -/
def newFrom5gAka := fact "to take into use the partial native 5G NAS security context created by a successful 5G AKA based primary authentication"
def newFromEap := fact "to take into use the partial native 5G NAS security context created by a successful EAP based primary authentication"
def needsMapped := fact "in need of creating a mapped 5G NAS security context"
def needsNative := fact "in need of taking the native 5G NAS security context into use"
def bringsNew := fact "to take a new 5G NAS security context into use"
def forOtherContext := fact "to take into use the new 5G NAS security context that was activated over the other access"
def changesAlgorithms := fact "to change the 5G security algorithms of the current 5G NAS security context"
def needsEps := fact "in need of providing the selected EPS NAS security algorithms to the UE"
def epsProvided := fact "one that has successfully provided the selected EPS NAS security algorithms to the UE"
def derivesHorizontally := fact "performing horizontal key derivation"
def hasValidContext := fact "in possession of a valid 5G NAS security context"
def hasIndicatedContext := fact "in possession of the valid current 5G NAS security context that the UE indicated"
def currentIsMapped := fact "using a mapped 5G NAS security context as the current one"
def authenticationFailed := fact "just through a failed primary authentication and key agreement"
def justAuthenticated := fact "just through a primary authentication and key agreement"
def contextUsable := fact "able to continue with a valid 5G NAS security context"
def establishingEmergency := fact "establishing an emergency PDU session"
def supportsN26 := fact "supporting the N26 interface"
/-- In the 5GMM capability IE of its REGISTRATION REQUEST, the UE set the S1 mode bit to "S1 mode supported". Read in this message if the AMF receives it with this IE. -/
def ueS1Mode := fact "serving a UE that indicated S1 mode supported in its 5GMM capability"
/-- The request of the UE did not pass the integrity check at the AMF; the AMF cannot decipher its NAS message container IE. -/
def requestFailedCheck := fact "given an initial NAS message that failed the integrity check"
def containerUndecipherable := fact "given a NAS message container that it cannot decipher"
/-- The SECURITY MODE COMMAND goes to a 5G-RG that acts on behalf of an AUN3 device; this device supports the 5G key hierarchy. -/
def servesAun3 := fact "sending to a 5G-RG acting on behalf of an AUN3 device"
def aun3KeyHierarchy := fact "sending for an AUN3 device that supports the 5G key hierarchy"
/-- The NAS key set identifier, with its TSC bit, of the native context; of the context of the source system. -/
def nativeKsiIs (n : Nat) : Act := (fact "aware of the ngKSI of the native context").of [n.toUInt8]
def sourceKsiIs (n : Nat) : Act := (fact "aware of the ngKSI of the context of the source system").of [n.toUInt8]
/-- The UE security capability that the UE sent, contents of the IE. Read in the REGISTRATION REQUEST if the AMF receives it with this IE. -/
def capabilitiesAre (o : Octets) : Act := (fact "aware of the UE security capability").of o

def canAccept := fact "given a security mode command that can be accepted"
def capabilitiesAltered := fact "given Replayed UE security capabilities that differ from the latest that it sent"
def matchesNonCurrent := fact "given the ngKSI of a valid non-current native 5G NAS security context that it holds"
def matchesMapped := fact "given the ngKSI of its current mapped 5G NAS security context"
def countZero := fact "through the integrity check with an estimated downlink NAS COUNT of 0"
def actsForFnRg := fact "the W-AGF acting on behalf of the FN-RG"
def actsForN5gc := fact "the W-AGF acting on behalf of the N5GC device"
def actsForAun3 := fact "the 5G-RG acting on behalf of the AUN3 device"
/-- The 5G-RG contains neither an IMEISV nor an IMEI. -/
def withoutImei := fact "a 5G-RG with neither an IMEISV nor an IMEI"
def supports3gppAccess := fact "supporting at least one 3GPP access technology"
def supportsNon3gppNas := fact "supporting NAS over untrusted or trusted non-3GPP access"
/-- The ongoing mobility or periodic registration was triggered by a request of the upper layers for an emergency services fallback. -/
def updateForFallback := fact "performing the ongoing registration for an emergency services fallback"
def hadContext := fact "one that used a 5G NAS security context before the security mode control"
def networkSupportsN26 := fact "in a network supporting the N26 interface"
def nowInS1 := fact "changed to S1 mode"

/-! ### Facts: identification, NSSAA, collisions -/

def identityUnavailable := fact "unable to encode the requested identity"
def hasUsim := fact "in possession of a valid USIM"
def supportsNssaa := fact "serving a UE that supports network slice-specific authentication and authorization"
/-- The S-NSSAI of the EAP message is an HPLMN S-NSSAI or an SNPN S-NSSAI. -/
def homeSlice := fact "authenticating for an HPLMN S-NSSAI or an SNPN S-NSSAI"
/-- The (re-)authentication of the UE completed successfully; it completed unsuccessfully when this ceases. -/
def sliceAuthenticated := fact "through a successful authentication for the S-NSSAI"
/-- The target tracking area of the handover is in the TAI list. A request of the network could not be delivered due to an intra AMF handover. -/
def targetInTaiList := fact "handing over to a tracking area of the TAI list"
def undelivered (kind : String) : Act := { verb := "could not deliver, due to an intra AMF handover, the message", name := kind }
/-- The transmission failure comes with a change in the current TAI. -/
def taiChanged := fact "in another current TAI than before the transmission failure"

/-- The N1 NAS signalling connection still exists; the UE is in the 5GMM-REGISTERED state, both after a failure. -/
def connectionExists := fact "in possession of an N1 NAS signalling connection"
def stillRegistered := fact "in the 5GMM-REGISTERED state after the failure"

/-! ### Facts: faulty messages -/

/-- What is wrong with the message that comes next. -/
def hasFault (fault : String) : Act := { verb := "is given a message with", name := fault }
def imperativeError := "an imperative message part error"
def missingMandatory := "a missing mandatory IE"
def incorrectMandatory := "a syntactically incorrect mandatory IE"
def unknownComprehension := "an IE with an unknown IEI encoded as comprehension required"
def outOfSequenceComprehension := "an out of sequence IE encoded as comprehension required"
def mandatoryFaults : List String := [imperativeError, missingMandatory, incorrectMandatory, unknownComprehension, outOfSequenceComprehension]
def missingConditional := "a missing conditional IE"
def unexpectedConditional := "an unexpected conditional IE"
def incorrectConditional := "a syntactically incorrect conditional IE"
/-- The same faults inside a Type 6 IE container information element. -/
def inContainer (fault : String) : String := fault ++ " in a Type 6 IE container"
def conditionalFaults : List String := [missingConditional, unexpectedConditional, incorrectConditional]
def unknownIe := "an IE with an unknown IEI not encoded as comprehension required"
def outOfSequenceIe := "an out of sequence IE not encoded as comprehension required"
def incorrectOptional := "a syntactically incorrect optional IE"
/-- An IE comes several times: its repetition is not specified; it is specified; it is, and its limit is exceeded. -/
def repeatedIe := "an IE repeated although no repetition is specified"
def specifiedRepetition := "an IE repeated as specified, within the limit"
def beyondLimit := "an IE repeated as specified, beyond the limit"
def semanticFault := "semantically incorrect contents"
/-- The type is not implemented by the receiver; the message is not compatible with the protocol state. -/
def notImplemented := "a message type that it has not implemented"
def wrongState := "a type not compatible with the protocol state"
/-- The state of the network is one where an unsolicited message with this extended protocol discriminator is not foreseen. -/
def unsolicited := fact "in a state where an unsolicited message of the protocol is not foreseen"
def ptiInUse := fact "using the PTI of the message"
def sessionExists := fact "in possession of the PDU session of the message"
/-- The PDU session of the message is in the state PDU SESSION INACTIVE in the UE. -/
def sessionInactive := fact "holding the PDU session of the message as PDU SESSION INACTIVE"
def repeatsAccepted := fact "given a network retransmission of an already accepted request"
def repeatsRejected := fact "given a network retransmission of an already rejected request"
/-- Clauses 5 and 6 specify a reaction to these semantically incorrect contents. -/
def reactionForeseen := fact "told by the procedures how to react to the semantically incorrect contents"
/-- The thresholds for errors were reached during this dedicated connection. -/
def thresholdReached := fact "beyond the thresholds for errors of the connection"

/-! ## Primary authentication and key agreement (24.501 5.4.1)

The network is told that it `isToInitiate primaryAuthentication`. In the EAP based procedure it then gets each EAP message that it has to transport with `isGivenEapMessage`, and the UE gets it in the NAS message. The method is read in the messages: no EAP message IE means 5G AKA; otherwise the type of the last EAP-request says EAP-AKA', EAP-TLS or another method.
An EAP server is a node of its own: `isAusf`, or `isAaaServer`. It is told `startsMethod`, gets the messages of the UE with `isGivenEapMessage` and sends its own with `sendsEap`.
What the UE finds wrong in a challenge is said before the challenge, with `finds`, and taken back with `ceases` before the next one: nothing is wrong unless it is said. The network says in the same way what it finds in the answer: `answerValid`, `mappingWrong`.
A W-AGF that acts on behalf of an N5GC device, or a 5G-RG on behalf of an AUN3 device, is a UE with the fact `actsForN5gc` or `actsForAun3`; the network that serves it has `servesN5gc` or `servesAun3`. -/

/-! ### Messages -/

/-- AUTHENTICATION REQUEST with an ngKSI, an ABBA of value 0000H and optional IEs: RAND and AUTN of a 5G authentication challenge, or an EAP message. -/
def authenticationRequest (ksi : Nat) (ies : Octets) : Message := [0x7e, 0x00, 0x56, ksi.toUInt8, 2, 0, 0] ++ ies
def challengeExample (n : UInt8) : Octets := 0x21 :: List.replicate 16 n ++ tlv 0x20 (List.replicate 16 1)
/-- AUTHENTICATION RESPONSE with the RES* of 5G AKA, or with an EAP message; AUTHENTICATION RESULT; AUTHENTICATION FAILURE; AUTHENTICATION REJECT. -/
def resStarExample : Octets := tlv 0x2d (List.replicate 16 1)
def authenticationResponse (ies : Octets) : Message := [0x7e, 0x00, 0x57] ++ ies
def authenticationResult (ksi : Nat) (eap : Octets) (ies : Octets := []) : Message := [0x7e, 0x00, 0x5a, ksi.toUInt8] ++ octets 2 eap.length ++ eap ++ ies
def authenticationFailure (cause : Nat) (ies : Octets := []) : Message := [0x7e, 0x00, 0x59, cause.toUInt8] ++ ies
def autsExample : Octets := tlv 0x30 (List.replicate 14 1)
def authenticationReject (ies : Octets := []) : Message := [0x7e, 0x00, 0x58] ++ ies
/-- An EAP-request (code 1) or EAP-response (code 2) of this type (RFC 3748 4.1): 1 Identity, 13 EAP-TLS, 21 EAP-TTLS, 50 EAP-AKA'. -/
def eapOfType (code type : UInt8) (rest : Octets := []) : Octets := [code, 1] ++ octets 2 (5 + rest.length) ++ [type] ++ rest
/-- An EAP-AKA' message: subtype (RFC 4187 11) and attributes. -/
def eapAka (code subtype : UInt8) (attributes : Octets := []) : Octets := eapOfType code 50 ([subtype, 0, 0] ++ attributes)
/-- Attributes: AT_KDF with this value, AT_KDF_INPUT with this network name of a length that is a multiple of four, AT_RESULT_IND, AT_PERMANENT_ID_REQ, AT_CLIENT_ERROR_CODE with the code 0 "unable to process packet", AT_NOTIFICATION that implies success or failure. -/
def atKdf (value : Nat) : Octets := [24, 1] ++ octets 2 value
def atKdfInput (name : Octets) : Octets := [23, (1 + name.length / 4).toUInt8] ++ octets 2 name.length ++ name
def atResultInd : Octets := [135, 1, 0, 0]
def atPermanentReq : Octets := [10, 1, 0, 0]
def atUnableToProcess : Octets := [22, 1, 0, 0]
def atNotification (success : Bool) : Octets := if success then [12, 1, 0x80, 0] else [12, 1, 0x40, 0]
/-- The serving network name "5G:x" stands for the SNN of 9.12.1. -/
def snnExample : Octets := [0x35, 0x47, 0x3a, 0x78]

/-! ### Causes -/

def primaryAuthentication := "primary authentication and key agreement"
/-- The timer after whose expiry the lists and counters changed by a message without integrity protection are erased.
Differs: FiveG.NetworkSelection.t3247, the same timer in the vocabulary of network selection, which does not import the one of NAS -/
def t3247 := "T3247"
def t3516 := "T3516"
def t3520 := "T3520"
/-- An EAP message, given as octets, comes to the node by another way than NAS: to the AMF from the AUSF, to be transported to the UE; to an EAP server, from the UE. -/
def isGivenEapMessage (o : Octets) : Act := { verb := "is given the EAP message", about := o }
/-- The EAP server starts one of these: the authentication with EAP-AKA', or the EAP based identification. -/
def startsMethod (what : String) : Act := { verb := "is to start in EAP", name := what }
def eapAkaPrime := "EAP-AKA'"
def eapIdentification := "EAP based identification"
/-- The UE could not transmit its AUTHENTICATION RESPONSE or AUTHENTICATION FAILURE. Say with `taiChanged` and `inTaiList` what became of the current TAI. -/
def authenticationAnswerLost := indication "transmission failure of AUTHENTICATION RESPONSE or AUTHENTICATION FAILURE"
/-- The UE enters 5GMM-IDLE mode: lower layer failure, release of the N1 NAS signalling connection, change to S1 mode. -/
def becomesIdle := indication "5GMM-IDLE mode entered"
/-- The current TAI changes after a challenge and before its answer is sent. Say with `inTaiList` whether the new one is in the list. -/
def taiChangesBeforeAnswer := indication "change in the current TAI before the AUTHENTICATION RESPONSE is sent"
/-- The UE concludes, for whatever reason, that the network has failed the authentication check. -/
def deemsNetworkFalse : Act := { verb := "deems that the network has failed the authentication check" }
/-- After an AUTHENTICATION FAILURE with #20 or #26, the network has compared the 5G-GUTI with the SUPI, as `mappingWrong` says. After one with #21, the re-synchronisation is complete. -/
def mappingChecked := indication "mapping of the 5G-GUTI to the SUPI checked"
def resynchronised := indication "re-synchronisation complete"
/-- The PDU session establishment procedure that was under way is completed. -/
def establishmentCompleted := indication "PDU session establishment procedure completed"

/-! ### Facts: the nodes and what they support -/

def isAusf := fact "an AUSF"
def isAaaServer := fact "an AAA server of the credentials holder or a default credentials server"
/-- The node supports a method, in a role. -/
def supports (what : String) : Act := { verb := "supports", name := what }
def eapProcedure := "the EAP based primary authentication and key agreement procedure"
def akaProcedure := "the 5G AKA based primary authentication and key agreement procedure"
def akaPrimePeer := "acting as EAP-AKA' peer"
def akaPrimeServer := "acting as EAP-AKA' server"
def tlsPeer := "acting as EAP-TLS peer"
def tlsServer := "acting as EAP-TLS server"
def otherPeer := "acting as EAP peer of another method with mutual authentication and generation of EMSK or MSK"
def otherServer := "acting as EAP server of another method with mutual authentication and generation of EMSK or MSK"
def ttlsPeer := "acting as EAP peer of EAP-TTLS with two phases of authentication and as peer of a legacy authentication protocol"
def ttlsServer := "acting as EAP server of EAP-TTLS with two phases of authentication"
def legacyServer := "acting as server of a legacy authentication protocol"
def deviceServerO := "acting as EAP server of at least one method of 33.501 annex O"
def deviceServerZ := "acting as EAP server of at least one method of 33.501 annex Z"
/-- The AUSF supports the authentication of N5GC devices, of AUN3 devices. -/
def authenticatesN5gc := fact "supporting authentication of the N5GC device"
def authenticatesAun3 := fact "supporting authentication of the AUN3 device"
/-- The method is EAP-TTLS with two phases of authentication, used in an SNPN. -/
def usesTtls := fact "authenticating by EAP-TTLS with two phases of authentication"

/-! ### Facts: the UE -/

/-- What the UE finds wrong in the challenge that comes next. -/
def finds (what : String) : Act := { verb := "finds in the challenge", name := what }
def macFailure := "an invalid MAC code"
def non5gBit := "a separation bit set to 0"
def ksiInUse := "an ngKSI already in use"
def sqnFailure := "a sequence number out of range"
/-- For EAP-AKA': a network name that is not the SNN or not that of the selected network; an AUTN that is not accepted; another error. -/
def snnFailure := "a network name that fails the SNN check"
def autnRefused := "an AUTN that is not accepted"
def otherEapError := "another error"
/-- EAP-TLS: the server certificate; another method, or what the device behind the UE says: the network is not authenticated. -/
def serverRefused := "a network that fails to be authenticated"
def challengeFaults : List String := [macFailure, non5gBit, ksiInUse, sqnFailure, snnFailure, autnRefused, otherEapError, serverRefused]
/-- The course does not tell what the UE finds when it checks a challenge, as in a capture of real traffic: nothing follows then from the silence on a fault. Without this fact, a UE that is not said to find a fault accepts the challenge. -/
def hidesItsFindings := fact "one whose own check of the challenge the course does not tell"
/-- The handling of the EAP-request of EAP-TLS or another method results in the generation of MSK or EMSK; the ME has chosen to generate a new KAUSF before the EAP-success message comes, and did it with the last EAP-request. -/
def generatesKeys := fact "led by the EAP message to the generation of MSK or EMSK"
def generatesEarly := fact "one that generates a new KAUSF before the EAP-success message"
def hasNewKeys := fact "in possession of a new KAUSF, a new KSEAF and a partial native 5G NAS security context from the EAP-request"
/-- These credentials contain an indication to use MSK for the derivation of KAUSF. -/
def mskIn (credentials : String) : Act := { verb := "has an indication to use MSK in", name := credentials }
def usimCredentials := "the credentials in the USIM"
def defaultCredentials := "the default UE credentials for primary authentication"
def entryCredentials := "the credentials in the selected entry of the list of subscriber data"
/-- After a handover or an inter-system change to N1 mode in 5GMM-CONNECTED mode; when it is false, the UE came from 5GMM-IDLE mode and had no handover since. -/
def movedWhileConnected := fact "after a handover or inter-system change to N1 mode in 5GMM-CONNECTED mode"
def sharedCell := fact "in a shared network cell"
def hasValid4gGuti := fact "in possession of a valid 4G-GUTI"
/-- With `.over` the access: the counter for the events "SIM/USIM considered invalid for GPRS services" or "USIM considered invalid for 5GS services over non-3GPP access", or for "the entry for the current SNPN considered invalid" over this access, has a value less than its maximum. Without: the SNPN-specific attempt counter. -/
def belowMaximum : Act := fact "left with a counter below its maximum value"
/-- An emergency service is started or ongoing in a way that no PDU session shows. A PDU session establishment procedure is ongoing. -/
def emergencyOngoing := fact "in an emergency service that is started or ongoing"
def establishingSession := fact "in an ongoing PDU session establishment procedure"
/-- It has to release the non-emergency PDU sessions, but waits for the end of the PDU session establishment procedure. -/
def releaseHeldBack := fact "one that has to release the non-emergency PDU sessions once the PDU session establishment procedure is completed"
/-- The EAP message that comes was received before. -/
def duplicateEap := fact "given a duplicate of an EAP message"

/-! ### Facts: the network -/

/-- After success, the AMF intends to initiate a security mode control that takes the new partial context into use. -/
def intendsToSecure := fact "to initiate a security mode control that takes the new partial context into use"
def servesN5gc := fact "sending to a W-AGF acting on behalf of an N5GC device"
/-- The network has decided not to retrieve the SUCI by an identification after the failure; the SUCI was used in a restarted authentication. -/
def declinesIdentification := fact "one that does not initiate an identification after the failure"
def restartedWithSuci := fact "in a primary authentication restarted with the SUCI"
/-- The AMF is configured to allow emergency registration without user identity, or prefers for an emergency PDU session not to follow the procedures for the authentication failure. -/
def allowsWithoutIdentity := fact "configured to allow emergency registration without user identity"
def sparesEmergency := fact "one that does not apply the procedures for the authentication failure to an emergency PDU session"
def answerValid := fact "given a valid authentication response"
def mappingWrong := fact "one whose mapping of the 5G-GUTI to the SUPI was incorrect"
/-- For an EAP server: the EAP-response passes the procedures of RFC 5448; the earlier ones for the challenge were successful; the SNN that the server has to use. -/
def responseAccepted := fact "successful in handling the EAP-response"
def challengeSucceeded := fact "successful in the earlier handling of the EAP-AKA' challenge"
def snnIs (o : Octets) : Act := (fact "aware of the SNN").of o

/-! ### Deeds -/

/-- An EAP server sends an EAP message. -/
def sendsEap (o : Octets) : Act := { verb := "sends the EAP message", about := o }
/-- The node generates a key, or derives one from another. -/
def generates (key : String) : Act := { verb := "generates", name := key }
def generatesFrom (key source : String) : Act := { verb := "generates", name := key, value := source }
def msk := "MSK"
def emsk := "EMSK"
def newKausf := "new KAUSF"
def newKseaf := "new KSEAF"
def newKamf := "new KAMF"
def pairwiseKey := "Pairwise master key"
def resAndResStar := "RES and RES*"
/-- The response that the USIM computes, for EAP-AKA'. -/
def resOnly := "RES"
def ckAndIk := "CK and IK"
def ckIkPrime := "CK' and IK'"
/-- For `stores` and `deletes`: RAND with RES*; the partial context, which exists already as `partialContext`; the KAMF in it. -/
def randAndRes := "RAND and RES*"
def kamfInContext := "KAMF in the new 5G NAS security context"
def creates (item : String) : Act := { verb := "creates", name := item }
def newPartialContext := "partial native 5G NAS security context identified by the ngKSI"
def identityInEap := "provision of the requested identity of 33.501 F.2 in the EAP-response"
/-- The ME passes this to the USIM; the relay passes this on to the device behind it. -/
def passesToUsim (what : String) : Act := { verb := "passes to the USIM", name := what }
def randAndAutn := "RAND and AUTN"
def passesToDevice (what : String) : Act := { verb := "passes to the device", name := what }
def anEapMessage := "EAP message"
def theAbba := "ABBA"
/-- The identity of the network that the UE uses for the check of the network name or for the KAMF. -/
def usesNetworkIdentity (which : String) : Act := { verb := "uses the network identity", value := which }
def ofSelected := "that of the selected PLMN or SNPN"
def ofBroadcast := "that of the broadcast system information"
def ofGuti5g := "that of the 5G-GUTI"
def ofGuti4g := "that of the 4G-GUTI"
/-- For `performs`. -/
def challengeCheck := "check of RAND and AUTN"
def ngKsiCheck := "check that the ngKSI is not already in use"
def usimCheck := "check whether there is a USIM"
def kdfCheck := "check of the key derivation function in AT_KDF"
def snnCheck := "check of the network name against the SNN and the identity of the network"
def incorrectAutnHandling := "handling of RFC 5448 3.2 for an incorrect AUTN"
def rfcHandling := "handling of the EAP-request/AKA'-challenge message of RFC 5448"
def duplicateHandling := "handling of a duplicate EAP message of RFC 3748"
def eapHandling := "handling of the EAP message received"
def aun3KeyHandling := "handling of the AUN3 device security key"
def annexU := "requirements of 33.501 annex U"
def resStarCheck := "check of the correctness of RES*"
def verificationTooEarly := "verification of the container with the new KAUSF"
def answerDiscarded := "discard of the AUTHENTICATION RESPONSE to be sent"
def unchangedContexts := "keeping of the 5GMM context and 5G NAS security context of the UE unchanged"
def mappingCheck := "check of the 5G-GUTI against the SUPI"
def resynchronisation := "re-synchronisation with the AUTS parameter: unused vectors deleted, new ones obtained"
def newParameters := "renegotiation with the UDM or AUSF of new authentication parameters"
def newKsiSelection := "selection of a new ngKSI"
def rrcRelease := "request to RRC to locally release the RRC connection"
def securityExecution := "security mode control procedure"
/-- The AMF puts the EAP-failure message in a response of the current 5GMM specific procedure. -/
def eapInResponse := "transport of the EAP-failure message in a response of the current 5GMM specific procedure"
def barsCell : Act := { verb := "treats the active cell as barred" }
def deemsPassed : Act := { verb := "deems that the network has passed the authentication check" }
/-- The UE ends the non-emergency PDU sessions by the UE-requested procedure; the AMF tells the SMF to end them. -/
def requestsReleaseOfOthers : Act := { verb := "initiates the UE-requested release of all non-emergency PDU sessions" }
def tellsSmfReleaseOfOthers : Act := { verb := "indicates to the SMF to release all non-emergency PDU sessions" }
def currentContext := "the current 5G NAS security context"
/-- For `aborts`. -/
def ongoingSpecific := "any ongoing 5GMM specific procedure"
/-- The UE handles this as 24.301 says when the authentication is not accepted by the network. -/
def asAuthenticationReject (parameter : String) : Act := { verb := "handles as for an authentication not accepted in EPS", name := parameter }
def emmParameters := "EMM parameters"
/-- The UE proceeds with this list item of 5.3.20 for 5GMM cause #3. -/
def proceedsAs (item : String) : Act := { verb := "proceeds for 5GMM cause #3 as list item", name := item }
def itemPlmn3gpp := "1) a) of 5.3.20.2"
def itemPlmnNon3gpp := "1) b) of 5.3.20.2"
def itemSnpn3gpp := "a) 1) of 5.3.20.3"
def itemSnpnNon3gpp := "a) 2) of 5.3.20.3"
/-- For `invalidates`: the USIM as a whole, or for one access, or for the selected entry; the entry for non-3GPP access. -/
def usimWhole := "USIM"
def usimFor5gsOver3gpp := "USIM for 5GS services via 3GPP access"
def usimFor5gsOverNon3gpp := "USIM for 5GS services via non-3GPP access"
def usimForSnpnOver3gpp := "USIM for the current SNPN via 3GPP access"
def usimForSnpnOverNon3gpp := "USIM for the current SNPN and for non-3GPP access"
def usimForEntry := "USIM for the selected entry"
def usimForEntryOver3gpp := "USIM for the selected entry via 3GPP access"
/-- The same item, considered as invalid without an end by T3245. -/
def lasting (item : String) : String := item ++ ", whatever T3245 does"
def subscriberEntryForNon3gpp := "selected entry of the list of subscriber data for non-3GPP access"
/-- What the node states of itself: after it, the deeds `supports` say what it supports, and `omits` what it does not; `mskIn` and `hasSpecificSupi` what its credentials are. -/
def declaresItself : Act := { verb := "states what it supports and holds" }
def hasSpecificSupi : Act := { verb := "holds a SUPI with the SUPI format network specific identifier" }
def eapOverN12 := "exchange of EAP messages using N12"
/-- Nothing is wrong in a challenge, a USIM is there, and no credentials contain an indication to use MSK, unless it is said. -/
def usuallyInAuthentication : List (Act × Bool) :=
  (hasUsim, true) :: ([generatesKeys, generatesEarly, hasNewKeys, movedWhileConnected, sharedCell, emergencyOngoing, establishingSession, releaseHeldBack, duplicateEap, usesTtls, servesN5gc, mskIn usimCredentials, mskIn defaultCredentials, mskIn entryCredentials, declinesIdentification, restartedWithSuci, allowsWithoutIdentity, sparesEmergency] ++ challengeFaults.map finds : List Act).map (·, false)

/-- The facts of these procedures that have a value from the start. -/
def usuallyCommon : List (Act × Bool) :=
  ([ptiInUse, sessionExists, homeSlice, supportsNssaa, supports3gppAccess].map (·, true)) ++
  ([newFrom5gAka, newFromEap, needsMapped, bringsNew, authenticationFailed, justAuthenticated, establishingEmergency, capabilitiesAltered, actsForFnRg, actsForN5gc, actsForAun3, withoutImei, updateForFallback, identityUnavailable, servesAun3, requestFailedCheck, containerUndecipherable,
    unsolicited, sessionInactive, repeatsAccepted, repeatsRejected, reactionForeseen, thresholdReached] ++ mandatoryFaults.map hasFault ++ conditionalFaults.map hasFault ++ conditionalFaults.map (hasFault <| inContainer ·) ++ [semanticFault, notImplemented, wrongState].map hasFault).map (·, false) ++ usuallyInAuthentication

/-! ### Deeds: security -/

/-- How a message is protected. -/
def protects (how : String) : Act := { verb := "protects the message", name := how }
def withDownlinkCount := "integrity protection with the downlink NAS COUNT that was reset"
def withKsiKey := "integrity protection with the 5G NAS integrity key based on the KAMF or mapped K'AMF that the ngKSI indicates"
def withCiphering := "ciphering"
def withKsiCiphering := "ciphering with the selected algorithm and the 5GS NAS ciphering key based on the KAMF or mapped K'AMF that the ngKSI indicates"
def withSelected := "integrity protection and ciphering with the selected 5GS algorithms"
def withFormer := "protection with the 5G NAS security context in use before the security mode control"
def setsHeader (type : String) : Act := { verb := "sets the security header type", value := type }
def newContextHeader := "integrity protected with new 5G NAS security context"
def newCipheredHeader := "integrity protected and ciphered with new 5G NAS security context"
def headerTypes : List String := ["plain 5GS NAS message, not security protected", "integrity protected", "integrity protected and ciphered", newContextHeader, newCipheredHeader]

def downlinkCount := "downlink NAS COUNT"
def uplinkCount := "uplink NAS COUNT"
/-- The UE sets the downlink NAS COUNT of the new context. -/
def setsDownlinkCount (value : String) : Act := { verb := "sets the downlink NAS COUNT", value := value }
def toZero := "0"
def toUsed := "the downlink NAS COUNT used for the successful integrity check"
def zeroesBothCounts : Act := { verb := "sets the uplink and downlink NAS COUNTs to zero" }
/-- For the access that is not the current one. -/
def activatesElsewhere : Act := { verb := "activates the new 5G NAS security context for the non-current access" }
def zeroesElsewhere : Act := { verb := "sets the uplink and downlink NAS COUNTs of the non-current access to zero" }
def takesIntoUse (context : String) : Act := { verb := "takes into use", name := context }
def indicatedContext := "the 5G NAS security context that the command indicates"
def nonCurrentNative := "the non-current native 5G NAS security context"
def localContext := "a locally derived 5G NAS security context"
def currentOverOther := "the current 5G NAS security context of the UE, over the access of the registration"
/-- For `deletes`; the current context that exists before the local one. -/
def existingContext := "existing current 5G NAS security context"
/-- Tasks, for `performs`. -/
def localKamf := "creation of a locally generated KAMF"
def horizontalDerivation := "derivation of a new K'AMF from KAMF"
def mappedGeneration := "generation of the mapped K'AMF"
def keyRederivation := "derivation of the 5G NAS keys from KAMF with the new 5G algorithm identities"
def epsSelection := "selection of ciphering and integrity algorithms to be used in the EPS"
def epsCheck := "check whether the selected EPS NAS security algorithms were successfully provided to the UE"
def integrityCheck := "integrity check of the SECURITY MODE COMMAND"
def capabilityCheck := "comparison of the Replayed UE security capabilities with the latest that it sent"
def ksiCheck := "check whether the ngKSI is that of the current mapped 5G NAS security context"
def eapSuccessHandling := "handling of the EAP-success message and the ABBA of 5.4.1.2"
def verificationWithNew := "verification of the container with the valid KAUSF"
/-- The key that the AMF puts in the AUN3 device security key IE. -/
def setsAun3Key (key : String) : Act := { verb := "sets the AUN3 device security key", value := key }
def masterSessionKey := "Master session key"
def kwagfKey := "KWAGF key"
def kausf := "KAUSF"
def kseaf := "KSEAF"
def sorCounter := "SOR counter"
def upuCounter := "UE parameter update counter"
def epsAlgorithms := "Selected EPS NAS security algorithms"
/-- The UE gives to the Selected EPS NAS security algorithms of its context the NAS security algorithms that the source MME gave it in S1 mode. -/
def setsEpsFromMme : Act := { verb := "sets the Selected EPS NAS security algorithms of the context to those received from the source MME" }
def replayedS1 := "the Replayed S1 UE security capabilities IE"
/-- For `aborts`: the ongoing procedure that triggered the security mode control; any 5GMM procedure that is ongoing. -/
def triggerProcedure := "ongoing procedure that triggered the security mode control"
def anyProcedure := "any ongoing 5GMM procedure"
/-- The UE runs again the ongoing procedure that triggered the common procedure, in the way that it chooses. -/
def rerunsTrigger : Act := { verb := "runs again the ongoing procedure that triggered the common procedure" }
/-- For `continues`, `aborts`: the registration under way when a new request comes, and the one of the new request; a procedure that is none of the others. -/
def newRegistration := "registration of the new REGISTRATION REQUEST"
def otherProcedure := "other 5GMM procedure"

/-! ### Deeds: identification, status, NSSAA -/

/-- As a response to a 5GMM STATUS, or beside an NSSAA message: any action that the radio interface shows; an action inside the node; any other action of the 5GMM layer. -/
def actsOverRadio : Act := { verb := "takes a specific action seen from the radio interface" }
def actsLocally : Act := { verb := "takes a local action" }
def actsBeside : Act := { verb := "takes another action of the 5GMM layer" }
def setsInfiniteTimer : Act := { verb := "sets the authenticator retransmission timer to infinite" }
/-- For `tellsUpper`: what the message gives. The AMF passes the EAP-response and its S-NSSAI to upper layers, or provides them to the AAA-S via the NSSAAF. -/
def eapAndSlice := "EAP message with its S-NSSAI"
def providesToServer : Act := { verb := "provides to the AAA-S via the NSSAAF", name := eapAndSlice }
/-- With `.of` the S-NSSAI: the AMF retains the result of the NSSAA; for `deletes`, it forgets it. -/
def nssaaOutcome := "authentication result for the UE and the S-NSSAI"
def retains (item : String) : Act := { verb := "retains", name := item }
/-- The network initiates a procedure at a later time. -/
def laterInitiates (procedure : String) : Act := { verb := "initiates again later", name := procedure }
def completesAsFailure : Act := { verb := "considers as completed as a failure", name := nssaaProcedure }

/-! ### Deeds: faulty messages -/

/-- The network tries to treat the message; reacts in a way of its own; the node performs the reaction that the procedures foresee. -/
def triesToTreat : Act := { verb := "tries to treat the message" }
def reactsItsWay : Act := { verb := "reacts in an implementation dependent way" }
def reactsAsForeseen : Act := { verb := "performs the reaction that the procedures foresee" }
/-- The node applies the error handling of this clause to the message. -/
def appliesHandling (clause : String) : Act := { verb := "applies to the message the error handling of clause", name := clause }
/-- The node treats an IE as not present in the message, or in the Type 6 IE container. -/
def treatsAsAbsent (fault : String) : Act := { verb := "treats as not present", name := fault }
/-- What a node ignores in a message, for `ignores`; how it handles an IE that is repeated. -/
def ieOf (fault : String) : String := "the content of " ++ fault
def laterRepetitions := "the repetitions of the IE after the first"
def excessRepetitions := "the repetitions of the IE beyond the limit"
def handlesOnly (what : String) : Act := { verb := "handles only", name := what }
def firstOccurrence := "the contents of the IE that appears first"
def specifiedRepetitions := "the contents of the specified repeated IEs"
def upToLimit := "the contents of the IEs that appear first, up to the limit"
/-- The AMF diagnoses more in the EPS NAS message container of a REGISTRATION REQUEST than its presence and its length. -/
def diagnosesContainer : Act := { verb := "performs a semantical or syntactical diagnosis other than presence and length on the EPS NAS message container" }

/-! What is said is read back as it was said. -/

example : ∀ a ∈ [sends .non (ueRequest true [.gpp, .non] 7 gutiExample), enters plmnSearch, (enters noSupi).over .gpp, releases.of (session 5), registered .non, isToDeregister steering], ∀ s ∈ Saying.all,
    Act.read a.verb (a.payload s) = some (s, a) := by decide +kernel

/-! ## NAS transport (24.501 5.4.5, 8.2.10, 8.2.11)

How to write what the UE and the AMF do in the NAS transport procedures.

* **The messages.** `ulTransportOf kind payload ies` and `dlTransportOf kind payload ies` write an UL or DL NAS TRANSPORT whose Payload container type has the value `kind` (`payloadTypes`), with the optional IEs `ies` as octets, such as `[0x12, 5]` for the PDU session ID 5, `[0x81]` for the request type "initial request", `[0x58, 22]` for the 5GMM cause #22. What the messages contain needs no fact: the payload container type, the IEs present, the request type, the 5GMM cause, the 5GSM message inside, the SOR and UE parameters update headers.
* **The causes.** At the UE: `isToTransport kind`, upper layers or the procedures ask to send a payload of this kind; the indication `transportNotTransmitted` (with the fact `taiChanged` when the current TAI changed) and `macAsked`; the barring indications that exist. At the AMF: the UL NAS TRANSPORT received, and `isGivenForUe origin kind`, a payload to transport to the UE (5.4.5.3.1). The AMF says `sendsBack reason` before the DL NAS TRANSPORT that brings back a payload not forwarded: the reason is the case of 5.4.5.3.1, `backE` and so on.
* **The facts.** A fact about one PDU session is said with `.of (session n)`: it counts for the messages whose PDU session ID IE is `n`. The AMF holds a PDU session routing context (`routingContext`), that indicates an emergency PDU session (`emergencyRouting`); `stores routingContextItem` and `stores emergencyItem`, with `.of`, make them true. The facts below that the text uses as conditions are unknown until said.
* **The deeds.** What goes in a message sent needs no deed: the reading tells what each UL or DL NAS TRANSPORT sent has. What is sent towards the SMF or another node, what is passed to the 5GSM sublayer or upper layers, what is stored or replaced, is said with `does` and `omits`. -/

/-! ### Messages -/

/-- The payload container types (9.11.3.40). -/
def n1SmInformation := "N1 SM information"
def smsPayload := "SMS"
def lppContainer := "LTE Positioning Protocol (LPP) message container"
def sorContainer := "SOR transparent container"
def policyContainer := "UE policy container"
def upuContainer := "UE parameters update transparent container"
def lcsContainer := "Location services message container"
def ciotContainer := "CIoT user data container"
def slaaContainer := "Service-level-AA container"
def eventNotification := "Event notification"
def uppCmiContainer := "UPP-CMI container"
def slppContainer := "SLPP message container"
def multiplePayloads := "Multiple payloads"
def payloadTypes : List (Nat × String) :=
  [(1, n1SmInformation), (2, smsPayload), (3, lppContainer), (4, sorContainer), (5, policyContainer), (6, upuContainer), (7, lcsContainer), (8, ciotContainer), (9, slaaContainer), (10, eventNotification), (11, uppCmiContainer), (12, slppContainer), (15, multiplePayloads)]
/-- The request types (9.11.3.47). -/
def initialRequest := "initial request"
def existingSession := "existing PDU session"
def initialEmergency := "initial emergency request"
def existingEmergency := "existing emergency PDU session"
def modificationRequest := "modification request"
def maRequest := "MA PDU request"
def requestTypes : List (Nat × String) := [(1, initialRequest), (2, existingSession), (3, initialEmergency), (4, existingEmergency), (5, modificationRequest), (6, maRequest)]
/-- The optional IEs of the UL and DL NAS TRANSPORT, by IEI; a half-octet IEI is given with its low half 0. `mappedSliceIe`: the S-NSSAI IE holds a mapped S-NSSAI. -/
def sessionIdIe := "PDU session ID"
def oldSessionIdIe := "Old PDU session ID"
def requestTypeIe := "Request type"
def sliceIe := "S-NSSAI"
def mappedSliceIe := "mapped S-NSSAI in the S-NSSAI"
def dnnIe := "DNN"
def additionalInfoIe := "Additional information"
def maInfoIe := "MA PDU session information"
def raiIe := "Release assistance indication"
def napsIe := "Non-3GPP access path switching indication"
def alternativeIe := "Alternative S-NSSAI"
def payloadInfoIe := "Payload container information"
def mmCauseIe := "5GMM cause"
def backOffIe := "Back-off timer value"
def lowerBoundIe := "Lower bound timer value"
def ulIes : List (Nat × String) := [(0x12, sessionIdIe), (0x59, oldSessionIdIe), (0x80, requestTypeIe), (0x22, sliceIe), (0x25, dnnIe), (0x24, additionalInfoIe), (0xa0, maInfoIe), (0xf0, raiIe), (0x4e, napsIe), (0x5a, alternativeIe), (0x90, payloadInfoIe)]
def dlIes : List (Nat × String) := [(0x12, sessionIdIe), (0x24, additionalInfoIe), (0x58, mmCauseIe), (0x37, backOffIe), (0x3a, lowerBoundIe)]

/-- An UL or DL NAS TRANSPORT with a payload container of the type of value `kind`. -/
def ulTransportOf (kind : Nat) (payload : Message) (ies : Octets := []) : Message := otherMessage 0x67 (kind.toUInt8 :: octets 2 payload.length ++ payload ++ ies)
def dlTransportOf (kind : Nat) (payload : Message) (ies : Octets := []) : Message := otherMessage 0x68 (kind.toUInt8 :: octets 2 payload.length ++ payload ++ ies)

/-! ### Causes -/

/-- The UE is to send a payload of this kind: upper layers ask for it, or a procedure does. -/
def isToTransport (kind : String) : Act := { verb := "is to send in the UE-initiated NAS transport", name := kind }
/-- The UL NAS TRANSPORT could not be transmitted. -/
def transportNotTransmitted := indication "transmission failure of the UL NAS TRANSPORT"
/-- Lower layers ask the UE to calculate a NAS MAC. -/
def macAsked := indication "NAS MAC calculation"
/-- The AMF has a payload to transport to the UE, from this origin, of this kind: a case of 5.4.5.3.1 that is not a payload sent back. -/
def isGivenForUe (origin : String) : Act := { verb := "is given a payload to transport to the UE", name := origin }
def fromSmf := "5GSM message from an SMF"
def fromSmsf := "SMS payload from an SMSF"
def lppFromLmf := "LPP message payload from an LMF"
def slppFromLmf := "SLPP message payload from an LMF"
def sorFromUdm := "steering of roaming information from the UDM"
def policyFromPcf := "UE policy container from the PCF"
def upuFromUdm := "UE parameters update data from the UDM"
def lcsFromApplication := "Location services message payload from a location services application"
def lcsFromLmf := "Location services message payload from an LMF"
def ciotFromSmf := "user data container payload from an SMF"
def uuaaFromUasNf := "UUAA payload from the UAS-NF"
def eventForUpperLayers := "event notification indicator for upper layers"
def uppCmiFromLmf := "UPP-CMI container from an LMF"
def multipleForUe := "payloads of several of these kinds"
def dlOrigins : List String := [fromSmf, fromSmsf, lppFromLmf, slppFromLmf, sorFromUdm, policyFromPcf, upuFromUdm, lcsFromApplication, lcsFromLmf, ciotFromSmf, uuaaFromUasNf, eventForUpperLayers, uppCmiFromLmf, multipleForUe]

/-! ### Facts

What the message received or sent has, read from it. -/
def payloadIs (kind : String) : Act := { verb := "payload container type of the NAS transport message is", value := kind }
def hasIe (ie : String) : Act := { verb := "NAS transport message has the IE", name := ie }
def requestIs (kind : String) : Act := { verb := "request type of the UL NAS TRANSPORT is", value := kind }
def dlCauseIs (n : Nat) : Act := { verb := "5GMM cause of the DL NAS TRANSPORT is", value := "#" ++ toString n }
/-- A 5GMM cause that bullet g) of 5.4.5.3.3 does not list; that bullet l) does not list. -/
def otherSmCause := fact "given a 5GMM cause that 5.4.5.3.3 g) does not list"
def otherCiotCause := fact "given a 5GMM cause that 5.4.5.3.3 l) does not list"
/-- The 5GSM message in the payload, by its name. -/
def carriesSm (name : String) : Act := { verb := "payload container holds the 5GSM message", value := name }
/-- The DDX field of the Release assistance indication IE: 1, nothing more is expected; 2, a single downlink transmission only. -/
def raiDdxIs (n : Nat) : Act := { verb := "Release assistance indication has the DDX value", value := toString n }
def pruRelated := fact "one whose Payload container information has the PRU bit set"
/-- The SOR header of a DL payload: acknowledgement requested; list type "PLMN ID and access technology list", or "secured packet"; a list is provided. -/
def sorAckAsked := fact "asked for an acknowledgement in the SOR header"
def sorPlmnList := fact "given the list type PLMN ID and access technology list"
def sorListGiven := fact "given a list of preferred PLMN/access technology combinations"
/-- The UE parameters update header of a DL payload: ACK bit set; REG bit set. -/
def upuAckAsked := fact "asked for an acknowledgement in the UE parameters update header"
def upuRegAsked := fact "asked for re-registration in the UE parameters update header"
/-- The case of 5.4.5.3.1 of the payload that the AMF transports: the origin of `isGivenForUe`, or the reason of `sendsBack`. -/
def dlCaseIs (what : String) : Act := { verb := "network-initiated NAS transport is for", value := what }
/-- The kind of payload that the UE is to send. -/
def toCarry (kind : String) : Act := { verb := "payload to send is of the kind", value := kind }
/-- The access attempt is barred for the NAS transport: barring applies to its access category. -/
def transportBarredHere := fact "barred for the access category of the NAS transport"
/-- What frees a UL NAS TRANSPORT that is still to be sent. -/
def freedBy (what : String) : Act := { verb := "UL NAS TRANSPORT still to send is freed by", value := what }
def freedByUpdate := "a successful registration procedure for mobility and periodic registration update"
def freedByT3447 := "the expiry or the stop of T3447"
def freedByT3346 := "the expiry of T3346"
def freedByBarring := "the alleviation of the barring"

/-! What is known at the AMF. With `.of (session n)` when it is about one PDU session. -/
def routingContext := fact "a PDU session with a PDU session routing context in the AMF"
def emergencyRouting := fact "a PDU session whose routing context indicates an emergency PDU session"
/-- Read from those: the old PDU session ID has a routing context; another PDU session ID of the UE has one that indicates an emergency PDU session. -/
def oldRouting := fact "one whose old PDU session ID has a PDU session routing context"
def otherEmergencyRouting := fact "one with an emergency PDU session routing context for another PDU session ID"
def sliceAllowedForAccess := fact "a PDU session whose S-NSSAI is allowed for the target access type"
def smfSelected := fact "one for which the SMF selection is successful"
def smfIdRetrieved := fact "one for which an SMF ID with the PLMN identity of the HPLMN or current PLMN is retrieved"
def emergencySmfIdRetrieved := fact "one for which an SMF ID of emergency services with the PLMN identity of the current PLMN is retrieved"
def subscribedSmfId := fact "one whose subscription context has an SMF ID for the PDU session ID or the DNN with the PLMN identity of the HPLMN, the current PLMN or the current SNPN"
/-- The SMF told the AMF to reuse it, or that it is to be reallocated; the AMF received no reallocation requested indication when neither holds. -/
def reuseRequested := fact "told by the SMF that it is to be reused"
def reallocationRequested := fact "told by the SMF that it is to be reallocated"
def hasPartiallyAllowed := fact "one with a partially allowed NSSAI"
def oneAllowedSlice := fact "one whose allowed NSSAI has one S-NSSAI"
def severalDefaultsAllowed := fact "one whose subscription has several default S-NSSAIs in the allowed NSSAI"
def oneDefaultAllowed := fact "one whose subscription has a single default S-NSSAI in the allowed NSSAI"
def nsAosProvided := fact "one to which the AMF provided an NS-AoS"
def insideNsAos := fact "inside the NS-AoS of the S-NSSAI"
def choosesAllowed := fact "one for whom the AMF chooses the S-NSSAI in the allowed NSSAI"
def inSliceTas := fact "in a TA where the S-NSSAI of the partially allowed NSSAI is allowed"
def sliceToReplace := fact "one whose S-NSSAI or mapped S-NSSAI is to be replaced"
def replacedSliceAvailable := fact "one whose S-NSSAI to be replaced is available"
def defaultDnnSubscribed := fact "one whose subscription has the default DNN for the S-NSSAI"
def onboardingSmf := fact "one for which the onboarding configuration data has a configured SMF"
def onboardingSlice := fact "one for which the onboarding configuration data has the S-NSSAI for onboarding"
def onboardingDnn := fact "one for which the onboarding configuration data has the DNN for onboarding"
def ladnDnnSelected := fact "one whose DNN selected by the network is a LADN DNN"
def ladnDnnRequested := fact "one whose requested DNN is a LADN DNN"
def dnnChanged := fact "one whose DNN selected by the network differs from the DNN determined by the AMF"
def mappedAvailable := fact "one with a mapped S-NSSAI available"
def alternativeAvailable := fact "one with an alternative S-NSSAI of the S-NSSAI to be replaced"
def emergencySliceConfigured := fact "one whose emergency configuration data has an S-NSSAI"
def emergencyDnnConfigured := fact "one whose emergency configuration data has an emergency DNN"
def dnnCongested := fact "one under DNN based congestion control for its DNN"
def sliceDnnCongested := fact "one under S-NSSAI and DNN based congestion control for its S-NSSAI and DNN"
def sliceCongested := fact "one under S-NSSAI only based congestion control for its S-NSSAI"
def maxSessionsReached := fact "one for whom the PLMN maximum number of PDU sessions is reached"
def prefersUserPlaneCiot := fact "one that indicated preference for user plane CIoT 5GS optimization"
def userPlaneCiotAccepted := fact "one whose use of user plane CIoT 5GS optimization was accepted"
def userPlaneAtMaximum := fact "one with user-plane resources for its maximum number of PDU sessions"
def underNsAos := fact "one whose S-NSSAI is subject to NS-AoS"
def nssaaUnderWay := fact "one whose S-NSSAI is in an NSSAA by the AMF"
def keepsByPolicy := fact "one whose 5GSM message the AMF decides by local policy not to forward"
def forUas := fact "one whose determined DNN or S-NSSAI is for UAS services"
def uasMarked := fact "marked as not allowed to request UAS services"
def pagedConnection := fact "one whose current NAS signalling connection was triggered by paging"
def terminatingSent := fact "one to which mobile terminated signalling was sent since the connection was established"
def userPlaneSince := fact "one with user-plane resources established since the connection was established"
def sliceRefused := fact "one whose S-NSSAI IE has an S-NSSAI not allowed by the network"
def sliceRefusedOnBoth := fact "one whose S-NSSAI IE has an S-NSSAI allowed on neither access"
def awaitsUpdateWithEmergency := fact "one from whom the AMF awaits a mobility registration updating while an emergency PDU session exists"
def movesToNon3gpp := fact "transferring a PDU session from 3GPP access to non-3GPP access"
def controlPlaneOnly := fact "a PDU session with the control plane only indication"
def forwardFailed := fact "one whose payload the AMF failed to forward"
def noPcf := fact "one whose UE policy container cannot be forwarded to a PCF"
/-- Registered via a non-satellite NG-RAN cell of a PLMN with selected satellite features, not allowed to operate at the present UE location, having indicated NonSATLSP supported. -/
def lspNotAllowedHere := fact "registered via a non-satellite NG-RAN cell with satellite features not allowed at its location"
def caaIdInContainer := fact "one whose Service-level-AA container has a CAA-level UAV ID"
def deviceIdInContainer := fact "one whose Service-level-AA container has a Service-level device ID"
def caaIdInContext := fact "one with a CAA-level UAV ID in its 5GMM context"
def dnnUnsupported := fact "one whose DNN is not supported in the slice of the S-NSSAI used"
def dnnUnsubscribed := fact "one whose DNN and the wildcard DNN are not subscribed for the S-NSSAI used"
def nssaaRefused := fact "one whose NSSAA failed or was revoked, or that the AMF rejects during NSSAA"
def sliceFull := fact "one whose network slice has the maximum number of UEs"
def notAuthorizedForUpp := fact "one not authorized for user plane positioning"
def supportsEventNotification := fact "one that set the EventNotification bit in its last REGISTRATION REQUEST"
def uuaaTypeGiven := fact "one whose UUAA payload comes with a payload type"
def skipAllowed := fact "one whose 5GSM message has the N1 SM delivery skip allowed indication"
def smsAllowedInContext := fact "one whose 5GMM context allows SMS over NAS"
def deliveryFailed (x : Access) : Act := (fact "one to whom the delivery of the DL NAS TRANSPORT failed").over x
def accessChoiceNeeded := fact "one for whom the access type of the SMS is to be selected"

/-! What is known at the UE. -/
def hasForTransport (item : String) : Act := { verb := "has to give in the UL NAS TRANSPORT", name := item }
def supportsNaps := fact "supporting non-3GPP access path switching for the PDU session"
def amfSupportsNaps := fact "told that the AMF supports non-3GPP access path switching"
def prefersSmsOver (x : Access) : Act := (fact "preferring to send SMS over NAS").over x
def smsAvailableOver (x : Access) : Act := (fact "able to deliver SMS over NAS").over x
def supportsLocalizedSnpn := fact "supporting access to an SNPN for localized services"
def supportsUpuProtection := fact "supporting UE parameters update header protection"
def outsideLadnArea := fact "one whose PDU session for LADN is outside the LADN service area"
def forPru := fact "sending a location services message related to PRU"
def establishing := fact "establishing the PDU session of the PDU session ID"
def hasEmergencySession := fact "having an emergency PDU session"
def hasRoutingInfo := fact "holding routing information for the location services message"
def afterReactivation := fact "sending the PDU SESSION ESTABLISHMENT REQUEST after #39 reactivation requested"
def canGiveAlternative := fact "able to provide an alternative S-NSSAI"
def updatePendingForSlicing := fact "one whose mobility registration update is pending for new network slicing information"
def forSmsOnCategory6 := fact "one whose access attempt is of category 6 for a mobile originated SMS"
def inPartiallyAllowedSlice := fact "sending a 5GSM message of an S-NSSAI of the partially allowed NSSAI"
def outsideTasOfSlice := fact "in a TAI outside the TAs where the S-NSSAI is allowed"
def checksPass (what : String) : Act := { verb := "passes the integrity check and the counter check", name := what }
def sorHas (what : String) : Act := { verb := "SOR transparent container has", name := what }
/-- What the SOR transparent container can have for the ME to replace.
Differs: FiveG.NetworkSelection.sorSnpnSi, the same name in the network selection, which NAS does not import -/
def sorSnpnSi := "SOR-SNPN-SI"
/-- The same for localized services.
Differs: FiveG.NetworkSelection.sorSnpnSiLs, the same name in the network selection, which NAS does not import -/
def sorSnpnSiLs := "SOR-SNPN-SI-LS"
def plainCmciToStore := "SOR-CMCI in plain text with the indicator to store it in the ME"
def uiccReceived := fact "told by the UICC that the secured packet was received"
def upuHas (kind : String) : Act := { verb := "UE parameters update list has a data set of type", value := kind }
def routingIndicatorData := "Routing indicator update data"
def defaultNssaiData := "Default configured NSSAI update data"
def disasterData := "Disaster roaming information update data"
def meRoutingData := "ME routing indicator update data"
def protectedHeaderData := "protected UE parameters update header information"
def refreshReceived := fact "given a REFRESH command by the UICC"
def usedOldDefault := fact "one that built its requested NSSAI from the old default configured NSSAI, having no configured NSSAI"
def allowedOutsideNewDefault := fact "one whose allowed NSSAI has S-NSSAIs outside the new default configured NSSAI"
def emergencyOverNon3gpp := fact "in emergency services over non-3GPP access"
def fromSatelliteCombination := fact "served by a PLMN/access technology combination with specific satellite features"
def providedDnn := fact "one that provided a DNN when establishing the PDU session"
def providedSlice := fact "one that provided an S-NSSAI when establishing the PDU session"

/-! ### Deeds -/

/-- What an UL or DL NAS TRANSPORT sent has: the payload container type, an IE, the request type, the 5GMM cause. -/
def ulCarries (kind : String) : Act := { verb := "comes to send an UL NAS TRANSPORT with the payload container type", value := kind }
def dlCarries (kind : String) : Act := { verb := "comes to send a DL NAS TRANSPORT with the payload container type", value := kind }
def ulIncludes (ie : String) : Act := { verb := "comes to send an UL NAS TRANSPORT with the IE", name := ie }
def dlIncludes (ie : String) : Act := { verb := "comes to send a DL NAS TRANSPORT with the IE", name := ie }
def ulRequests (kind : String) : Act := { verb := "comes to send an UL NAS TRANSPORT with the request type", value := kind }
def dlCause (n : Nat) : Act := { verb := "comes to send a DL NAS TRANSPORT with the 5GMM cause", value := "#" ++ toString n }
/-- The UE sends an UL NAS TRANSPORT; the AMF sends a DL NAS TRANSPORT. Over an access with `.over`. -/
def ulSent : Act := { verb := "comes to send an UL NAS TRANSPORT" }
def dlSent : Act := { verb := "comes to send a DL NAS TRANSPORT" }
/-- What the payload or an IE of the message sent holds. -/
def ulHolds (what : String) : Act := { verb := "comes to send an UL NAS TRANSPORT that holds", name := what }
def dlHolds (what : String) : Act := { verb := "comes to send a DL NAS TRANSPORT that holds", name := what }
def smInPayload := "the 5GSM message in the payload container"
def itsSessionId := "the PDU session ID of the 5GSM message in the PDU session ID IE"
def sorAcknowledgement := "an acknowledgement in the SOR header"
def mssiBit := "ME support of SOR-CMCI indicator set"
def mssnpnsiBit := "ME support of SOR-SNPN-SI indicator set"
def mssnpnsilsBit := "ME support of SOR-SNPN-SI-LS indicator set"
def upuAcknowledgement := "an acknowledgement in the UE parameters update header"
def uhpBit := "UHP bit set"
def pruBit := "PRU bit set in the Payload container information"
def napsBit := "NAPS bit set to non-3GPP access path switching supported"
/-- What the payload of the message sent is, beside a 5GSM message or an acknowledgement: for the UE, what it sends; for the AMF, what it received for the UE. -/
def smsContent := "the SMS payload"
def lppContent := "the LPP message payload"
def slppContent := "the SLPP message payload"
def policyContent := "the contents that annex D gives"
def lcsContent := "the LCS message payload"
def ciotContent := "the user data container"
def slaaContent := "the Service-level-AA container"
def uppCmiContent := "the UPP-CMI container"
def receivedPayload := "the payload received for the UE"
def lmfRouting := "the LCS correlation identifier or routing information of the LMF in the Additional information IE"
def slaaPayload := "the service-level-AA payload set to the UUAA payload"
def slaaPayloadType := "the service-level-AA payload type set to the payload type received"
def eventIndicator := "the event notification indicator"
/-- The values that the UE gives to the PDU session information it includes. -/
def oldValue := "the old PDU session ID set to the PDU session ID of the PDU session to be released"
def alternativeValue := "the alternative S-NSSAI, with the S-NSSAI to be replaced in the S-NSSAI IE"
def sliceValue := "the S-NSSAI of the allowed NSSAI chosen for the PDU session, with its mapped S-NSSAI"
def dnnValue := "the DNN of the PDU session"
def requestValue := "the request type of the PDU session"
def maValue := "the MA PDU session information of the PDU session"
def returnedPayload := "the payload received and not forwarded"

/-- The AMF sends this towards the SMF of the PDU session routing context. -/
def sendsTowardsSmf (item : String) : Act := { verb := "sends towards the SMF of the PDU session routing context", name := item }
/-- What goes with it: the 5GSM message, the IEs received, given with their names (`sessionIdIe` and so on, `asAlternative`), and the following. -/
def smItem := "5GSM message"
def mappedItem := "mapped S-NSSAI"
def requestItem := "request type"
def oldSessionItem := "old PDU session ID"
def napsItem := "non-3GPP access path switching indication"
def ladnPresenceItem := "UE presence in LADN service area"
def onboardingItem := "onboarding indication"
def networkDnnItem := "DNN selected by the network"
def cpCiotItem := "Control Plane CIoT 5GS Optimisation indication or Control Plane Only indicator"
def dnnExemption := "exemptionInd for DNN based congestion"
def sliceDnnExemption := "exemptionInd for S-NSSAI and DNN based congestion"
def sliceExemption := "exemptionInd for S-NSSAI only based congestion"
/-- The AMF sends this to another node: the content of the Payload container IE, the Payload container type, the content of the Payload container information IE. -/
def sendsToNode (node item : String) : Act := { verb := "sends to a node", name := node, value := item }
def udm := "UDM"
def pcf := "PCF"
def selectedLmf := "a selected LMF"
def uasNf := "UAS-NF of the CAA-level UAV ID"
/-- The LMF of the routing information, or a selected LMF. -/
def eitherLmf := "the LMF of the routing information or a selected LMF"
def contentItem := "content of the Payload container IE"
def typeItem := "Payload container type"
def infoItem := "content of the Payload container information IE"
/-- How the AMF chooses the S-NSSAI and the DNN of a new PDU session. -/
def usesAsSlice (which : String) : Act := { verb := "uses as the S-NSSAI", value := which }
def sliceOfAllowed := "the S-NSSAI in the allowed NSSAI"
def sliceOfDefault := "the S-NSSAI in the allowed NSSAI that matches the default S-NSSAI"
def sliceByPolicy := "an S-NSSAI of the allowed NSSAI chosen by operator policy"
def sliceOfEither := "an S-NSSAI of the partially allowed NSSAI or the allowed NSSAI chosen by operator policy"
def sliceOfPartial := "the S-NSSAI in the partially allowed NSSAI"
def sliceReplaced := "the S-NSSAI to be replaced"
def sliceForOnboarding := "the S-NSSAI used for onboarding services in SNPN"
def usesAsDnn (which : String) : Act := { verb := "uses as the DNN", value := which }
def dnnRequested := "the DNN requested by the UE"
def dnnDefault := "the default DNN"
def dnnLocal := "a locally configured DNN"
def dnnForOnboarding := "the DNN used for onboarding services in SNPN"
def dnnForEmergency := "the emergency DNN of the emergency configuration data"
def smfSelection := "SMF selection"
def configuredSmf := "selection of the configured SMF for onboarding services in SNPN"
def onboardingPolicyChoice := "use of the S-NSSAI and DNN for onboarding, or selection of the configured SMF, by local policy"
def emergencySmf := "derivation of the SMF from the emergency DNN, or use of the configured SMF"
def alternativeRetrieval := "retrieval of an alternative S-NSSAI"
def ladnPresence := "determination of the UE presence in LADN service area"
def receivedSliceDnn := "the S-NSSAI or the DNN received"
def localRelease := "local release of the PDU session"
def smfLocalRelease := "request to the SMF of a local release of the PDU session"
/-- The AMF goes on as 5.4.5.2.3 says for a PDU session without routing context. -/
def asWithoutContext := "handling of 5.4.5.2.3 for the PDU session ID"
/-- In NB-N1 mode, with user-plane resources for the maximum number of PDU sessions: the AMF either sends back the message as in case h1), or goes on with the establishment and gives the SMF the Control Plane CIoT 5GS Optimisation indication or the Control Plane Only indicator. -/
def backOrOn : Act := { verb := "either sends back the message as in case h1) or goes on with the establishment with the control plane indication to the SMF" }
def entriesDecoding := "decoding of the payload container entries"
def entriesHandling := "handling of each payload container entry as a single payload"
def entriesFilling := "filling of each payload container entry as for a single payload"
/-- The PDU session routing context, with `.of` its PDU session ID; the indication in it of an emergency PDU session. -/
def routingContextItem := "PDU session routing context"
def emergencyItem := "emergency PDU session indication of the PDU session routing context"
def setsSmfId (which : String) : Act := { verb := "sets the SMF ID of the PDU session routing context to", value := which }
def subscriptionSmfId := "the SMF ID of the DNN in the subscription context"
def retrievedSmfId := "the retrieved SMF ID"
def selectedSmfId := "the SMF ID of the selected SMF"
def oldSmfId := "the SMF ID of the context of the old PDU session ID"
def otherEmergencySmfId := "the SMF ID of the context of the other PDU session ID"
/-- The AMF sends back to the UE a payload that it did not forward, for the reason of a case of 5.4.5.3.1. -/
def sendsBack (reason : String) : Act := { verb := "sends back to the UE the payload not forwarded for the case", value := reason }
def backE := "e) routing failure"
def backF := "f) congestion control"
def backH := "h) maximum number of PDU sessions"
def backH1 := "h1) maximum number of PDU sessions with user-plane resources"
def backH2 := "h2) network slice-specific authentication and authorization"
def backH3 := "h3) MA PDU session for LADN DNN"
def backH4 := "h4) maximum number of UEs for the slice"
def backH5 := "h5) UAS services not allowed"
def backH6 := "h6) outside the NS-AoS"
def backI := "i) service area restrictions"
def backI1 := "i1) PLMN not allowed at the UE location"
def backL1 := "l1) routing failure of CIoT user data"
def backL2 := "l2) congestion control of CIoT user data"
def backM3 := "m3) user plane positioning not authorized"
def returnReasons : List String := [backE, backF, backH, backH1, backH2, backH3, backH4, backH5, backH6, backI, backI1, backL1, backL2, backM3]
/-- Read from `sendsBack`: the payload is sent back for one of these reasons. -/
def sendsBackFor (reasons : List String) : Act := { verb := "sends back to the UE the payload not forwarded for one of the cases", name := reasons.foldl (fun s r => s ++ r ++ "; ") "" }
def transportProcedure := "NAS transport"
/-- Read from the DL NAS TRANSPORT sent: its 5GMM cause is one of these. -/
def dlCauseAmong (l : List Nat) : Act := { verb := "comes to send a DL NAS TRANSPORT with one of the 5GMM causes", name := l.foldl (fun s n => s ++ "#" ++ toString n ++ " ") "" }

/-- What the UE does with a payload received. -/
def handsTo5gsm : Act := { verb := "has the 5GSM message and the PDU session ID handled in the 5GSM procedures" }
def passesTo (entity item : String) : Act := { verb := "forwards to an entity of the UE", name := entity, value := item }
def smsStack := "SMS stack entity"
def locationServices := "upper layer location services application"
def uppApplication := "upper layer location services application for user plane positioning"
def smSublayer := "5GSM sublayer"
def upperLayers := "upper layers"
def routingItem := "routing information of the Additional information IE"
def indicatorsItem := "event notification indicators received"
def policyDelivery : Act := { verb := "has the UE policy container handled in the UE policy delivery procedures" }
/-- The UE passes to the 5GSM sublayer, or the upper layers, that the payload was not forwarded, with the payload, for this reason. -/
def notForwarded (reason : String) : Act := { verb := "passes on that the payload was not forwarded", value := reason }
def dnnCongestion := "DNN based congestion control"
def maxSessions := "maximum number of PDU sessions of the PLMN"
def sliceDnnCongestion := "S-NSSAI and DNN based congestion control"
def sliceCongestion := "S-NSSAI only based congestion control"
def locationRefusal := "PLMN not allowed to operate at the present UE location"
def routingFailure := "routing failure"
def dnnRefusal := "DNN not supported or not subscribed in a slice"
def userPlaneShortage := "insufficient user-plane resources"
def uasRefusal := "UAS services not allowed"
def unexpectedCause := "unexpected cause"
def ciotCongestion := "DNN based congestion control of CIoT user data"
def ciotSliceDnnCongestion := "S-NSSAI and DNN based congestion control of CIoT user data"
def ciotSliceCongestion := "S-NSSAI only based congestion control of CIoT user data"
def ciotRoutingFailure := "routing failure of the user data container"
def ciotUnexpected := "unexpected cause for CIoT user data"
def uppRefusal := "user plane positioning not authorized"
/-- The UE passes on the time of the Back-off timer value IE; the PDU session ID of the DL NAS TRANSPORT. -/
def passesBackOff : Act := { verb := "passes on the time value of the Back-off timer value IE" }
def passesSessionId : Act := { verb := "passes on the PDU session ID of the DL NAS TRANSPORT" }
def backOffValue := "Back-off timer value IE"
/-- The UE sends no UL NAS TRANSPORT for any type of payload. -/
def sendsNoTransport : Act := { verb := "sends no UL NAS TRANSPORT for any payload of 5.4.5.2.1" }
/-- Steering of roaming and UE parameters update in the ME. -/
def operatorPlmnList := "highest priority entries of the Operator Controlled PLMN Selector with Access Technology list"
def replaces (what : String) : Act := { verb := "replaces in the ME", name := what }
def actsAsSimDownload : Act := { verb := "behaves as if an SMS of SIM data download were received with the secured packet" }
def storesOrDeletesCmci : Act := { verb := "stores or deletes the SOR-CMCI in the non-volatile memory of the ME" }
def annexC := "behaviour of 23.122 annex C"
def discardsPayload : Act := { verb := "discards the content of the payload container" }
def headerFrom (source : String) : Act := { verb := "uses the header information of", value := source }
def protectedSet := "the protected UE parameters update header information data set"
def plainHeader := "the UE parameters update header"
/-- What the UE parameters update data can replace in the ME.
Differs: FiveG.NetworkSelection.defaultNssai, the same name in the network selection, which NAS does not import -/
def defaultNssai := "default configured NSSAI"
def meRoutingIndicator := "routing indicator of the selected entry of the list of subscriber data"
/-- The three indications of disaster roaming that the UE parameters update data can replace.
Differs: FiveG.NetworkSelection.disasterEnabledItem, the same indication in the network selection, which NAS does not import -/
def disasterEnabled := "indication of whether disaster roaming is enabled in the UE"
def disasterListsApplicability := "indication of applicability of the lists of PLMNs to be used in disaster condition provided by a VPLMN"
def disasterEnabledInEps := "indication of whether disaster roaming is enabled in EPS in the UE"
/-- After an emergency service, once in 5GMM-IDLE mode: the UE waits for these before it acts. -/
def waitsFor (what : String) : Act := { verb := "waits for", value := what }
def emergencyEnd := "the end of the emergency services over the access"
def idleEntry := "the entry in 5GMM-IDLE mode"
def otherDeregistration := "the end of the de-registration over the other access"
def deregistrationProcedure := "de-registration procedure"
/-- The UE enters 5GMM-IDLE mode over this access; over 3GPP access, it may instead enter 5GMM-CONNECTED mode with RRC inactive indication. -/
def entersIdleOver (x : Access) : Act := { verb := "enters 5GMM-IDLE mode", access := some x }
def goesIdleOrInactive : Act := { verb := "enters 5GMM-IDLE mode or 5GMM-CONNECTED mode with RRC inactive indication over 3GPP access" }
def releasesConnectionLocally : Act := { verb := "releases locally the N1 NAS signalling connection" }
/-- The timer of a PDU session establishment that the UE stops, with the DNN, S-NSSAI or both it is associated with. -/
def stopsFor (timer association : String) : Act := { verb := "stops the timer associated with", name := timer, value := association }
def theDnn := "the DNN"
def noDnn := "no DNN"
def theSlice := "the S-NSSAI"
def noSlice := "no S-NSSAI"
def dnnAndSlice (d s : String) : String := "[" ++ d ++ ", " ++ s ++ "]"
/-- The UE calculates a NAS MAC; gives it with the five least significant bits of the uplink NAS COUNT to lower layers. -/
def macCalculation := "calculation of a NAS MAC"
def givesMacDown : Act := { verb := "provides lower layers with the NAS MAC and 5 bits of the uplink NAS COUNT" }

/-! ## NAS security and unified access control (24.501 4.4, 4.5)

What the rules of NAS security (contexts, NAS COUNT, integrity protection, ciphering, protection of initial messages) and of unified access control (access identities, access categories, checking, exceptions, RRC establishment cause) speak of. Every act below is new: causes, facts and deeds. A cause is what starts a situation, said with `happens`; a fact is known with `holds` or `ceases` and stays until said otherwise; a deed is what the node does, with `does`, or leaves undone, with `omits`. None changes what the acts above mean. -/

/-! ### Causes: contexts -/

/-- Causes of the handling of 5G NAS security contexts. The UE has to delete an ngKSI; it initiates an initial registration procedure; it performs an EPS attach procedure. -/
def ksiToDelete : Act := { verb := "is required to delete an ngKSI" }
def startsInitialRegistration : Act := { verb := "initiates an initial registration procedure" }
def performsEpsAttach : Act := { verb := "performs an EPS attach procedure" }
/-- A successful primary authentication creates a new partial native 5G NAS security context, at the UE or at the AMF. -/
def partialCreated : Act := { verb := "gets a new partial native 5G NAS security context from a successful primary authentication" }
/-- A security mode control procedure takes a 5G NAS security context into use. Say with facts which: `newIsPartial`, `newIsFullNonCurrent`. -/
def takenIntoUseBySmc : Act := { verb := "takes a 5G NAS security context into use through a security mode control procedure" }
/-- The UE and the AMF create a 5G NAS security context with the null integrity protection and null ciphering algorithms. -/
def nullContextCreated : Act := { verb := "creates a 5G NAS security context with the null algorithms" }
/-- A new mapped 5G NAS security context, or one with the null algorithms, is taken into use at an inter-system change from S1 mode to N1 mode. -/
def takenIntoUseFromS1 : Act := { verb := "takes into use a new mapped or null algorithm 5G NAS security context at an inter-system change from S1 mode to N1 mode" }
/-- The UE or the AMF derives a new mapped 5G NAS security context at an inter-system change from S1 mode to N1 mode. -/
def derivesMapped : Act := { verb := "derives a new mapped 5G NAS security context at an inter-system change from S1 mode to N1 mode" }
/-- The UE or the AMF moves from 5GMM-REGISTERED to 5GMM-DEREGISTERED. -/
def registeredToDeregistered : Act := { verb := "moves from 5GMM-REGISTERED to 5GMM-DEREGISTERED" }
/-- After an inter-system change from N1 mode to S1 mode in 5GMM-IDLE mode, the tracking area update or attach procedure is completed with success; an inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode is completed. -/
def idleChangeToS1Done : Act := { verb := "completes the tracking area update or attach procedure after an idle inter-system change from N1 mode to S1 mode" }
def connectedChangeToS1Done : Act := { verb := "completes an inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode" }
/-- The UE performs an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode. -/
def idleChangeFromS1 : Act := { verb := "performs an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode" }
/-- The UE initiates an initial registration procedure, or leaves 5GMM-DEREGISTERED for a state other than 5GMM-NULL; over 3GPP access or non-3GPP access, for a UE that can register over both. -/
def leavesDeregistered : Act := { verb := "initiates an initial registration or leaves 5GMM-DEREGISTERED for a state other than 5GMM-NULL" }
/-- The UE enters 5GMM-DEREGISTERED from a state other than 5GMM-NULL, or aborts the initial registration procedure without having left 5GMM-DEREGISTERED; over one access, for a UE that can register over both. -/
def entersDeregistered : Act := { verb := "enters 5GMM-DEREGISTERED from a state other than 5GMM-NULL or aborts an initial registration without having left it" }
/-- The UE is deregistered from emergency services, for instance before it registers for normal service. -/
def leavesEmergencyServices : Act := { verb := "is deregistered from emergency services" }

/-! ### Facts: contexts -/

/-- Facts of the handling of 5G NAS security contexts. -/
def kausfInvalid := fact "holding an invalid KAUSF"
def dualRegistration := fact "operating in dual-registration mode"
/-- The UE supports multiple records of NAS security context storage for multiple registration (31.102). -/
def multipleRecords := fact "supporting multiple records of NAS security context storage for multiple registration"
/-- The new context is activated for the PLMN and the access of the previously current one; the previously current one is associated with the 5G-GUTI of the other access. -/
def samePlmnAndAccess := fact "activating the new 5G security context for the same PLMN and access"
def tiedToOtherGuti := fact "holding a previously current 5G NAS security context associated with the 5G-GUTI of the other access"
/-- The context that the security mode control procedure takes into use is a partial native one; a non-current full native one. -/
def newIsPartial := fact "taking a partial native 5G NAS security context into use"
def newIsFullNonCurrent := fact "taking a non-current full native 5G NAS security context into use"
/-- What the node holds besides the current 5G NAS security context. -/
def holdsNonCurrent := fact "holding a non-current 5G NAS security context"
def holdsPartial := fact "holding a partial native 5G NAS security context"
def holdsFullNonCurrent := fact "holding a non-current full native 5G NAS security context"
def holdsCurrentMapped := fact "holding a current mapped 5G NAS security context"
def holdsMapped := fact "holding a mapped 5G NAS security context"
/-- Before the change, the current 5G NAS security context was a native one; it is the one that the null algorithms created for emergency services. -/
def hadCurrentNative := fact "one whose previously current 5G NAS security context is native"
def currentIsNullEmergency := fact "using as current the 5G NAS security context created with the null algorithms for emergency services"
/-- The null algorithm context was created in an initial registration for emergency services; in a registration for mobility and periodic registration update of a UE that has an emergency PDU session. -/
def inEmergencyRegistration := fact "creating the context during an initial registration for emergency services"
def inUpdateWithEmergency := fact "creating the context during a mobility or periodic registration update with an emergency PDU session"
/-- The UE can register over a single access only; over both 3GPP access and non-3GPP access. -/
def singleAccessOnly := fact "capable of registration over a single access only"
def bothAccessCapable := fact "capable of registration over both 3GPP access and non-3GPP access"
/-- Last registered, or registered, on the same PLMN over both accesses. -/
def samePlmnOverBoth := fact "registered, or last registered, on the same PLMN over both accesses"
/-- The UE is in 5GMM-DEREGISTERED over both accesses; the state change of the cause leaves it, or puts it, there over both. -/
def deregisteredOverBoth := fact "in 5GMM-DEREGISTERED over both accesses"
def changeOverBoth := fact "changing 5GMM-DEREGISTERED over both accesses at once, or as the last one"

/-! ### Deeds: contexts -/

/-- Items of the handling of 5G NAS security contexts, for `deletes`, `invalidates`, `takesIntoUse`, `keeps`. -/
def ksiKeys := "KAMF or K'AMF, 5G NAS ciphering key and 5G NAS integrity key associated with the ngKSI"
def epsContext := "EPS security context"
def fiveGContext := "5G NAS security context"
def nonCurrentContext := "non-current 5G NAS security context"
def previousCurrent := "previously current 5G NAS security context"
def previousNative := "previously current native 5G NAS security context"
def currentMapped := "current mapped 5G NAS security context"
/-- The 5G NAS security context on the USIM or in the non-volatile memory of the ME; those of record 1 of both accesses. -/
def storedContext := "5G NAS security context on the USIM or in the non-volatile memory"
def storedRecords := "first record, for each access type, of the 5G NAS security contexts kept on the USIM or in non-volatile ME memory"
/-- The UE sets the ngKSI to "no key is available". -/
def setsNoKey : Act := { verb := "sets the ngKSI to the value no key is available" }
/-- The node keeps an item: it does not change or delete it. -/
def keeps (item : String) : Act := { verb := "keeps", name := item }
/-- The UE follows the handling of a security context that a document gives. -/
def followsHandling (ts : String) : Act := { verb := "follows the handling of the security context of", name := ts }
/-- With multiple records: the UE replaces with the new context the previously current one in the first 5G security context of the access; it moves the previously current one to the second and stores the new one in the first. -/
def replacesFirstRecord : Act := { verb := "replaces the first 5G security context of the access with the new 5G security context" }
def shiftsRecords : Act := { verb := "stores the previously current context in the second 5G security context and the new one in the first" }
/-- A context becomes another kind of context: the previously current native one becomes non-current; the non-current full native one becomes current. -/
def makesNonCurrent (context : String) : Act := { verb := "makes non-current", name := context }
def makesCurrent (context : String) : Act := { verb := "makes current", name := context }
def anyMapped := "any mapped 5G NAS security context"
def fullNonCurrent := "non-current full native 5G NAS security context"
/-- The UE updates the USIM and non-volatile ME memory with the current 5G NAS security context; stores the current native 5G NAS security context there, marked valid; those of both accesses, as annex C says, marked valid. -/
def updatesUsim : Act := { verb := "updates the USIM and non-volatile memory with the current 5G NAS security context" }
def storesValid : Act := { verb := "stores on the USIM or in the non-volatile memory the current native 5G NAS security context marked valid" }
def storesBothValid : Act := { verb := "stores as annex C says the current native 5G NAS security contexts of both accesses marked valid" }

/-! ### Causes: changes in 5GMM-CONNECTED mode -/

/-- The AMF prepares the S1 mode to N1 mode NAS transparent container for an inter-system change from S1 to N1 mode in 5GMM-CONNECTED mode, and the UE receives the command for this change. -/
def preparesFromS1 : Act := { verb := "prepares an inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode" }
def toldToLeaveS1 : Act := { verb := "receives the command to perform an inter-system change to N1 mode in 5GMM-CONNECTED mode" }
/-- In 5GMM-CONNECTED mode, the inter-system change from S1 mode to N1 mode fails to complete; the one from N1 mode to S1 mode. -/
def changeFromS1Failed : Act := { verb := "sees the inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode fail" }
def changeToS1Failed : Act := { verb := "sees the inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode fail" }
/-- The target AMF prepares an N1 mode to N1 mode handover; the UE receives a command to perform handover to NG-RAN with an Intra N1 mode NAS transparent container IE. -/
def handoverAtTarget : Act := { verb := "prepares as target AMF an N1 mode to N1 mode handover" }
def toldToHandOver : Act := { verb := "receives a command to perform handover to NG-RAN with an Intra N1 mode NAS transparent container" }
/-- A new 5G NAS security context is taken into use for 3GPP access after a successful inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode or N1 mode to N1 mode handover; then the AMF sends, or the UE receives, the REGISTRATION ACCEPT. Say which change with `byS1Change` or `byHandover`. -/
def newContextFor3gpp : Act := { verb := "takes a new 5G NAS security context into use for 3GPP access after a change in 5GMM-CONNECTED mode" }
def acceptAfterNewContext : Act := { verb := "sends or receives the REGISTRATION ACCEPT after a new 5G NAS security context for 3GPP access" }
/-- The AMF prepares a mapped EPS security context for the target MME at an inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode; the UE receives the command to perform this change. -/
def preparesToS1 : Act := { verb := "prepares an inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode" }
def toldToGoToS1 : Act := { verb := "receives a command to perform an inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode" }

/-! ### Facts: changes in 5GMM-CONNECTED mode -/

/-- What the UE has, as the AMF knows it or as the UE knows it. -/
def emergencyPdn := fact "having a PDN connection for emergency bearer services"
def noEpsContext := fact "without a current EPS security context"
/-- What came in the NAS transparent container: 5G-IA0 and 5G-EA0 as selected algorithms; a NAS MAC that is not verified; no valid NAS COUNT; the indication that a new KAMF is to be derived. -/
def nullInContainer := fact "given 5G-IA0 and 5G-EA0 as selected algorithms in the S1 mode to N1 mode NAS transparent container"
def macNotVerified := fact "given a NAS transparent container whose NAS MAC is not verified"
def countNotValid := fact "given a NAS transparent container without a valid NAS COUNT"
def newKamfIndicated := fact "given or giving the indication that a new KAMF is to be derived in the Intra N1 mode NAS transparent container"
/-- The change that brought the new context: S1 mode to N1 mode in 5GMM-CONNECTED mode; N1 mode to N1 mode handover. -/
def byS1Change := fact "after a successful inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode"
def byHandover := fact "after a successful N1 mode to N1 mode handover"
/-- The kind of 5G NAS security context used on the non-3GPP access. -/
def nativeOnNon3gpp := fact "using a native 5G NAS security context on the non-3GPP access"
def mappedOnNon3gpp := fact "using a mapped 5G NAS security context on the non-3GPP access"
/-- The target AMF creates the new 5G NAS security context from a new KAMF; it derives a new 5G NAS security context at all. -/
def fromNewKamf := fact "creating the new 5G NAS security context from a new KAMF"
def derivesNewContext := fact "deriving a new 5G NAS security context in the handover"

/-! ### Deeds: changes in 5GMM-CONNECTED mode -/

/-- Tasks, for `performs`. -/
def mappedConstruction := "construction of a mapped 5G NAS security context from the EPS security context of the source MME"
def algorithmSelection := "selection of the 5G NAS security algorithms"
def nasKeyDerivation := "derivation of the 5G NAS keys KNASenc and KNASint"
def localMappedKey := "creation of a locally generated K'AMF"
def keysFromContainer := "derivation of the 5G NAS keys from the mapped K'AMF with the algorithms of the S1 mode to N1 mode NAS transparent container"
def macCheck := "verification of the received NAS MAC"
def newContextDerivation := "derivation of a new 5G NAS security context as 33.501 says"
def mappedEpsPreparation := "preparation of a mapped EPS security context for the target MME"
def kasmeDerivation := "derivation of K'ASME from KAMF and the downlink NAS COUNT of the current 5G NAS security context"
def kasmeFromSequence := "derivation of K'ASME from KAMF with a downlink NAS COUNT based on the NAS sequence number received"
def epsKeyDerivation := "derivation of the NAS keys of 33.401 with the EPS NAS security algorithms stored in the 5G NAS security context"
def reactivationBySmc := "re-activation of the non-current native 5G NAS security context by a security mode control procedure"
/-- What the AMF puts in the NAS transparent container. -/
def containerHas (item : String) : Act := { verb := "puts in the NAS transparent container", name := item }
def theMac := "the message authentication code"
def selectedAlgorithms := "the selected NAS algorithms"
def theNcc := "the NCC"
def generatedKsi := "the generated ngKSI"
def currentKsi := "the ngKSI with the value of the one currently used with the UE"
def lowCountBits := "the 8 least significant bits of the downlink NAS COUNT"
def noNewKamf := "the indication that a new KAMF is not to be derived"
def newKamfAsked := "the indication that a new KAMF is to be derived"
def nullAlgorithms := "5G-IA0 and 5G-EA0 as the selected 5G NAS security algorithms"
def ksiZeroMapped := "ngKSI value 000 with the type of security context flag mapped security context"
def sequenceNumber := "the NAS sequence number of the downlink NAS COUNT used for K'ASME"
/-- The ngKSI of the new mapped 5G NAS security context: value of the eKSI of KASME, type mapped; the eKSI of the new K'ASME: value of the ngKSI, type mapped. -/
def setsKsiFromEksi : Act := { verb := "defines for K'AMF the ngKSI with the value of the eKSI of KASME and the type mapped, tied to the new context" }
def setsEksiFromKsi : Act := { verb := "defines for K'ASME the eKSI with the value of the ngKSI and the type mapped" }
/-- The UE ties the new context to the ngKSI value, or to the KSI value, received. -/
def tiesReceivedKsi : Act := { verb := "ties the new security context to the ngKSI or KSI value received" }
/-- The NAS COUNTs of the new K'ASME take the values of those of the current 5G NAS security context. -/
def copiesCounts : Act := { verb := "sets the uplink and downlink NAS COUNTs of K'ASME to those of the current 5G NAS security context" }
def discardsContainer : Act := { verb := "discards the content of the received NAS transparent container" }
def reportsInvalidContainer : Act := { verb := "informs the lower layers that the received NAS transparent container is invalid" }
/-- The node goes on using a security context. -/
def keepsUsing (context : String) : Act := { verb := "continues to use", name := context }
/-- The AMF sends a SECURITY MODE COMMAND with the ngKSI of the context to activate: over this access; over one access, to activate there the context used over the other. -/
def sendsSmcOver (x : Access) : Act := { verb := "sends a SECURITY MODE COMMAND with the same ngKSI", access := some x }
def sendsSmcOverOne : Act := { verb := "sends over one access a SECURITY MODE COMMAND with the ngKSI of the context used over the other" }
def saysNoKamfDerivation : Act := { verb := "includes the horizontal derivation parameter saying that KAMF derivation is not required" }
/-- The NAS COUNTs of the non-3GPP access are left as they are. -/
def nativeOfNon3gpp := "native 5G NAS security context used on the non-3GPP access"
def newMapped := "new mapped 5G NAS security context"
def newMappedEps := "new mapped EPS security context"

/-! ### Causes: messages -/

/-- The UE or the AMF sends a NAS message; receives one. What the message is, and what is so, are facts: `messageIs` and the others. -/
def sendsNasMessage : Act := { verb := "sends a NAS message, under the rules of NAS security" }
def getsNasMessage : Act := { verb := "receives a NAS message, under the rules of NAS security" }
/-- The UE in 5GMM-IDLE mode sends the initial NAS message of a new NAS signalling connection: REGISTRATION REQUEST, DEREGISTRATION REQUEST, SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST. The AMF receives one. -/
def sendsInitialMessage : Act := { verb := "sends the initial NAS message of a new NAS signalling connection" }
def getsInitialMessage : Act := { verb := "receives the initial NAS message of a new NAS signalling connection" }

/-! ### Causes: secure exchange -/

/-- The UE sends the REGISTRATION REQUEST after an inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode; on receiving it, the AMF decides which context to take into use. -/
def sendsRequestAfterS1 : Act := { verb := "sends the REGISTRATION REQUEST after an inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode" }
def getsRequestAfterS1 : Act := { verb := "receives the REGISTRATION REQUEST after an inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode" }
/-- The AMF has created, by the means that the text allows it, a fresh 5G NAS security context for a UE that sent its REGISTRATION REQUEST unprotected after an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode. -/
def freshContextReady : Act := { verb := "holds a fresh 5G NAS security context for a UE that came from S1 mode in 5GMM-IDLE mode" }
/-- An N1 mode to N1 mode handover is completed, at the UE or at the AMF. -/
def handoverDone : Act := { verb := "completes an N1 mode to N1 mode handover" }
/-- The NAS signalling connection is released, or an inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode is done. -/
def exchangeCut : Act := { verb := "sees the NAS signalling connection released or an inter-system change to S1 mode in 5GMM-CONNECTED mode" }
/-- The UE attempts a registration while registered in the same or in another serving network. -/
def registersAgain : Act := { verb := "takes part in multiple registrations in the same or different serving networks" }

/-! ### Facts: messages -/

/-- Kinds of messages, for `messageIs`. -/
def initialRegistrationKind := "REGISTRATION REQUEST for initial registration"
def updatingKind := "REGISTRATION REQUEST for mobility and periodic registration update"
def deregistrationRequestKind := "DEREGISTRATION REQUEST"
/-- With the secure exchange of NAS messages established, a valid 5G NAS security context taken into use. -/
def contextInUse := fact "holding a valid 5G NAS security context that has been taken into use"
def holdsCurrent := fact "holding a current 5G NAS security context"
/-- The message is one of the authentication procedure that the AMF initiated to create a new 5G NAS security context. -/
def inReauthentication := fact "exchanging a message of an authentication procedure that the AMF initiated for a new 5G NAS security context"
/-- A new 5G NAS security context exists that no security mode control procedure has taken into use yet. -/
def newContextWaiting := fact "holding a new 5G NAS security context that no security mode control procedure took into use yet"
/-- A message that the text explicitly allows to send unciphered, though the secure exchange of NAS messages is there. -/
def allowedUnciphered := fact "sending a message that the text explicitly allows to send unciphered"

/-! ### Facts: secure exchange -/

/-- The AMF takes into use the native 5G NAS security context; the mapped one. -/
def choosesNative := fact "deciding to take the native 5G NAS security context into use"
def choosesMapped := fact "deciding to take the mapped 5G NAS security context into use"
/-- The REGISTRATION REQUEST comes after an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode. -/
def fromS1Idle := fact "sending or receiving the REGISTRATION REQUEST of an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode"
def hasValidNative := fact "holding a valid native 5G NAS security context"
/-- The initial NAS message has an ngKSI that indicates a native context; it passed the check of its ngKSI and of its MAC; it came without integrity protection and ciphering. -/
def nativeKsiGiven := fact "given an ngKSI that indicates a native 5G NAS security context"
def verifiedAtAmf := fact "given an initial NAS message whose ngKSI and MAC are verified"
def cameUnprotected := fact "given a message without integrity protection and ciphering"
/-- The EPS security context received from the source MME has EIA0 and EEA0 as NAS security algorithms. -/
def epsNullAlgorithms := fact "given an EPS security context of the source MME with EIA0 and EEA0"

/-! ### Deeds: protection -/

/-- How a message is protected, for `protects`. -/
def withCurrentContext := "integrity protection with the current 5G NAS security context"
def cipheringCurrent := "ciphering with the current 5G NAS security context"
def withMappedContext := "integrity protection with the mapped 5G NAS security context"
def withNativeContext := "integrity protection with the native 5G NAS security context"
/-- The node applies to a message the protection, or the handling, that a clause gives. -/
def handlesAsIn (clause : String) : Act := { verb := "handles as this clause says", name := clause }
/-- The UE puts the ngKSI of the context that protects the message in it. -/
def givesKsiOfContext : Act := { verb := "includes the ngKSI that indicates the context protecting the message" }
/-- The UE sends the message without integrity protection and ciphering. -/
def sendsUnprotected : Act := { verb := "sends the message without integrity protection and ciphering" }
/-- The AMF initiates a security mode control procedure. -/
def runsSmc : Act := { verb := "initiates a security mode control procedure" }
/-- Checks of the AMF: that the ngKSI belongs to a 5G NAS security context available in the AMF; the MAC of the message. -/
def ksiAvailability := "check that the ngKSI belongs to a 5G NAS security context available in the AMF"
def macVerification := "verification of the MAC of the message"
/-- The AMF deletes what the source MME gave. -/
def epsOfMme := "EPS security context received from the source MME"
/-- The AMF sets up the secure exchange again: it replies with a message integrity protected and ciphered with the context of the request, here a REGISTRATION ACCEPT, or it initiates a security mode control procedure. -/
def acceptsSecurelyOrSecures : Act := { verb := "replies with a REGISTRATION ACCEPT integrity protected and ciphered with the native context or initiates a security mode control procedure" }
def repliesSecurelyOrSecures : Act := { verb := "replies with a NAS message integrity protected and ciphered with the current context or initiates a security mode control procedure" }
/-- The AMF creates a fresh mapped 5G NAS security context or triggers a primary authentication and key agreement procedure for a fresh native one; only the latter. -/
def mapsOrAuthenticates : Act := { verb := "creates a fresh mapped 5G NAS security context or triggers a primary authentication and key agreement procedure" }
def triggersAuthentication : Act := { verb := "triggers a primary authentication and key agreement procedure" }
/-- The secure exchange of NAS messages goes on; it ends. -/
def keepsSecureExchange : Act := { verb := "continues the secure exchange of NAS messages" }
def endsSecureExchange : Act := { verb := "terminates the secure exchange of NAS messages" }
/-- What 33.501 6.3.2 says of multiple registrations. -/
def followsMultipleRegistration : Act := { verb := "follows the behaviour of 33.501 6.3.2 for multiple registrations" }

/-! ### Causes: NAS COUNT -/

/-- The UE or the AMF creates a 5G NAS security context. -/
def createsContext : Act := { verb := "creates a 5G NAS security context" }
/-- A NAS COUNT is given as input to a NAS ciphering or integrity algorithm. -/
def feedsCount : Act := { verb := "gives a NAS COUNT as input to a NAS ciphering or integrity algorithm" }
/-- The UE stores its NAS COUNTs on the USIM or in the non-volatile memory, as annex C says, or reads them from there; the AMF stores those of the UE. -/
def storesCounts : Act := { verb := "stores the NAS COUNTs" }
/-- The sender has just sent a new or retransmitted SECURITY PROTECTED 5GS NAS MESSAGE. -/
def sentProtected : Act := { verb := "has sent a new or retransmitted SECURITY PROTECTED 5GS NAS MESSAGE" }
/-- On increasing a NAS COUNT, the AMF finds that its downlink NAS COUNT or the uplink NAS COUNT of the UE is close to 2 to the power 24. -/
def countNearWrap : Act := { verb := "finds a NAS COUNT close to wrap around" }
/-- A NAS COUNT wraps around before a primary authentication and key agreement procedure has established a new KAMF. -/
def countWrapped : Act := { verb := "sees a NAS COUNT wrap around without a new KAMF" }

/-! ### Facts: NAS COUNT -/

/-- The algorithms of the current 5G NAS security context: 5G-IA0 for integrity; 5G-EA0 for ciphering. -/
def usesNullIntegrity := fact "using 5G-IA0 as NAS integrity algorithm"
def usesNullCiphering := fact "using 5G-EA0 as NAS ciphering algorithm"
/-- The message is a SECURITY PROTECTED 5GS NAS MESSAGE; an initial NAS message; one to be sent ciphered. -/
def protectedMessage := fact "sending a SECURITY PROTECTED 5GS NAS MESSAGE"
def initialMessage := fact "handling an initial NAS message"
def toBeCiphered := fact "sending a NAS message that needs to be sent ciphered"
/-- The lower layers indicated that the RRC connection could not be established. -/
def rrcFailed := fact "told by the lower layers of the failure to establish the RRC connection"
/-- The increase gives a NAS sequence number of zero. -/
def sequenceWraps := fact "increasing a NAS sequence number that wraps around to zero"
/-- The receiver finds, by its own means, that the message is the replay of an earlier one; it can guarantee that the message was not accepted before. -/
def seenAsReplay := fact "finding that the message is a replay of an earlier NAS message"
def surelyNew := fact "able to guarantee that the message was not previously accepted"
/-- The NAS COUNT of the message was already accepted for this context; the message fails the integrity check. -/
def countAccepted := fact "given a NAS COUNT value already accepted for the 5G NAS security context"
def failsIntegrity := fact "given a message that fails the integrity check"
/-- The inter-system change from S1 mode to N1 mode is one in 5GMM-CONNECTED mode. -/
def changeInConnected := fact "changing from S1 mode to N1 mode in 5GMM-CONNECTED mode"
/-- A non-current native 5G NAS security context with NAS COUNTs low enough exists. -/
def lowCountNative := fact "holding a non-current native 5G NAS security context with sufficiently low NAS COUNT values"
/-- What the initial NAS message protection ciphers: the NAS message container IE; the CIoT small data container IE. -/
def withContainer := fact "sending or receiving an initial NAS message with a NAS message container IE"
def cameCiphered := fact "given a ciphered NAS message"
def withSmallData := fact "sending or receiving a CONTROL PLANE SERVICE REQUEST with a CIoT small data container IE"

/-! ### Deeds: NAS COUNT -/

/-- The node keeps, for the context, an uplink and a downlink NAS COUNT for each access type in the same PLMN, maintained apart from those of the peer; it forms each one of a NAS sequence number in the 8 least significant bits and a NAS overflow counter in the 16 most significant bits, 24 bits in all. -/
def keepsCountPairs : Act := { verb := "keeps an uplink and a downlink NAS COUNT per access type for the context" }
def formsCount : Act := { verb := "forms the NAS COUNT of a NAS sequence number and a NAS overflow counter" }
/-- The NAS COUNT given to an algorithm is 32 bits: the 24 bits with 8 zeros at the most significant end. -/
def padsCount : Act := { verb := "pads the NAS COUNT with 8 zeros in the most significant bits" }
/-- What the stored NAS COUNT is. -/
def keepsCountAs (counter value : String) : Act := { verb := "stores the NAS COUNT as", name := counter, value := value }
def nextToUse := "the value to use in the next NAS message"
def largestChecked := "the largest one used in a successfully integrity checked NAS message"
/-- Counters, for `increments`. -/
def sequencePart := "NAS sequence number"
def overflowPart := "NAS overflow counter"
/-- The sender puts in the message the NAS sequence number of its NAS COUNT. -/
def givesSequenceNumber : Act := { verb := "includes the NAS sequence number part of its NAS COUNT" }
/-- What the sender gives to the integrity protection algorithm, or to the ciphering algorithm: its stored NAS COUNT, the BEARER ID, the DIRECTION bit and the key; for ciphering also the length of the key stream. -/
def feedsStored (algorithm : String) : Act := { verb := "gives its stored NAS COUNT and the other inputs to the algorithm", name := algorithm }
def integrityAlgorithm := "integrity protection algorithm"
def cipheringAlgorithm := "ciphering algorithm"
/-- The receiver forms the NAS COUNT for integrity verification, or for deciphering, from the NAS sequence number received and an estimated NAS overflow counter. -/
def usesEstimate (algorithm : String) : Act := { verb := "forms the NAS COUNT from the received sequence number and an estimated overflow counter for", name := algorithm }
def verificationAlgorithm := "integrity verification algorithm"
def decipheringAlgorithm := "deciphering algorithm"
/-- The estimate: its sequence number part is the one received; its overflow counter makes it lower than the stored NAS COUNT; higher. -/
def takesReceivedSequence : Act := { verb := "takes as sequence number part of the estimate the one received" }
def estimatesLower : Act := { verb := "selects the estimated overflow counter so that the estimate is lower than the stored NAS COUNT" }
def estimatesHigher : Act := { verb := "selects the estimated overflow counter so that the estimate is higher than the stored NAS COUNT" }
/-- The receiver accepts the NAS COUNT value of the message; after a successful validation, it stores the estimate as its NAS COUNT. -/
def acceptsCount : Act := { verb := "accepts the message with its NAS COUNT value" }
def storesEstimate : Act := { verb := "updates its stored NAS COUNT with the estimated one" }
/-- What the integrity protection covers: octets 7 to n of the SECURITY PROTECTED 5GS NAS MESSAGE, its Sequence number IE and NAS message IE; all octets of the value part of an Intra N1 mode or S1 mode to N1 mode NAS transparent container from octet 7. -/
def macCovers (part : String) : Act := { verb := "integrity protects", name := part }
def sequenceAndMessage := "octets 7 to n of the message"
def containerFromOctet7 := "the value part of the NAS transparent container from octet 7"
/-- The length of the key stream: the value part of the NAS message container IE; of the CIoT small data container IE; the Plain 5GS NAS message IE from octet 8 to the end. -/
def keyStreamFor (part : String) : Act := { verb := "sets the length of the key stream to that of", name := part }
def containerValue := "the value part of the NAS message container IE"
def smallDataValue := "the value part of the CIoT small data container IE"
def fromOctet8 := "the plain 5GS NAS message from octet 8 to the end"
/-- At a NAS COUNT close to wrap around, with a non-current native context of low NAS COUNTs: the AMF activates it or initiates a primary authentication. -/
def activatesLowOrAuthenticates : Act := { verb := "activates the non-current native context with low NAS COUNTs or initiates a primary authentication and key agreement procedure" }
/-- The node releases the NAS signalling connection; sends the NAS message that it needed to send; lets the NAS COUNT wrap around. -/
def releasesSignalling : Act := { verb := "releases the NAS signalling connection" }
def sendsPending : Act := { verb := "sends the NAS message that it is in need of sending" }
def allowsWrap : Act := { verb := "allows the NAS COUNT to wrap around" }

/-! ### Causes: integrity -/

/-- The AMF selects the NAS security algorithms of a 5G NAS security context. -/
def choosesAlgorithms : Act := { verb := "selects the NAS security algorithms of a 5G NAS security context" }
/-- An authentication procedure that the AMF initiated after a REGISTRATION REQUEST that failed the integrity check is not successful. -/
def authenticationFailsAfterCheck : Act := { verb := "sees not successful the authentication started after a request that failed the integrity check" }
/-- A service request procedure, started by a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST that failed the integrity check, of a UE with an emergency PDU session, is completed with success. -/
def serviceDoneAfterCheck : Act := { verb := "completes the service request procedure of a request that failed the integrity check" }

/-! ### Facts: integrity -/

/-- The peer is an unauthenticated UE for which establishment of emergency services is allowed. -/
def unauthenticatedEmergency := fact "serving an unauthenticated UE for which establishment of emergency services is allowed"
/-- Messages received: their security header indicates integrity protection; ciphering; the message has no integrity protection. -/
def headerSaysProtected := fact "given a message whose security header indicates integrity protection"
def headerSaysCiphered := fact "given a message whose security header indicates ciphering"
def notProtected := fact "given a message received as not integrity protected"
/-- The NAS message carries a 5GSM message. -/
def carries5gsm := fact "sending a 5GMM message that carries a 5GSM message"
/-- Kinds of messages for `messageIs`, with the condition that the lists of 4.4.4.2 and 4.4.4.3 put on them. -/
def identityForSuci := "IDENTITY REQUEST for the SUCI"
def rejectWithOtherCause := "REGISTRATION REJECT with a 5GMM cause other than 76, 78, 81 and 82"
def acceptNotSwitchOff := "DEREGISTRATION ACCEPT of a de-registration that is not for switch off"
def serviceRejectOtherCause := "SERVICE REJECT with a 5GMM cause other than 76 and 78"
def identityResponseForSuci := "IDENTITY RESPONSE to a request for the SUCI"
def deregistrationAcceptKind := "DEREGISTRATION ACCEPT"
/-- What the request is for, and what the UE has: a registration for emergency services; a de-registration for switch off; an EPS NAS message container IE that the source MME verified; only non-emergency PDU sessions; an emergency PDU session. -/
def forEmergencyServices := fact "given a registration request for emergency services"
def forSwitchOff := fact "given a deregistration request due to switch off"
def epsContainerVerified := fact "given an EPS NAS message container IE successfully verified by the source MME"
def onlyNonEmergency := fact "serving a UE that has only non-emergency PDU sessions established"
def withEmergencySession := fact "serving a UE that has an emergency PDU session established"
/-- The AMF can initiate an authentication procedure; it does not initiate one, for whatever reason. -/
def canAuthenticate := fact "able to initiate an authentication procedure"
def notAuthenticating := fact "not initiating an authentication procedure"
/-- The authentication that failed came after an initial registration; after a mobility and periodic registration update. -/
def afterInitialCheck := fact "authenticating after an initial registration request that failed the integrity check"
def afterUpdatingCheck := fact "authenticating after a mobility and periodic registration update request that failed the integrity check"

/-! ### Deeds: integrity -/

/-- The AMF selects 5G-IA0 as integrity algorithm. -/
def selectsNullIntegrity : Act := { verb := "selects 5G-IA0 as integrity protection algorithm" }
/-- The header type that a message sent integrity protected gets, whatever the algorithms. -/
def protectedHeader := "integrity protected"
def cipheredHeader := "integrity protected and ciphered"
/-- The receiver regards the message as integrity protected; as ciphered. -/
def regardsAs (what : String) : Act := { verb := "regards the message as", name := what }
def asCiphered := "ciphered"
/-- What the MAC is computed over: the ciphered message and the NAS sequence number, after ciphering; the unciphered message and the NAS sequence number. -/
def computesMac (over : String) : Act := { verb := "computes the MAC over", name := over }
def overCiphered := "the NAS message ciphered first, and the NAS sequence number"
def overPlain := "the unciphered NAS message and the NAS sequence number"
/-- A 5GSM message gets a protection of its own: integrity protection, ciphering, or a Sequence number IE or Message authentication code IE apart from those of the 5GMM message. -/
def protects5gsmAlone : Act := { verb := "protects a 5GSM message apart from the 5GMM message that carries it" }
/-- The receiving 5GMM entity processes the message; forwards it to the 5GSM entity; discards it. -/
def processesMessage : Act := { verb := "processes the NAS signalling message" }
def forwardsTo5gsm : Act := { verb := "forwards the NAS signalling message to the 5GSM entity" }
def discardsMessage : Act := { verb := "discards the NAS signalling message" }
/-- The AMF authenticates the subscriber before it processes the request further. -/
def authenticatesFirst : Act := { verb := "authenticates the subscriber before processing the request any further" }
/-- The AMF creates a mapped 5G NAS security context and initiates a security mode control procedure to take it into use. -/
def mapsAndSecures : Act := { verb := "creates a mapped 5G NAS security context and initiates a security mode control procedure for it" }
/-- Items the AMF keeps as they are, for `keeps`. -/
def fiveGmmContext := "5GMM-context"
/-- The AMF stays in 5GMM-REGISTERED. -/
def remainsRegistered : Act := { verb := "remains in 5GMM-REGISTERED" }
/-- The AMF sends SERVICE REJECT with 5GMM cause 9, UE identity cannot be derived by the network. -/
def rejectsWithNine : Act := { verb := "sends SERVICE REJECT with 5GMM cause 9" }
/-- The AMF goes straight to the security mode control procedure of 5.4.2, without authentication. -/
def skipsToSmc : Act := { verb := "skips the authentication procedure and proceeds to the security mode control procedure" }
def releasesEmergencySession : Act := { verb := "releases the emergency PDU session" }

/-! ### Causes: ciphering -/

/-- The secure exchange of NAS messages is established for an N1 NAS signalling connection, at the UE or at the AMF. -/
def secureExchangeStarts : Act := { verb := "sees the secure exchange of NAS messages established" }
/-- The network provides a SOR transparent container IE in REGISTRATION ACCEPT, or a payload container IE in DL NAS TRANSPORT; the UE provides one in REGISTRATION COMPLETE or in UL NAS TRANSPORT. Say with facts its type. -/
def networkGivesContainer : Act := { verb := "provides a SOR transparent container or payload container IE to the UE" }
def ueGivesContainer : Act := { verb := "provides a SOR transparent container or payload container IE to the network" }

/-! ### Facts: ciphering -/

/-- The operator configured the network to work without ciphering. -/
def noCipheringConfigured := fact "configured for operation of the network without ciphering"
/-- Ciphering of NAS messages has started between the AMF and the UE; the message received is unciphered though the rules of this document ask it ciphered. -/
def cipheringStarted := fact "with the encryption of NAS messages started between the AMF and the UE"
def unduly := fact "given an unciphered NAS message that should have been ciphered"
/-- What the initial NAS message protection works with: the UE needs to send only the CIoT small data container IE among the non-cleartext IEs. -/
def onlySmallData := fact "in need of sending the CIoT small data container IE as only non-cleartext IE"
/-- The UE has 5G-EA0 selected, and selects over one access a PLMN that is neither the registered PLMN nor an equivalent one; the registered PLMN or an equivalent one is registering or registered over the other access. -/
def otherPlmnSelected := fact "selecting over one access a PLMN other than the registered PLMN and its equivalent PLMNs"
def keptOverOther := fact "registering or registered with the registered PLMN or an equivalent PLMN over the other access"
/-- The container is a SOR transparent container IE; a payload container IE of type SOR transparent container or UE parameters update transparent container; of type multiple payloads with an entry of one of these types. -/
def sorContainerIe := fact "with a SOR transparent container IE"
def sorOrUpuPayload := fact "with a payload container of type SOR transparent container or UE parameters update transparent container"
def entryOfSorOrUpu := fact "with a multiple payloads container that has an entry of type SOR or UE parameters update transparent container"

/-! ### Deeds: ciphering -/

/-- The AMF indicates 5G-EA0 in the current 5G NAS security context of every UE. -/
def indicatesNullCiphering : Act := { verb := "indicates 5G-EA0 in the current 5G NAS security context for all UEs" }
/-- The node starts ciphering and deciphering NAS messages. -/
def startsCiphering : Act := { verb := "starts ciphering and deciphering of NAS messages" }
/-- The sender ciphers the plain 5GS NAS message part, octet 8 and all after, with the algorithm of the current context. -/
def ciphersFromOctet8 : Act := { verb := "ciphers octet 8 and the following octets with the ciphering algorithm of the current context" }
/-- Initial NAS message protection: the UE sends the message with cleartext IEs only, the mandatory IEs and, for REGISTRATION REQUEST, the UE security capability, Additional GUTI, UE status, EPS NAS message container, NID and UE determined PLMN with disaster condition IEs; it puts the entire message in the NAS message container IE; it ciphers the value part of a container IE; it sends the cleartext IEs with this container. -/
def sendsOnlyCleartext : Act := { verb := "sends the initial NAS message with cleartext IEs only" }
def containsWhole : Act := { verb := "puts the entire initial NAS message in the NAS message container IE" }
def containsNonCleartext : Act := { verb := "puts the non-cleartext IEs in the NAS message container IE" }
def ciphersValueOf (part : String) : Act := { verb := "ciphers the value part of", name := part }
def messageContainer := "the NAS message container IE"
def smallDataContainer := "the CIoT small data container IE"
def sendsCleartextWith (part : String) : Act := { verb := "sends the cleartext IEs together with", name := part }
/-- The UE sends the initial NAS message without the NAS message container IE; without it and without the CIoT small data container IE. -/
def omitsContainer : Act := { verb := "sends the initial NAS message without the NAS message container IE" }
def omitsBothContainers : Act := { verb := "sends the CONTROL PLANE SERVICE REQUEST without the NAS message container IE and the CIoT small data container IE" }
/-- The AMF deciphers the value part of a container IE; takes the message of the NAS message container IE as the initial NAS message that triggered the procedure. -/
def deciphersValueOf (part : String) : Act := { verb := "deciphers the value part of", name := part }
def takesInnerAsInitial : Act := { verb := "considers the message of the NAS message container IE as the initial NAS message that triggered the procedure" }
/-- The UE sends the initial NAS message over the access of the newly selected PLMN. -/
def overNewAccess : Act := { verb := "sends it via the access type of the newly selected PLMN" }
/-- The container, or entry, is integrity protected by the HPLMN or subscribed SNPN as 33.501 says; the UE generates in it the SoR-MAC-IUE or UPU-MAC-IUE as 33.501 says. -/
def protectedByHome : Act := { verb := "has it integrity protected by the HPLMN or subscribed SNPN" }
def generatesUeMac : Act := { verb := "generates the SoR-MAC-IUE or UPU-MAC-IUE of the container" }

/-! ### Causes: unified access control -/

/-- The UE has an access attempt to make: in 5GMM-IDLE mode over 3GPP access, with suspend indication or not, an event needs 5GMM-CONNECTED mode; in 5GMM-CONNECTED mode over 3GPP access, with RRC inactive indication or not, one of the nine events listed in 4.5.1 b) occurs. Facts say which event, and the state of the UE. -/
def needsAccess : Act := { verb := "has an access attempt to make" }
/-- The lower layers tell the NAS that the access attempt passed the barring check. The barred answer is `accessBarred`. -/
def attemptAllowed := indication "access attempt allowed"
/-- The UE builds a REGISTRATION REQUEST, a SERVICE REQUEST or a CONTROL PLANE SERVICE REQUEST for an access attempt; `messageIs` says which. -/
def buildsAccessRequest : Act := { verb := "builds a request message for an access attempt" }
/-- 5GMM asks for a NAS signalling connection to be established, and the RRC establishment cause is chosen. -/
def requestsSignalling : Act := { verb := "asks for the establishment of a NAS signalling connection" }

/-! ### Facts: the UE and the event of an access attempt -/

/-- The UE acts as a 5G ProSe layer-2 UE-to-network relay UE, and a remote UE triggered the attempt; it acts as a multi-hop relay of this kind, and a remote UE or an intermediate relay triggered it; it acts as an NCR-MT node. -/
def relayForRemote := fact "relaying for a remote UE that triggered the attempt"
def multiHopForRemote := fact "relaying over several hops for a UE that triggered the attempt"
def ncrMt := fact "acting as an NCR-MT node"
/-- Event 1) of 4.5.1 b), split in two: upper layers indicate that an MO MMTEL voice or video call starts; that an MO SMSoIP attempt, or MO IMS registration related signalling, starts. -/
def voiceOrVideoStarted := fact "told by upper layers that an MO MMTEL voice or video call starts"
def smsIpOrImsRegStarted := fact "told by upper layers that an MO SMSoIP attempt or MO IMS registration signalling starts"
/-- Events 2) to 9) of 4.5.1 b): upper layers ask to send an MO SMS over NAS; an UL NAS TRANSPORT to establish a PDU session; one to modify a PDU session; user-plane resources of a PDU session are to be re-established; an uplink user data packet waits for a PDU session whose user-plane resources are suspended; upper layers ask to send an MO location request; an MO signalling transaction towards the PCF in an UL NAS TRANSPORT with a UE policy container; the RAN timing synchronization status changed and the UE decides to leave the RRC inactive indication as 5.3.1.4 says. -/
def smsOverNasAsked := fact "asked to send an MO SMS over NAS"
def sessionEstablishmentAsked := fact "asked to send an UL NAS TRANSPORT to establish a PDU session"
def sessionModificationAsked := fact "asked to send an UL NAS TRANSPORT to modify a PDU session"
def userPlaneAsked := fact "asked to re-establish the user-plane resources of a PDU session"
def suspendedDataPacket := fact "holding an uplink user data packet for a PDU session with suspended user-plane resources"
def locationAsked := fact "asked to send an MO location request"
def pcfTransactionAsked := fact "asked to send an MO signalling transaction towards the PCF"
def timingStatusChange := fact "leaving the RRC inactive indication after a change of the RAN timing synchronization status"
/-- The request of the event started a service request procedure that takes the UE out of 5GMM-IDLE mode (for the PCF transaction, out of 5GMM-IDLE mode without suspend indication): the attempt is then the one of 4.5.1 a). -/
def triggeredLeavingIdle := fact "started a service request procedure to leave 5GMM-IDLE mode with the request"
/-- Among its stored operator-defined access category definitions, the UE has some valid in the selected PLMN or the RPLMN, or in the selected SNPN or the RSNPN. -/
def storesOperatorDefinitions := fact "storing operator-defined access category definitions valid where it is"
/-- One of the attempts that 4.5.5 lets go on without further access control checking (the cases of `proceedsUnchecked` that are about 4.5.5). -/
def exceptedBy455 := fact "making an attempt that goes on without further access control checking"
/-- The attempt is a service request or registration procedure started in 5GMM-IDLE mode, with suspend indication or not, to recover the NAS signalling connection or after a fallback indication from the lower layers (5.3.1.2, 5.3.1.4), also when the UE was in S1 mode at the RRC connection failure; one started this way with only the fallback indication, not for recovery. -/
def recoveryFromIdle := fact "starting a service request or registration in 5GMM-IDLE mode for recovery or after a fallback indication"
def fallbackService := fact "starting a service request in 5GMM-IDLE mode after a fallback indication"
/-- The UE is told it may establish an RRC connection with the access attempt still waiting: it still needs it. -/
def attemptStillNeeded := fact "still in need of the access attempt"
/-- The UE is in single-registration mode with usage setting "voice centric". -/
def voiceCentric := fact "set for voice centric usage"

/-! ### Facts: access identities -/

/-- With `.of [n]`: the UE is configured for the access identity, by the USIM file EF UAC_AIC for 1 and 2 and EF ACC for 11 to 15; in SNPN access operation mode, by the unified access control configuration of the selected entry of the list of subscriber data, or of the USIM when the PLMN subscription is selected. -/
def configuredFor (n : Nat) : Act := (fact "configured for the access identity").of [n.toUInt8]
/-- Where the UE is checked: the selected PLMN when it selects a new one, else the RPLMN or an equivalent PLMN. `inHomeCountry`: the HPLMN (no EHPLMN list or an empty one), an EHPLMN (the list is there), or a visited PLMN of the home country. `inHplmnCountry`: the HPLMN or a visited PLMN of the home country. For the HPLMN or an EHPLMN alone, `inHomePlmn`. -/
def inHomeCountry := fact "in the HPLMN, an EHPLMN or a visited PLMN of the home country"
def inHplmnCountry := fact "in the HPLMN or a visited PLMN of the home country"
/-- The UE is registering for disaster roaming services; registered for them, it has `registeredForDisasterRoaming`. -/
def registeringForDisaster := fact "registering for disaster roaming services"
/-- In SNPN access operation mode, the selected SNPN when the UE selects a new one, else the RSNPN: `subscribedSnpn`, it is the subscribed SNPN; `snpnSameCountry`, it is the subscribed SNPN or a non-subscribed SNPN of the country of the subscribed one, when the MCC of the subscribed SNPN is not 999; `snpnHomeLike`, the same or an SNPN equivalent to the subscribed one. -/
def subscribedSnpn := fact "in the SNPN of its subscription"
def snpnSameCountry := fact "in the subscribed SNPN or a non-subscribed SNPN of its country"
def snpnHomeLike := fact "in the subscribed SNPN, an equivalent one, or one of the same country"
/-- In SNPN access operation mode, the UE has an MCS indicator "valid" in the 5GS network feature support IE of a REGISTRATION ACCEPT from the RSNPN. -/
def mcsFromRegistration := fact "given access identity 2 by the RSNPN at registration"
/-- None of the access identities 1, 2, 3 and 11 to 15 is applicable. -/
def noOtherIdentity := fact "without any of the access identities 1, 2, 3 and 11 to 15"

/-! ### Facts: access categories -/

/-- Rules of table 4.5.2.2, or 4.5.2A.2 in SNPN access operation mode, that the attempt matches. `forMtAccess`, rule 1: MT access (a paging response, a NOTIFICATION over non-3GPP access, transport of an LPP or SLPP message without ongoing 5GC-MO-LR or SL-MO-LR), the handover from non-3GPP access of an ongoing MMTEL voice or video call or SMSoIP, or the "call-pull-initiated" indication. `emergencyAttempt`, rule 2: the attempt is for an emergency session. `operatorMatch`, rule 3: the UE stores operator-defined definitions valid in the current PLMN or SNPN and the attempt meets the criteria of one: all its criteria types, each with one of its values, the DNN and S-NSSAI being those requested for a new PDU session, those of the network and of the session for an existing one (4.5.3). `exceptionAttempt`, rule 3.1, only in the table that is not for SNPN: in NB-N1 mode, allowed to use exception data reporting, MO data or MO signalling for user data of an exceptional event. -/
def forMtAccess := fact "matching rule 1 of the mapping table"
def emergencyAttempt := fact "matching rule 2 of the mapping table"
def operatorMatch := fact "matching rule 3 of the mapping table"
def exceptionAttempt := fact "matching rule 3.1 of the mapping table"
/-- Rule 4: configured for NAS signalling low priority, or, outside SNPN access operation mode, supporting S1 mode and configured for EAB without EAB override (not configured to override EAB, or neither asked by upper layers to override it nor holding a PDU session established with EAB override); and member of a category a, b or c broadcast for unified access control in the selected PLMN or SNPN when new, else the registered one or an equivalent. -/
def delayTolerant := fact "matching rule 4 of the mapping table"
/-- Rules 5 to 10: an MO or MT MMTel voice call or recovery during one (5); the same for video (6); MO SMS over NAS, MO SMS over SMSoIP, MT SMS over SMSoIP, or recovery during them (7); MO IMS registration related signalling, a PDU session establishment for DNN "IMS" or for the SMSoIP DNN that upper layers gave when it differs (and, outside SNPN, interworking of a PDN connection from non-3GPP access), a service request it triggers, or recovery during such signalling (7.1); MO signalling, for an MO location request, for an MO transaction towards the PCF, or to reconnect after a change of RAN timing synchronization status (8 to 8.3); MO data, or an uplink user data packet for a PDU session with suspended user-plane resources (9, 10). -/
def voiceAttempt := fact "matching rule 5 of the mapping table"
def videoAttempt := fact "matching rule 6 of the mapping table"
def smsAttempt := fact "matching rule 7 of the mapping table"
def imsRegAttempt := fact "matching rule 7.1 of the mapping table"
def moSignallingAttempt := fact "matching one of the rules 8 to 8.3 of the mapping table"
def moDataAttempt := fact "matching rule 9 or 10 of the mapping table"
/-- The attempt is one that 4.5.5 maps to a category of its own while a service is ongoing (the cases of `mapsDuringService`). -/
def mappedBy455 := fact "making an attempt that a service ongoing maps to its own category"
/-- The move from 5GMM-IDLE mode, with suspend indication or not, over 3GPP access to 5GMM-CONNECTED mode is due to a 5GMM specific procedure that the NAS of the UE starts. -/
def specificFromIdle := fact "leaving 5GMM-IDLE mode for a 5GMM specific procedure"
/-- The UE supports S1 mode and N1 mode and is configured for NAS signalling low priority in S1 mode. -/
def lowPriorityInS1 := fact "configured for NAS signalling low priority in S1 mode"
/-- Services ongoing, from the request to their end, as 4.5.5 says: an emergency service (registration for emergency services, or a PDU session with request type "initial emergency request" or "existing emergency PDU session", up to its release; or an emergency services fallback, up to the release of its emergency PDU session on an E-UTRA cell connected to 5GCN, else to the end of its service request procedure); the others between the start and stop indications of upper layers: MMTEL voice, MMTEL video, SMSoIP, SMS over NAS, MO IMS registration related signalling, 5GC-MO-LR, UE-requested policy provisioning for V2XP, ProSeP, A2XP or RSLPP, CIoT user data transfer over the control plane. -/
def emergencyServiceOn := fact "with an emergency service ongoing"
def voiceOngoing := fact "with an MMTEL voice call ongoing"
def videoOngoing := fact "with an MMTEL video call ongoing"
def smsIpOngoing := fact "with SMSoIP ongoing"
def smsNasOngoing := fact "with SMS over NAS ongoing"
def imsRegOngoing := fact "with MO IMS registration related signalling ongoing"
def moLrOngoing := fact "with a 5GC-MO-LR procedure ongoing"
def policyOngoing := fact "with a UE-requested policy provisioning procedure ongoing"
def ciotOngoing := fact "with CIoT user data transfer over the control plane ongoing"
/-- The attempt is started by a registration, de-registration or service request procedure, or by an uplink user data packet for an emergency PDU session with suspended user-plane resources. -/
def mmOrEmergencyPacket := fact "starting a 5GMM procedure or an emergency session packet"
/-- The attempt is a service request procedure for a PDU session, or an uplink user data packet for one with suspended user-plane resources: established for DNN "IMS"; established for the DNN that upper layers gave for SMSoIP when it is not "IMS". -/
def imsSessionAttempt := fact "making an attempt for a PDU session of DNN IMS"
def smsIpDnnAttempt := fact "making an attempt for a PDU session of the distinct SMSoIP DNN"

/-! ### Facts: checking -/

/-- Ongoing services that passed access control: an emergency service; MMTEL voice, MMTEL video or SMSoIP; SMSoIP alone; MO IMS registration related signalling. -/
def emergencyPassed := fact "with an ongoing emergency service that passed access control"
def imsServicePassed := fact "with an ongoing MMTEL voice, MMTEL video or SMSoIP that passed access control"
def smsIpPassed := fact "with an ongoing SMSoIP that passed access control"
def imsRegPassed := fact "with ongoing MO IMS registration signalling that passed access control"
/-- The attempt is a service request procedure for the PDU session with request type "initial emergency request" or "existing emergency PDU session", or an uplink user data packet for it with suspended user-plane resources. -/
def emergencySessionAttempt := fact "making an attempt for the emergency PDU session"
/-- The attempt is a start of MO IMS registration related signalling. -/
def imsRegStart := fact "starting MO IMS registration signalling"
/-- The lower layers said that access barring is applicable for all categories but 0 and 2, or but 0, and have not said since that the barring is alleviated for the category of the attempt; `inBarringWindow6`, for category 6. -/
def inBarringWindow := fact "barred for most categories and not yet alleviated for the category of the attempt"
def inBarringWindow6 := fact "barred for most categories and not yet alleviated for category 6"
/-- The attempt is the next one of category 9 for MO IMS registration related signalling after an attempt of category 9 passed access control, for a PDU session establishment (or a service request that one triggers) for DNN "IMS" or the distinct SMSoIP DNN, to establish a PDU session, transfer one from non-3GPP access, or interwork a PDN connection of non-3GPP access. -/
def nextImsRegAfterSession := fact "making the next category 9 attempt for IMS registration after a session one passed"
/-- The UE has uplink user data pending for some PDU sessions. -/
def pendingForSessions := fact "holding uplink user data for some PDU sessions"

/-! ### Facts: RRC establishment cause -/

/-- With `.of [n]`: the access identity is among those determined for the attempt. `ordinaryIdentities`: they are 0 or 3, without 1, 2, 11 to 15. -/
def withIdentity (n : Nat) : Act := (fact "attempting access with the access identity").of [n.toUInt8]
def ordinaryIdentities := fact "attempting access with access identity 0 or 3 only"
/-- The NAS signalling connection is established via E-UTRA connected to 5GCN; without this fact, via NR connected to 5GCN. -/
def viaEutra := fact "establishing the connection via E-UTRA connected to 5GCN"
/-- With `.of [n]`: the standardized access category that the cause is set from (see `categoryForCause`). -/
def causeCategory (n : Nat) : Act := (fact "setting the cause from the category").of [n.toUInt8]
/-- The category determined is operator-defined; its definition gives a standardized access category (bullet d) of 4.5.3) that the UE knows. -/
def operatorCategoryUsed := fact "attempting access with an operator-defined category"
def standardizedKnown := fact "given a known standardized category by the operator-defined definition"

/-! ### Deeds: unified access control -/

/-- The NAS has the access control checks performed for the attempt, by the barring check of the lower layers. -/
def performsAccessCheck : Act := { verb := "has the access control checks performed" }
/-- The UE considers the access identity applicable to the attempt. -/
def considersIdentity (n : Nat) : Act := { verb := "considers applicable the access identity", value := toString n }
/-- The UE associates the attempt with this standardized access category; with the operator-defined category of the matching definition of lowest precedence value; it determines this second category, from 3 to 7, for the RRC establishment cause only. -/
def selectsCategory (n : Nat) : Act := { verb := "associates the attempt with the access category", value := toString n }
def selectsOperatorCategory : Act := { verb := "associates the attempt with the operator-defined category of lowest precedence value" }
def selectsSecondCategory (n : Nat) : Act := { verb := "determines as second access category", value := toString n }
/-- The UE ignores its configuration for NAS signalling low priority while in N1 mode. -/
def ignoresLowPriority : Act := { verb := "ignores the NAS signalling low priority configuration in N1 mode" }
/-- The NAS gives the lower layers the access identities and the access category, for the barring check; it gives them the RRC establishment cause chosen as 4.5.6 says. -/
def givesIdentitiesAndCategory : Act := { verb := "gives the access identities and the access category to the lower layers" }
def givesRrcCause : Act := { verb := "gives the RRC establishment cause to the lower layers" }
/-- The NAS starts the procedure that sends the initial NAS message of the attempt. -/
def sendsInitialFor : Act := { verb := "starts the procedure to send the initial NAS message of the attempt" }
/-- 5GMM considers that the uplink user data packet may be sent; that the barring is alleviated for the access category. -/
def allowsPacket : Act := { verb := "considers the uplink user data packet allowed to be sent" }
def considersAlleviated : Act := { verb := "considers the barring alleviated for the access category" }
/-- The UE indicates each PDU session with pending uplink user data: in the Uplink data status IE as 5.5.1.3.2 and 5.6.1.2 say, or for a CONTROL PLANE SERVICE REQUEST as 5.6.1.2.2 says, whatever access category the barring check is for. -/
def indicatesPendingSessions : Act := { verb := "indicates every PDU session with pending uplink user data" }
/-- The UE stops using the stored operator-defined access category definitions of the PLMN or SNPN selected before. -/
def stopsUsing (item : String) : Act := { verb := "stops using", name := item }
/-- The cause set for the RRC connection; the standardized category from which it is set: the category determined, the standardized category of an operator-defined definition, or the second category. -/
def setsRrcCause (cause : String) : Act := { verb := "sets the RRC establishment cause to", value := cause }
def usesCategoryForCause (n : Nat) : Act := { verb := "sets the RRC establishment cause from the access category", value := toString n }
def usesDeterminedCategory : Act := { verb := "sets the RRC establishment cause from the access category determined" }
def usesDefinitionCategory : Act := { verb := "sets the RRC establishment cause from the standardized category of the definition" }
def usesSecondCategory : Act := { verb := "sets the RRC establishment cause from the second access category" }
/-- For `tellsUpper`: the access attempt is allowed; it is barred; the barring is alleviated for its category. -/
def allowedNotice := "access attempt allowed"
def barredNotice := "access attempt barred"
def alleviatedNotice := "barring alleviated for the access category"
/-- For `performs`: the NAS transport procedure of 5.4.5 for the message of the attempt; an attempt to select an E-UTRA cell connected to EPC and, once one is found, the EMM and, if needed, ESM procedures that make a PDN connection to IMS available (4.8.2, 24.301); going on in S1 mode with these procedures (4.8.3). -/
def aNasTransport := "a NAS transport procedure for the message of the attempt"
def eutraForIms := "selection of an E-UTRA cell connected to EPC to make IMS available"
def s1ForIms := "procedures in S1 mode to make IMS available"

end FiveG.Nas
