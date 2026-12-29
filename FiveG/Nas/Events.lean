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

An act is a verb and names, not a constructor of a closed list. A new procedure adds definitions of acts, facts and messages, here at the end or in a file of its own, and changes none of those that exist. Use the words of the text, and give each act a verb that no other act has with another meaning. -/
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
/-- This entry contains an "indication that the UE is only allowed to access 5GS via CAG cells". Say it as it is once the list is updated. -/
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
/-- All the TAIs received from the satellite NG-RAN are forbidden for roaming or for regional provision of service. -/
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
/-- The UE stores the current TAI in a list; "of the SNPN": for the current SNPN and the selected entry of the "list of subscriber data" or the selected PLMN subscription; "with GINs": along with the GINs broadcast by the SNPN, if any. -/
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
/-- The selected entry of the "list of subscriber data" with the SNPN identity of the current SNPN; the selected entry, for 3GPP access. -/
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

/-! What is said is read back as it was said. -/

example : ∀ a ∈ [sends .non (ueRequest true [.gpp, .non] 7 gutiExample), enters plmnSearch, (enters noSupi).over .gpp, releases.of (session 5), registered .non, isToDeregister steering], ∀ s ∈ Saying.all,
    Act.read a.verb (a.payload s) = some (s, a) := by decide +kernel

end FiveG.Nas
