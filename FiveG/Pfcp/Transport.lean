import FiveG.Pfcp.ControlInformation

/-! What carries PFCP and the user plane between a CP function and a UP function: the protocols, the IP versions, the addresses and the ports (29.244 4.1 to 4.4). The captures of `captures/` keep neither addresses nor ports, so that all the rules but one read what a node says of its packets; the address in the F-SEID of an establishment is read from the messages. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## The protocols -/

def stacksUsed (s : PfcpStep) : List StackUsed := match s.happens with
  | .acts _ (.usesStack x) => [x]
  | _ => []

/-- In the control plane, over each of the reference points Sxa, Sxb, Sxc, N4 and N4mb, PFCP is carried by UDP, and UDP by IP. -/
abbrev controlPlaneStack : Rule StackUsed where
  sources := [⟨"29.244", "4.1"⟩, ⟨"29.244", "4.2.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.userPlane = false
  demands x := x.layers = [.pfcp, .udp, .ip]
  respected := { layers := [.pfcp, .udp, .ip] }
  broken := { layers := [.pfcp, .tcp, .ip] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneStack.watch : Watch controlPlaneStack where read := observe stacksUsed

/-- The user plane between the two functions, over Sxa, Sxb and N4, is GTP-U over UDP over IP. -/
abbrev userPlaneStack : Rule StackUsed where
  sources := [⟨"29.244", "4.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.userPlane = true ∧ x.on ∈ [.sxa, .sxb, .n4]
  demands x := x.layers = [.gtpu, .udp, .ip]
  respected := { userPlane := true, layers := [.gtpu, .udp, .ip] }
  broken := { userPlane := true, layers := [.udp, .ip] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userPlaneStack.watch : Watch userPlaneStack where read := observe stacksUsed

/-- Layer 2 should usually be Ethernet: this is asked only where the operator has not chosen another technology, which the next rule allows. -/
abbrev ethernetIsUsual : Rule StackUsed where
  sources := [⟨"29.244", "4.4"⟩]
  strength := .should
  actors := ["CP function", "UP function"]
  applies x := x.otherLayer2 = false
  demands x := x.ethernet = true
  respected := { layers := [.pfcp, .udp, .ip] }
  broken := { layers := [.pfcp, .udp, .ip], ethernet := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ethernetIsUsual.watch : Watch ethernetIsUsual where read := observe stacksUsed

/-- An operator may use a technology other than Ethernet for layer 2. -/
abbrev operatorMayUseAnotherLayer2 : Rule StackUsed where
  sources := [⟨"29.244", "4.4"⟩]
  strength := .may
  actors := ["operator", "CP function", "UP function"]
  applies x := x.otherLayer2 = true
  demands x := x.ethernet = false
  respected := { layers := [.pfcp, .udp, .ip], ethernet := false, otherLayer2 := true }
  broken := { layers := [.pfcp, .udp, .ip], otherLayer2 := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operatorMayUseAnotherLayer2.watch : Watch operatorMayUseAnotherLayer2 where read := observe stacksUsed

/-- A PFCP entity supports IPv4 and IPv6, for PFCP and for the user plane between the two functions. -/
abbrev bothIpVersionsAreSupported : Rule CapabilitySupport where
  sources := [⟨"29.244", "4.1"⟩, ⟨"29.244", "4.3.1"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.capability ∈ [.ipv4, .ipv6, .userPlaneIpv4, .userPlaneIpv6]
  demands x := x.supported = true
  respected := { side := .up, capability := .ipv6, supported := true }
  broken := { side := .cp, capability := .ipv4, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothIpVersionsAreSupported.watch : Watch bothIpVersionsAreSupported where read := observe capabilitySupports

/-! ## Addresses and ports of the messages -/

def messagesCarried (s : PfcpStep) : List MessageCarried := match s.happens with
  | .acts _ (.sendsBetween x) => [x]
  | _ => []
def askedFrom : Endpoint := ⟨[10, 0, 0, 1], 40000⟩
def askedAt : Endpoint := ⟨[10, 0, 0, 2], 8805⟩

/-- A Request goes to the UDP port 8805. -/
abbrev requestGoesToThePort : Rule MessageCarried where
  sources := [⟨"29.244", "4.2.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.answers = []
  demands x := x.target.port = 8805
  respected := { source := askedFrom, target := askedAt, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000] }
  broken := { source := askedFrom, target := ⟨[10, 0, 0, 2], 2152⟩, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestGoesToThePort.watch : Watch requestGoesToThePort where read := observe messagesCarried

/-- A Request leaves from a UDP port that the sender has allocated. Several Requests may have the same one. -/
abbrev requestLeavesFromALocalPort : Rule MessageCarried where
  sources := [⟨"29.244", "4.2.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.answers = []
  demands x := x.source.port ∈ x.ports
  respected := { source := askedFrom, target := askedAt, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000] }
  broken := { source := ⟨[10, 0, 0, 1], 40001⟩, target := askedAt, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestLeavesFromALocalPort.watch : Watch requestLeavesFromALocalPort where read := observe messagesCarried

/-- A Response goes to the source port of its Request, and leaves from the destination port of this Request. -/
abbrev responseSwapsThePorts : Rule MessageCarried where
  sources := [⟨"29.244", "4.2.3"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.answers ≠ []
  demands x := x.answers.map (·.port) = [x.target.port, x.source.port]
  respected := { source := askedAt, target := askedFrom, own := [[10, 0, 0, 2], [10, 0, 0, 9]], peer := [[10, 0, 0, 1]], ports := [8805], answers := [askedFrom, askedAt] }
  broken := { source := askedAt, target := ⟨[10, 0, 0, 1], 8805⟩, own := [[10, 0, 0, 2], [10, 0, 0, 9]], peer := [[10, 0, 0, 1]], ports := [8805], answers := [askedFrom, askedAt] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseSwapsThePorts.watch : Watch responseSwapsThePorts where read := observe messagesCarried

/-- A Request goes from an IP address of its sender to an IP address of the peer. -/
abbrev requestGoesBetweenTheTwoEntities : Rule MessageCarried where
  sources := [⟨"29.244", "4.3.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.answers = []
  demands x := x.source.address ∈ x.own ∧ x.target.address ∈ x.peer
  respected := { source := askedFrom, target := askedAt, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000] }
  broken := { source := askedFrom, target := ⟨[10, 0, 0, 7], 8805⟩, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestGoesBetweenTheTwoEntities.watch : Watch requestGoesBetweenTheTwoEntities where read := observe messagesCarried

/-- A Request about a PFCP session that exists goes to the IP address at which the peer said, in its F-SEID, that it expects it. -/
abbrev requestGoesWhereItIsExpected : Rule MessageCarried where
  sources := [⟨"29.244", "4.3.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.answers = [] ∧ x.expectedAt.isSome = true
  demands x := x.expectedAt = some x.target.address
  respected := { source := askedFrom, target := askedAt, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000], expectedAt := some [10, 0, 0, 2] }
  broken := { source := askedFrom, target := askedAt, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000], expectedAt := some [10, 0, 0, 9] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestGoesWhereItIsExpected.watch : Watch requestGoesWhereItIsExpected where read := observe messagesCarried

/-- A Response goes to the source IP address of its Request, and leaves from the destination IP address of this Request, even if the sender has others. -/
abbrev responseSwapsTheAddresses : Rule MessageCarried where
  sources := [⟨"29.244", "4.3.3"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := x.answers ≠ []
  demands x := x.answers.map (·.address) = [x.target.address, x.source.address]
  respected := { source := askedAt, target := askedFrom, own := [[10, 0, 0, 2], [10, 0, 0, 9]], peer := [[10, 0, 0, 1]], ports := [8805], answers := [askedFrom, askedAt] }
  broken := { source := ⟨[10, 0, 0, 9], 8805⟩, target := askedFrom, own := [[10, 0, 0, 2], [10, 0, 0, 9]], peer := [[10, 0, 0, 1]], ports := [8805], answers := [askedFrom, askedAt] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseSwapsTheAddresses.watch : Watch responseSwapsTheAddresses where read := observe messagesCarried

/-! ## The address for the requests of a session -/

/-- A function selects the IP address at which it expects the requests of a PFCP session. `changes`: the session exists and had another one. `selected`: the address, when the node says it. `told`: the one that it gave to its peer, in the F-SEID.
From: 29.244 4.3.2 -/
structure SessionAddress where
  changes : Bool := false
  selected : Option Octets := none
  told : Option Octets
deriving DecidableEq
/-- The first IP address in an F-SEID: IPv4 (bit 2), or else IPv6 (bit 1). -/
def addressOfFseid (o : Octets) : Option Octets :=
  let a := o.drop 9
  if bitOf o 1 2 && 4 ≤ a.length then some (a.take 4) else if bitOf o 1 1 && 16 ≤ a.length then some (a.take 16) else none
def sessionAddresses (s : PfcpStep) : List SessionAddress := match s.happens with
  | .passes m _ => if m.message.is .sessionEstablishmentRequest || m.message.is .sessionEstablishmentResponse && m.message.accepts then [{ told := (m.message.element 57).bind addressOfFseid }] else []
  | .acts _ (.selectsItsAddress c a told) => [⟨c, some a, told⟩]
  | _ => []

/-- While a PFCP session is established, each of the two functions selects the IP address at which it expects the next Requests of the session, and gives it to the other one. One that it changes later is given too. -/
abbrev sessionAddressIsTold : Rule SessionAddress where
  sources := [⟨"29.244", "4.3.2"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies _ := True
  demands x := x.told.isSome = true ∧ ∀ a ∈ x.selected, x.told = some a
  respected := { told := some [10, 0, 0, 1] }
  broken := { selected := some [10, 0, 0, 1], told := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionAddressIsTold.watch : Watch sessionAddressIsTold where read := observe sessionAddresses

/-- Each of the two functions may change this address later, in a PFCP Session Modification procedure. -/
abbrev sessionAddressMayChange : Rule SessionAddress where
  sources := [⟨"29.244", "4.3.2"⟩]
  strength := .may
  actors := ["CP function", "UP function"]
  applies x := x.changes = true
  demands x := x.selected.isSome = true ∧ x.told = x.selected
  respected := { changes := true, selected := some [10, 0, 0, 9], told := some [10, 0, 0, 9] }
  broken := { changes := true, selected := some [10, 0, 0, 9], told := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionAddressMayChange.watch : Watch sessionAddressMayChange where read := observe sessionAddresses

end FiveG.Pfcp
