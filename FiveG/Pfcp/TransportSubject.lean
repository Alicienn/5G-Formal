import FiveG.Pfcp.Transport
import FiveG.Pfcp.RulePairs

/-! The transport of PFCP (29.244 4) held together, with the pairs that no example settles. -/
namespace FiveG.Pfcp

def tells (node : String) (a : TransportAct) (n : Nat) : Event := FiveG.Gtpu.say n (n * 1000) node a

/-- An SMF and a UPF say what carries their packets; the SMF sets up a session and gives its address, asks for a change from the same port, and gives another address; between two other functions the operator does without Ethernet. -/
def transportScenario : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "smf" (.supports .pfcpOverIpv4 true), does "smf" (.supports .pfcpOverIpv6 true), does "upf" (.supports .userPlaneIpv4 true), does "upf" (.supports .userPlaneIpv6 true),
  tells "smf" (.usesStack { layers := [.pfcp, .udp, .ip] }), tells "upf" (.usesStack { userPlane := true, layers := [.gtpu, .udp, .ip] }), tells "upf" (.usesStack { layers := [.pfcp, .udp, .ip], ethernet := false, otherLayer2 := true }),
  establish 1 7 [pdr 1 9 [fromSide 0, chosenAs 1] [farId 1], far 1 2 [group 4 [towards 1]]], tells "smf" (.selectsItsAddress false [10, 0, 0, 1] (some [10, 0, 0, 1])),
  tells "smf" (.sendsBetween { source := askedFrom, target := askedAt, own := [[10, 0, 0, 1]], peer := [[10, 0, 0, 2]], ports := [40000] }), established 1 7 9,
  tells "upf" (.sendsBetween { source := askedAt, target := askedFrom, own := [[10, 0, 0, 2], [10, 0, 0, 9]], peer := [[10, 0, 0, 1]], ports := [8805], answers := [askedFrom, askedAt] }),
  modify 2 9 [ie 57 [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 3]], tells "smf" (.selectsItsAddress true [10, 0, 0, 3] (some [10, 0, 0, 3])),
  tells "smf" (.sendsBetween { source := askedFrom, target := ⟨[10, 0, 0, 9], 8805⟩, own := [[10, 0, 0, 1], [10, 0, 0, 3]], peer := [[10, 0, 0, 2], [10, 0, 0, 9]], ports := [40000], expectedAt := some [10, 0, 0, 9] }), modified 2 7])

def transportSubject : Subject where
  title := "PFCP: protocols, addresses and ports"
  members := [⟨controlPlaneStack.watch⟩, ⟨userPlaneStack.watch⟩, ⟨ethernetIsUsual.watch⟩, ⟨operatorMayUseAnotherLayer2.watch⟩, ⟨bothIpVersionsAreSupported.watch⟩,
    ⟨requestGoesToThePort.watch⟩, ⟨requestLeavesFromALocalPort.watch⟩, ⟨responseSwapsThePorts.watch⟩, ⟨requestGoesBetweenTheTwoEntities.watch⟩, ⟨requestGoesWhereItIsExpected.watch⟩,
    ⟨responseSwapsTheAddresses.watch⟩, ⟨sessionAddressIsTold.watch⟩, ⟨sessionAddressMayChange.watch⟩]
  scenario := transportScenario
  together := Or.inr (by decide +kernel)

/-! ## Pairs -/

def userPlane_anotherLayer2 : Agree userPlaneStack operatorMayUseAnotherLayer2 := ⟨{ userPlane := true, layers := [.gtpu, .udp, .ip], ethernet := false, otherLayer2 := true }, by decide +kernel⟩

theorem planes_differ : Apart controlPlaneStack userPlaneStack := ⟨fun _ h k => no_bool k.1 h⟩
theorem ethernet_another : Apart ethernetIsUsual operatorMayUseAnotherLayer2 := ⟨fun _ h k => no_bool k h⟩
theorem port_responsePorts : Apart requestGoesToThePort responseSwapsThePorts := ⟨fun _ h k => k h⟩
theorem port_responseAddresses : Apart requestGoesToThePort responseSwapsTheAddresses := ⟨fun _ h k => k h⟩
theorem local_responsePorts : Apart requestLeavesFromALocalPort responseSwapsThePorts := ⟨fun _ h k => k h⟩
theorem local_responseAddresses : Apart requestLeavesFromALocalPort responseSwapsTheAddresses := ⟨fun _ h k => k h⟩
theorem entities_responsePorts : Apart requestGoesBetweenTheTwoEntities responseSwapsThePorts := ⟨fun _ h k => k h⟩
theorem entities_responseAddresses : Apart requestGoesBetweenTheTwoEntities responseSwapsTheAddresses := ⟨fun _ h k => k h⟩
theorem expected_responsePorts : Apart requestGoesWhereItIsExpected responseSwapsThePorts := ⟨fun _ h k => k h.1⟩
theorem expected_responseAddresses : Apart requestGoesWhereItIsExpected responseSwapsTheAddresses := ⟨fun _ h k => k h.1⟩
theorem features_ip : Apart featuresAreOptional bothIpVersionsAreSupported := ⟨fun _ h k => in_neither (optional_among h) k (by decide)⟩
theorem supported_ip : Apart controlParametersSupported bothIpVersionsAreSupported := ⟨fun _ h k => in_neither (supported_among h) k (by decide)⟩
theorem loss_ip : Apart lossSupported bothIpVersionsAreSupported := ⟨fun _ h k => in_neither (List.mem_singleton.mpr h.2.2) k (by decide)⟩
theorem mandatory_ip : Apart mandatoryCapabilitiesSupported bothIpVersionsAreSupported := ⟨fun _ h k => in_neither (mandatory_among h) k (by decide)⟩
theorem byUp_ip : Apart setupByUpMayBeSupported bothIpVersionsAreSupported := ⟨fun _ h k => in_neither (List.mem_singleton.mpr h) k (by decide)⟩
theorem optimization_ip : Apart pdiOptimizationShouldBeSupported bothIpVersionsAreSupported := ⟨fun _ h k => in_neither (List.mem_singleton.mpr h) k (by decide)⟩

end FiveG.Pfcp
