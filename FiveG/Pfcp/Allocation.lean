import FiveG.Pfcp.ControlInformation
import FiveG.Pfcp.DataForwarding

/-! F-TEIDs, and UE IP addresses and prefixes: which function allocates them, how the CP function asks for them, and when they are free again (29.244 5.5, 5.14, 5.21). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Reading -/

/-- The PDI of a PDR, or a Traffic Endpoint, that a message creates or updates, or that a response returns. `kind`: 1 for a PDR, 127 for a Traffic Endpoint. `update`: it existed before.
From: 29.244 5.5.3, 29.244 5.21.3.1 -/
structure Detection where
  kind : Nat
  id : Nat
  update : Bool
  elements : Elements
deriving DecidableEq
/-- What a request creates or updates. An Update PDR without PDI changes nothing here. -/
def detectionsAsked (l : Elements) : List Detection := l.filterMap fun (t, o) =>
  let e := elementsOf o
  if t == 1 || t == 9 then (e.first 2).map fun p => ⟨1, number ((e.first 56).getD []), t == 9, elementsOf p⟩
  else if t == 127 || t == 129 then some ⟨127, number ((e.first 131).getD []), t == 129, e⟩ else none
/-- What a response returns: Created PDR, Updated PDR, Created Traffic Endpoint. -/
def detectionsReturned (l : Elements) : List Detection := l.filterMap fun (t, o) =>
  let e := elementsOf o
  if t == 8 || t == 256 then some ⟨1, number ((e.first 56).getD []), t == 256, e⟩ else if t == 128 then some ⟨127, number ((e.first 131).getD []), false, e⟩ else none
/-- The CHOOSE bit of an F-TEID, and its CHOOSE ID when the CHOOSE ID bit is 1. -/
def choosesFteid (o : Octets) : Bool := bitOf o 1 3
def chooseIdOf (o : Octets) : Option Nat := if bitOf o 1 3 && bitOf o 1 4 then some (o.getD 1 0).toNat else none
/-- The F-TEID for redundant transmission in the Redundant Transmission Detection Parameters. -/
def Detection.redundantFteids (d : Detection) : List Octets := (d.elements.contents 255).flatMap fun o => (elementsOf o).contents 21

/-- A UE IP Address IE. `chooses4`, `chooses6`: the CHOOSE flags. `delegation`: the IPv6 Prefix Delegation Bits, when the IPv6D flag is 1; `length`: the IPv6 Prefix Length, when the IP6PL flag is 1.
From: 29.244 8.2.62, 29.244 5.14 -/
structure UeAddress where
  ipv4 : Option Octets := none
  ipv6 : Option Octets := none
  chooses4 : Bool := false
  chooses6 : Bool := false
  delegation : Option Nat := none
  length : Option Nat := none
deriving DecidableEq
def readUeAddress (o : Octets) : UeAddress :=
  let v4 := bitOf o 1 2; let v6 := bitOf o 1 1; let d := bitOf o 1 4
  let a := o.drop 1; let b := if v4 then a.drop 4 else a; let c := if v6 then b.drop 16 else b; let e := if d then c.drop 1 else c
  { ipv4 := if v4 then some (a.take 4) else none, ipv6 := if v6 then some (b.take 16) else none, chooses4 := bitOf o 1 5, chooses6 := bitOf o 1 6
    delegation := if d then some (c.getD 0 0).toNat else none, length := if bitOf o 1 7 then some (e.getD 0 0).toNat else none }
def UeAddress.chooses (x : UeAddress) : Bool := x.chooses4 || x.chooses6
def UeAddress.given (x : UeAddress) : List Octets := x.ipv4.toList ++ x.ipv6.toList
def Detection.addresses (d : Detection) : List UeAddress := (d.elements.contents 93).map readUeAddress
def restores (m : Message) : Bool := m.is .sessionEstablishmentRequest && m.all.bit 186 1

/-! ## F-TEIDs: the request -/

/-- A Local F-TEID in a PDR or Traffic Endpoint that a CP function creates, also one for redundant transmission. `chooses`: the CHOOSE flag is 1. `known`: the UP function had returned this F-TEID for the session. `restoration`: the request restores a PFCP session (RESTI).
From: 29.244 5.5.1, 29.244 5.5.3 -/
structure FteidAsked where
  chooses : Bool
  known : Bool := false
  restoration : Bool := false
deriving DecidableEq
def fteidsAsked (s : PfcpStep) : List FteidAsked := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else
    let had := ((s.before.contentFor m).map (·.fteids)).getD []
    ((detectionsAsked m.message.all).filter (!·.update)).flatMap fun d => (d.elements.contents 21 ++ d.redundantFteids).map fun o => ⟨choosesFteid o, had.contains o, restores m.message⟩
  | _ => []

/-- Only the UP function allocates F-TEIDs: in the Local F-TEID of a PDR or Traffic Endpoint to create, and in the one for redundant transmission, the CP function sets the CHOOSE flag. An F-TEID that the UP function had allocated is not a new one, and a restoration brings existing ones. -/
abbrev fteidIsAskedOfTheUpFunction : Rule FteidAsked where
  sources := [⟨"29.244", "5.5.1"⟩, ⟨"29.244", "5.5.3"⟩, ⟨"29.244", "7.5.2.2"⟩, ⟨"29.244", "7.5.2.7"⟩, ⟨"29.244", "7.5.4.13"⟩, ⟨"23.501", "5.8.2.3.1"⟩, ⟨"23.501", "5.8.2.3.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.known = false ∧ x.restoration = false
  demands x := x.chooses = true
  respected := { chooses := true }
  broken := { chooses := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fteidIsAskedOfTheUpFunction.watch : Watch fteidIsAskedOfTheUpFunction where read := observe fteidsAsked

/-- The answer to a request that brings, for a PDR or Traffic Endpoint to create, an F-TEID that the UP function has not allocated in this session, and in which nothing else is known to be wrong.
From: 29.244 5.5.1 -/
structure CpAllocationAnswered where
  restoration : Bool
  cause : Nat
deriving DecidableEq
def cpAllocationsAnswered (s : PfcpStep) : List CpAllocationAnswered := match s.happens with
  | .passes r (some q) => if !isRequest q.message then [] else
    let content := s.before.contentFor q
    let had := (content.map (·.fteids)).getD []
    let given := (detectionsAsked q.message.all).any fun d => !d.update && (d.elements.contents 21 ++ d.redundantFteids).any fun o => !choosesFteid o && !had.contains o
    let fine := s.before.associated r.source r.target && (missingMandatory q.message).isNone && (q.message.is .sessionEstablishmentRequest || content.isSome)
    if given && fine then r.message.cause.toList.map (⟨restores q.message, ·⟩) else []
  | _ => []

/-- The UP function rejects a request to create a PDR with an F-TEID allocated by the CP function, with the cause "Invalid F-TEID allocation option", 71. -/
abbrev cpAllocationIsRefused : Rule CpAllocationAnswered where
  sources := [⟨"29.244", "5.5.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.restoration = false
  demands x := x.cause = 71
  respected := ⟨false, 71⟩
  broken := ⟨false, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpAllocationIsRefused.watch : Watch cpAllocationIsRefused where read := observe cpAllocationsAnswered

/--  -/
abbrev restorationKeepsItsFteids : Rule CpAllocationAnswered where
  sources := [⟨"29.244", "5.5.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.restoration = true
  demands x := x.cause ≠ 71
  respected := ⟨true, 1⟩
  broken := ⟨true, 71⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationKeepsItsFteids.watch : Watch restorationKeepsItsFteids where read := observe cpAllocationsAnswered

/-! ## One allocation for several PDRs -/

/-- PDRs of one request for which a CP function asks the same F-TEID, or the same UE IP address or prefix. `byEndpoint`: with a Traffic Endpoint that they name; otherwise with the same CHOOSE ID, or, for an address, with the CHOOSE flags in each PDR. `pdrs`: how many. `optimization`: the UP function announced PDIU. `repeated`: one that names the endpoint has the element itself too.
From: 29.244 5.5.3, 29.244 5.21.3.1 -/
structure SharedAllocation where
  what : Allocated
  byEndpoint : Bool
  pdrs : Nat
  optimization : Option Bool := none
  repeated : Bool := false
deriving DecidableEq
def sharedAllocations (s : PfcpStep) : List SharedAllocation := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else
    let all := detectionsAsked m.message.all
    let pdrs := all.filter (·.kind == 1)
    let ids := ((pdrs.filter (!·.update)).flatMap fun d => d.elements.contents 21).filterMap chooseIdOf
    let distinct := ids.foldl (fun t x => if t.contains x then t else t ++ [x]) []
    let asking := (pdrs.filter fun d => d.addresses.any (·.chooses)).length
    let feature := s.before.upAnnounces m.source m.target .pdiOptimization
    distinct.map (fun i => ⟨.fteid, false, ids.count i, feature, false⟩) ++ (if asking == 0 then [] else [⟨.ueAddress, false, asking, feature, false⟩])
      ++ (all.filter (·.kind == 127)).flatMap fun e =>
        let users := pdrs.filter fun d => (d.elements.contents 131).any (number · == e.id)
        (if !e.update && (e.elements.contents 21).any choosesFteid then [⟨.fteid, true, users.length, feature, users.any fun d => (d.elements.first 21).isSome⟩] else [])
          ++ (if e.addresses.any (·.chooses) then [⟨.ueAddress, true, users.length, feature, users.any fun d => (d.elements.first 93).isSome⟩] else [])
  | _ => []

/-- The CP function may ask, in one request, the same F-TEID for several PDRs to create, with the CHOOSE flag and the same CHOOSE ID in each; it may ask the same UE IP address or prefix for several PDRs to create or to modify, with the CHOOSE flags in each; or, if the UP function announced the PDI optimization, it may ask either for a Traffic Endpoint that all these PDRs name. -/
abbrev severalPdrsMayShareAnAllocation : Rule SharedAllocation where
  sources := [⟨"29.244", "5.5.3"⟩, ⟨"29.244", "5.21.3.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := 2 ≤ x.pdrs
  respected := ⟨.fteid, true, 2, some true, false⟩
  broken := ⟨.fteid, true, 1, some true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalPdrsMayShareAnAllocation.watch : Watch severalPdrsMayShareAnAllocation where read := observe sharedAllocations

/-- The CP function asks for an F-TEID or a UE IP address with a Traffic Endpoint only if the UP function announced the PDI optimization; the Local F-TEID is then only in the Traffic Endpoint, not in the PDRs that name it. -/
abbrev sharingByEndpointNeedsTheFeature : Rule SharedAllocation where
  sources := [⟨"29.244", "5.5.3"⟩, ⟨"29.244", "5.21.3.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.byEndpoint = true ∧ x.optimization.isSome = true
  demands x := x.optimization = some true ∧ (x.what = .fteid → x.repeated = false)
  respected := ⟨.fteid, true, 2, some true, false⟩
  broken := ⟨.fteid, true, 2, some false, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharingByEndpointNeedsTheFeature.watch : Watch sharingByEndpointNeedsTheFeature where read := observe sharedAllocations

/-! ## What the UP function returns -/

/-- What a request asked the UP function to allocate, and the success response to it. `asked`: the PDRs and Traffic Endpoints, by kind and ID, with their CHOOSE ID; `returned`: those of the response that have the thing, with its value.
From: 29.244 5.5.3, 29.244 5.21.3.1 -/
structure AllocationReturned where
  what : Allocated
  asked : List (Nat × Nat × Option Nat)
  returned : List (Nat × Nat × Octets)
deriving DecidableEq
def AllocationReturned.valueFor (x : AllocationReturned) (a : Nat × Nat × Option Nat) : Option Octets := (x.returned.find? fun r => r.1 == a.1 && r.2.1 == a.2.1).map (·.2.2)
def allocationsReturned (s : PfcpStep) : List AllocationReturned := match s.happens with
  | .passes r (some q) => if !isRequest q.message || r.message.cause != some 1 then [] else
    let asked := detectionsAsked q.message.all; let given := detectionsReturned r.message.all
    let of (what : Allocated) (ask : Detection → List Octets) (give : Detection → Option Octets) : List AllocationReturned :=
      let l := asked.filterMap fun d => (ask d).head?.map fun o => (d.kind, d.id, if what == .ueAddress then none else chooseIdOf o)
      if l.isEmpty then [] else [⟨what, l, given.filterMap fun d => (give d).map fun o => (d.kind, d.id, o)⟩]
    let plain (o : Octets) : Bool := !choosesFteid o && (bitOf o 1 1 || bitOf o 1 2)
    let hasBoth (d : Detection) := asked.any fun a => a.kind == d.kind && a.id == d.id && (a.elements.contents 21).any choosesFteid
    of .fteid (fun d => (d.elements.contents 21).filter choosesFteid) (fun d => (d.elements.first 21).filter plain)
      ++ of .redundantFteid (fun d => d.redundantFteids.filter choosesFteid) (fun d => ((d.elements.contents 21)[if hasBoth d then 1 else 0]?).filter plain)
      ++ of .ueAddress (fun d => (d.elements.contents 93).filter fun o => (readUeAddress o).chooses) (fun d => (d.elements.contents 93).find? fun o => !(readUeAddress o).given.isEmpty)
  | _ => []

/-- When the PDRs and Traffic Endpoints are created or modified successfully, the UP function returns, for each of those for which it was asked to allocate an F-TEID, one for redundant transmission, or a UE IP address or prefix, what it has assigned. -/
abbrev whatWasAllocatedIsReturned : Rule AllocationReturned where
  sources := [⟨"29.244", "5.5.3"⟩, ⟨"29.244", "5.21.3.1"⟩, ⟨"29.244", "5.2.1A.2"⟩, ⟨"29.244", "5.24.2.2"⟩, ⟨"29.244", "5.31.2"⟩, ⟨"23.501", "5.8.2.3.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := ∀ a ∈ x.asked, (x.valueFor a).isSome = true
  respected := ⟨.fteid, [(1, 2, some 5), (1, 4, some 5)], [(1, 2, [1, 0, 0, 0, 6, 10, 0, 0, 2]), (1, 4, [1, 0, 0, 0, 6, 10, 0, 0, 2])]⟩
  broken := ⟨.fteid, [(1, 2, some 5), (1, 4, some 5)], [(1, 2, [1, 0, 0, 0, 6, 10, 0, 0, 2])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def whatWasAllocatedIsReturned.watch : Watch whatWasAllocatedIsReturned where read := observe allocationsReturned

/-- PDRs created in one request with the same CHOOSE ID get the same F-TEID. -/
abbrev sameChooseIdGetsTheSameFteid : Rule AllocationReturned where
  sources := [⟨"29.244", "5.5.3"⟩, ⟨"29.244", "8.2.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.what ∈ [.fteid, .redundantFteid]
  demands x := ∀ a ∈ x.asked, ∀ b ∈ x.asked, a.2.2.isSome = true ∧ a.2.2 = b.2.2 → ∀ v ∈ x.valueFor a, ∀ w ∈ x.valueFor b, v = w
  respected := ⟨.fteid, [(1, 2, some 5), (1, 4, some 5)], [(1, 2, [1, 0, 0, 0, 6, 10, 0, 0, 2]), (1, 4, [1, 0, 0, 0, 6, 10, 0, 0, 2])]⟩
  broken := ⟨.fteid, [(1, 2, some 5), (1, 4, some 5)], [(1, 2, [1, 0, 0, 0, 6, 10, 0, 0, 2]), (1, 4, [1, 0, 0, 0, 7, 10, 0, 0, 2])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameChooseIdGetsTheSameFteid.watch : Watch sameChooseIdGetsTheSameFteid where read := observe allocationsReturned

def allocationsFreed (s : PfcpStep) : List AllocationFreed := match s.happens with
  | .acts _ (.frees x) => [x]
  | _ => []

/-- When a PFCP session is deleted, or a Traffic Endpoint is removed, the UP function frees the F-TEIDs, and the UE IP addresses and prefixes, that were assigned to it. When a PDR is removed, it frees those of the PDR if no other PDR has them. -/
abbrev removalFreesTheAllocation : Rule AllocationFreed where
  sources := [⟨"29.244", "5.5.3"⟩, ⟨"29.244", "5.21.3.1"⟩, ⟨"23.501", "5.8.2.2.1"⟩, ⟨"23.501", "5.8.2.3.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.freed = true ↔ x.assignedTo ≠ .pdr ∨ x.stillUsed = false
  respected := ⟨.fteid, .pdr, false, true⟩
  broken := ⟨.fteid, .pdr, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removalFreesTheAllocation.watch : Watch removalFreesTheAllocation where read := observe allocationsFreed

/-! ## UE IP addresses: which kinds, and who allocates -/

/-- A PDI or Traffic Endpoint, of a request, that has a UE IP Address. `distinct`: how many different IPv4 addresses, or IPv6 prefixes, whichever is more, the session has with this request. `instanceNamed`: it has a Network Instance; `poolNamed`: a UE IP Address Pool Identity. `allocates`, `lengths`: the UP function announced UEIP, IP6PL.
From: 29.244 5.14, 29.244 5.21.1, 29.244 5.21.3.1 -/
structure AddressesAsked where
  addresses : List UeAddress
  distinct : Nat := 1
  instanceNamed : Bool := false
  poolNamed : Bool := false
  allocates : Bool := false
  lengths : Bool := false
deriving DecidableEq
def distinctCount (l : List Octets) : Nat := (l.foldl (fun t x => if t.contains x then t else x :: t) []).length
def addressesAsked (s : PfcpStep) : List AddressesAsked := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else match s.before.upAnnounces m.source m.target .addressAllocation, s.before.upAnnounces m.source m.target .prefixLengths with
    | some a, some l =>
      let rules := ((s.before.contentFor m).map fun c => rulesAfter c.rules m.message.all).getD (rulesBy (·.create) m.message.all)
      let every := (rules.flatMap fun r => if r.kind == 1 then ((elementsOf ((r.elements.first 2).getD [])).contents 93) else if r.kind == 127 then r.elements.contents 93 else []).map readUeAddress
      let n := max (distinctCount (every.filterMap (·.ipv4))) (distinctCount (every.filterMap (·.ipv6)))
      (detectionsAsked m.message.all).filterMap fun d => if d.addresses.isEmpty then none else some ⟨d.addresses, n, (d.elements.first 22).isSome, (d.elements.first 177).isSome, a, l⟩
    | _, _ => []
  | _ => []

/-- The CP function gives an IPv6 Prefix Length, with the IP6PL flag, only if the UP function announced the IP6PL feature. -/
abbrev prefixLengthNeedsTheFeature : Rule AddressesAsked where
  sources := [⟨"29.244", "5.14"⟩, ⟨"29.244", "5.21.1"⟩, ⟨"29.244", "5.21.3.1"⟩, ⟨"29.244", "8.2.62"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := ∃ a ∈ x.addresses, a.length.isSome = true
  demands x := x.lengths = true
  respected := { addresses := [{ chooses6 := true, length := some 128 }, { chooses6 := true, delegation := some 4 }], distinct := 2, instanceNamed := true, poolNamed := true, allocates := true, lengths := true }
  broken := { addresses := [{ chooses6 := true, length := some 128 }], instanceNamed := true, allocates := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixLengthNeedsTheFeature.watch : Watch prefixLengthNeedsTheFeature where read := observe addressesAsked

/--  -/
abbrev severalAddressesNeedTheFeature : Rule AddressesAsked where
  sources := [⟨"29.244", "5.21.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := 2 ≤ x.addresses.length ∨ 2 ≤ x.distinct
  demands x := x.lengths = true
  respected := { addresses := [{ chooses6 := true, length := some 128 }, { chooses6 := true, delegation := some 4 }], distinct := 2, instanceNamed := true, poolNamed := true, allocates := true, lengths := true }
  broken := { addresses := [{ chooses6 := true }, { chooses6 := true, delegation := some 4 }], instanceNamed := true, allocates := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalAddressesNeedTheFeature.watch : Watch severalAddressesNeedTheFeature where read := observe addressesAsked

/-- If the UPF announced the IP6PL feature, more than one UE IP address may be assigned to a PDU session. -/
abbrev severalAddressesMayBeAssigned : Rule AddressesAsked where
  sources := [⟨"29.244", "5.21.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.lengths = true
  demands x := 2 ≤ x.addresses.length ∨ 2 ≤ x.distinct
  respected := { addresses := [{ chooses6 := true, length := some 128 }, { chooses6 := true, delegation := some 4 }], distinct := 2, instanceNamed := true, poolNamed := true, allocates := true, lengths := true }
  broken := { addresses := [{ chooses6 := true }], instanceNamed := true, allocates := true, lengths := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalAddressesMayBeAssigned.watch : Watch severalAddressesMayBeAssigned where read := observe addressesAsked

/-- The CP function asks the UP function to allocate a UE IP address or prefix, with the CHOOSE flags, only if the UP function announced the UEIP feature; and it includes the Network Instance, which tells the pool. -/
abbrev allocationByUpIsAskedWithItsPool : Rule AddressesAsked where
  sources := [⟨"29.244", "5.14"⟩, ⟨"29.244", "5.21.1"⟩, ⟨"29.244", "5.21.3.1"⟩, ⟨"29.244", "7.5.2.2"⟩, ⟨"29.244", "7.5.2.7"⟩, ⟨"23.501", "5.8.2.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := ∃ a ∈ x.addresses, a.chooses = true
  demands x := x.allocates = true ∧ x.instanceNamed = true
  respected := { addresses := [{ chooses6 := true, length := some 128 }, { chooses6 := true, delegation := some 4 }], distinct := 2, instanceNamed := true, poolNamed := true, allocates := true, lengths := true }
  broken := { addresses := [{ chooses4 := true }], allocates := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationByUpIsAskedWithItsPool.watch : Watch allocationByUpIsAskedWithItsPool where read := observe addressesAsked

/-- The CP function may include the UE IP Address Pool Identity from which the UP function has to allocate. -/
abbrev poolIdentityMayBeNamed : Rule AddressesAsked where
  sources := [⟨"29.244", "5.21.3.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := ∃ a ∈ x.addresses, a.chooses = true
  demands x := x.poolNamed = true
  respected := { addresses := [{ chooses6 := true, length := some 128 }, { chooses6 := true, delegation := some 4 }], distinct := 2, instanceNamed := true, poolNamed := true, allocates := true, lengths := true }
  broken := { addresses := [{ chooses4 := true }], instanceNamed := true, allocates := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poolIdentityMayBeNamed.watch : Watch poolIdentityMayBeNamed where read := observe addressesAsked

/-- An IPv6 prefix that a CP function wants, and the UE IP Address IEs of its last request.
From: 29.244 5.14, 29.244 5.21.3.1 -/
structure PrefixProvisioned where
  plan : PrefixPlan
  lengths : Bool
  addresses : List UeAddress
deriving DecidableEq
def prefixesProvisioned (s : PfcpStep) : List PrefixProvisioned := match s.happens with
  | .acts n (.wantsPrefix p) => match (s.before.node n).lastSent with
    | some m => [⟨p, (s.before.upAnnounces m.source m.target .prefixLengths).getD false, (detectionsAsked m.message.all).flatMap (·.addresses)⟩]
    | none => []
  | _ => []
/-- The UE IP Address says which IPv6 prefix is wanted from whom: with CHOOSE IPV6 from the UP function, otherwise with the prefix. -/
def UeAddress.answers (a : UeAddress) (p : PrefixPlan) : Bool := if p.byUp then a.chooses6 else a.ipv6.isSome

/-- For IPv6 prefix delegation, the CP function provisions a UE IP Address, in the PDI of a PDR or in a Traffic Endpoint to create or update, for a prefix shorter than /64 that it assigns itself or asks of the UP function. It has either the IPv6D flag with the IPv6 Prefix Delegation Bits, counted from /64, or, if the UP function supports the IP6PL feature, the IP6PL flag with the IPv6 Prefix Length. The field says the length that the CP function wants, or 0 when the UP function determines it. -/
abbrev delegatedPrefixIsProvisioned : Rule PrefixProvisioned where
  sources := [⟨"29.244", "5.14"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.plan.delegation = true
  demands x := (∀ l ∈ x.plan.length, l < 64) ∧ (x.plan.length = none → x.plan.byUp = true) ∧ ∃ a ∈ x.addresses, a.answers x.plan = true ∧
        (a.delegation = some ((x.plan.length.map (64 - ·)).getD 0) ∧ a.length = none ∨ x.lengths = true ∧ a.length = some (x.plan.length.getD 0) ∧ a.delegation = none)
  respected := ⟨⟨true, true, some 60⟩, true, [{ chooses6 := true, delegation := some 4 }]⟩
  broken := ⟨⟨true, true, some 60⟩, true, [{ chooses6 := true, delegation := some 0 }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delegatedPrefixIsProvisioned.watch : Watch delegatedPrefixIsProvisioned where read := observe prefixesProvisioned

/-- When the UP function is to assign an IPv6 prefix that is neither the default /64 nor for prefix delegation, and it announced the IP6PL feature, the UE IP Address indicates the prefix length. -/
abbrev otherPrefixLengthIsIndicated : Rule PrefixProvisioned where
  sources := [⟨"29.244", "5.21.3.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.plan.delegation = false ∧ x.plan.byUp = true ∧ x.lengths = true ∧ x.plan.length.isSome = true ∧ x.plan.length ≠ some 64
  demands x := ∃ a ∈ x.addresses, a.chooses6 = true ∧ a.length = x.plan.length
  respected := ⟨⟨false, true, some 128⟩, true, [{ chooses6 := true, length := some 128 }]⟩
  broken := ⟨⟨false, true, some 128⟩, true, [{ chooses6 := true }]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPrefixLengthIsIndicated.watch : Watch otherPrefixLengthIsIndicated where read := observe prefixesProvisioned

/-- The UE IP addresses and prefixes that a function has assigned to a PDR or Traffic Endpoint, and those that its next message gives for it. `side`: which function.
From: 29.244 5.21.2.1, 29.244 5.21.3.1 -/
structure AddressListGiven where
  side : Side
  assigned : List Octets
  given : List Octets
deriving DecidableEq
def addressListsGiven (s : PfcpStep) : List AddressListGiven := match s.happens with
  | .passes m q => match (s.before.node m.source).assigned with
    | none => []
    | some all =>
      let given (l : List Detection) : List Octets := (l.flatMap (·.addresses)).flatMap (·.given)
      if isRequest m.message then
        let l := detectionsAsked m.message.all
        if l.any fun d => d.addresses.any (·.chooses) then [] else [⟨.cp, all, given l⟩]
      else if q.any (isRequest ·.message) && m.message.cause == some 1 then [⟨.up, all, given (detectionsReturned m.message.all)⟩] else []
  | _ => []

/-- The function that allocates the UE IP addresses always gives the full list of those that it has assigned: the CP function in the PDI or in the Create or Update Traffic Endpoint, the UP function in its response to the establishment or the modification of the session. -/
abbrev fullListOfAddressesIsGiven : Rule AddressListGiven where
  sources := [⟨"29.244", "5.21.2.1"⟩, ⟨"29.244", "5.21.3.1"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF", "UPF"]
  applies _ := True
  demands x := (∀ a ∈ x.assigned, a ∈ x.given) ∧ ∀ a ∈ x.given, a ∈ x.assigned
  respected := ⟨.up, [[10, 45, 0, 2], [10, 45, 0, 3]], [[10, 45, 0, 2], [10, 45, 0, 3]]⟩
  broken := ⟨.up, [[10, 45, 0, 2], [10, 45, 0, 3]], [[10, 45, 0, 3]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullListOfAddressesIsGiven.watch : Watch fullListOfAddressesIsGiven where read := observe addressListsGiven

/-- Which function allocates the UE IP addresses. `configured`: the one that the configuration of the network says. `upSupports`: the UP function announced UEIP. `smfSet`: it announced SSET or MPAS.
From: 29.244 5.21.1 -/
structure AllocatorChosen where
  upSupports : Bool
  smfSet : Bool
  configured : Side
  used : Side
deriving DecidableEq
def allocatorsChosen (s : PfcpStep) : List AllocatorChosen := match s.happens with
  | .acts n (.allocatorIs c u) => match (s.before.node n).lastSent.or (s.before.node n).lastReceived with
    | some m => match s.before.featuresOf .up m.source m.target with
      | some f => [⟨upHas f .addressAllocation, upHas f .smfSetSessions || upHas f .smfSetAssociations, c, u⟩]
      | none => []
    | none => []
  | _ => []

/-- If the UP function announced the allocation of UE IP addresses, the CP function determines from the configuration of the network which function allocates; the SMFs of a set may decide, with SSET or MPAS, that it is the CP function. If the UP function did not announce it, the CP function allocates. -/
abbrev allocatorIsChosenByConfiguration : Rule AllocatorChosen where
  sources := [⟨"29.244", "5.21.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := if x.upSupports = true then x.used = x.configured ∨ x.smfSet = true ∧ x.used = .cp else x.used = .cp
  respected := ⟨true, true, .cp, .cp⟩
  broken := ⟨true, false, .cp, .up⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatorIsChosenByConfiguration.watch : Watch allocatorIsChosenByConfiguration where read := observe allocatorsChosen

/-- If the SSET or the MPAS feature is supported, the SMFs of an SMF set may decide that the CP function allocates the UE IP address or prefix. -/
abbrev smfSetMayLetTheCpAllocate : Rule AllocatorChosen where
  sources := [⟨"29.244", "5.21.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.smfSet = true
  demands x := x.used = .cp
  respected := ⟨true, true, .cp, .cp⟩
  broken := ⟨true, true, .up, .up⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfSetMayLetTheCpAllocate.watch : Watch smfSetMayLetTheCpAllocate where read := observe allocatorsChosen

/-- The entities that control one IP address pool.
From: 29.244 5.21.1 -/
structure PoolControl where
  controllers : List String
deriving DecidableEq
def poolControls (s : PfcpStep) : List PoolControl := match s.happens with
  | .acts _ (.poolHas l) => [⟨l⟩]
  | _ => []

/-- An IP address pool is controlled by one entity: the SMF or PGW-C, the UPF or PGW-U, or an external server. -/
abbrev poolHasOneController : Rule PoolControl where
  sources := [⟨"29.244", "5.21.1"⟩]
  strength := .must
  actors := ["CP function", "UP function", "SMF", "UPF"]
  applies _ := True
  demands x := x.controllers.length = 1
  respected := ⟨["upf"]⟩
  broken := ⟨["smf", "upf"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def poolHasOneController.watch : Watch poolHasOneController where read := observe poolControls

/-- A UP function allocates a UE IP address. `supported`: it announced the Per Slice UP Resource management; `enabled`: the feature is enabled. `used`: it took the S-NSSAI of the PFCP session into account.
From: 29.244 5.21.3.1 -/
structure SliceAllocation where
  supported : Bool
  enabled : Bool
  used : Bool
deriving DecidableEq
def sliceAllocations (s : PfcpStep) : List SliceAllocation := match s.happens with
  | .acts n (.did .usesSnssai b) => let me := s.before.node n
    match me.lastReceived.bind fun m => s.before.upAnnounces m.target m.source .perSliceResources, me.knows .perSliceEnabled with
    | some a, some e => [⟨a, e, b⟩]
    | _, _ => []
  | _ => []

/-- If the Per Slice UP Resource management is supported and enabled in the UP function, it takes the S-NSSAI of the PFCP session into account when it allocates a UE IP address. -/
abbrev allocationTakesTheSliceIntoAccount : Rule SliceAllocation where
  sources := [⟨"29.244", "5.21.3.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.supported = true ∧ x.enabled = true
  demands x := x.used = true
  respected := ⟨true, true, true⟩
  broken := ⟨true, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocationTakesTheSliceIntoAccount.watch : Watch allocationTakesTheSliceIntoAccount where read := observe sliceAllocations

/-! ## DHCP and AAA servers -/

def addressLeases (s : PfcpStep) : List AddressLease := match s.happens with
  | .acts _ (.leases x) => [x]
  | _ => []

/-- The SMFs of an SMF set may use a DHCP or AAA server to allocate the UE IP address or prefix. -/
abbrev serverMayAllocate : Rule AddressLease where
  sources := [⟨"29.244", "5.21.1"⟩, ⟨"29.244", "5.21.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies _ := True
  demands x := x.action ≠ .nothing
  respected := ⟨2, .requests, false, false, true, true⟩
  broken := ⟨2, .nothing, false, false, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverMayAllocate.watch : Watch serverMayAllocate where read := observe addressLeases

/-- More than one DHCP or AAA server may be deployed within the 5GC. -/
abbrev severalServersMayBeDeployed : Rule AddressLease where
  sources := [⟨"29.244", "5.21.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies _ := True
  demands x := 2 ≤ x.servers
  respected := ⟨2, .requests, false, false, true, true⟩
  broken := ⟨1, .requests, false, false, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalServersMayBeDeployed.watch : Watch severalServersMayBeDeployed where read := observe addressLeases

/-- Different SMFs of an SMF set may request, renew and release the IP address of a PDU session. -/
abbrev differentSmfsMayDealWithALease : Rule AddressLease where
  sources := [⟨"29.244", "5.21.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.action ≠ .nothing
  demands x := x.sameSmf = false
  respected := ⟨2, .requests, false, false, true, true⟩
  broken := ⟨2, .requests, true, false, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def differentSmfsMayDealWithALease.watch : Watch differentSmfsMayDealWithALease where read := observe addressLeases

/-- The operator may set the lease time to a long time, to minimize the need to renew the addresses. -/
abbrev leaseMayBeLong : Rule AddressLease where
  sources := [⟨"29.244", "5.21.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies _ := True
  demands x := x.longTime = true
  respected := ⟨2, .requests, false, false, true, true⟩
  broken := ⟨2, .requests, false, false, true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leaseMayBeLong.watch : Watch leaseMayBeLong where read := observe addressLeases

/-- When the lease time approaches its expiry, the SMF asks the DHCP server to renew the IP address, or initiates an AAA re-authorization to renew it, and the address stays the same. -/
abbrev leaseIsRenewedBeforeItExpires : Rule AddressLease where
  sources := [⟨"29.244", "5.21.2.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.nearExpiry = true
  demands x := x.action = .renews ∧ x.sameAddress = true
  respected := ⟨2, .renews, false, true, true, true⟩
  broken := ⟨2, .nothing, false, true, true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leaseIsRenewedBeforeItExpires.watch : Watch leaseIsRenewedBeforeItExpires where read := observe addressLeases

/-! ## The usage of the addresses -/

/-- What a UP function has told a CP function when the ratio of its occupied UE IP addresses is known. `ratio`, `threshold`: in percent. `told`: the metrics of its last information, one for each network instance or pool. `upAllocates`: it allocates the addresses. `bothSupport`: both functions support the UE IP Address Usage Reporting.
From: 29.244 5.8.2, 29.244 5.21.3.2 -/
structure UsageTold where
  ratio : Nat
  threshold : Nat
  told : List Nat
  upAllocates : Bool
  bothSupport : Bool
deriving DecidableEq
def usagesTold (s : PfcpStep) : List UsageTold := match s.happens with
  | .acts n .settled =>
    let me := s.before.node n
    match me.value .addressUsage, me.threshold, me.knows .allocatesAddresses with
    | some v, some t, some a => s.before.nodes.toList.filterMap fun (_, p) =>
      if s.before.associated n p.name && s.before.side n p.name == some .up then
        some ⟨v, t, ((s.before.toldBy n p.name).sent.toList.filter (2 ≤ ·.1)).map (·.2.metric), a, (s.before.cpAnnounces n p.name .addressUsageReporting).getD false && me.knows .usageReportingSupported == some true⟩
      else none
    | _, _, _ => []
  | _ => []

/-- If the UP function allocates the UE IP addresses and both functions support the UE IP Address Usage Reporting, it reports the usage for the network instances and pools where the ratio of occupied addresses exceeds the configured threshold. -/
abbrev highUsageShouldBeReported : Rule UsageTold where
  sources := [⟨"29.244", "5.21.3.2"⟩]
  strength := .should
  actors := ["UP function"]
  applies x := x.upAllocates = true ∧ x.bothSupport = true ∧ x.threshold < x.ratio
  demands x := x.ratio ∈ x.told
  respected := ⟨90, 80, [90], true, true⟩
  broken := ⟨90, 80, [], true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def highUsageShouldBeReported.watch : Watch highUsageShouldBeReported where read := observe usagesTold

/--  -/
abbrev usageMayBeReported : Rule UsageTold where
  sources := [⟨"29.244", "5.8.2"⟩]
  strength := .may
  actors := ["UP function"]
  applies x := x.upAllocates = true ∧ x.bothSupport = true
  demands x := x.told ≠ []
  respected := ⟨90, 80, [90], true, true⟩
  broken := ⟨20, 80, [], true, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageMayBeReported.watch : Watch usageMayBeReported where read := observe usagesTold

/-- A message with UE IP Address Usage Information. `upAllocates`: whether the UP function allocates the UE IP addresses, when known. `cpSupports`: the CP function announced the feature. `perSlice`: the Per Slice UP Resource management is supported and enabled in the UP function. `slices`: for each information, whether it has an S-NSSAI. `again`: the UP function had sent such information before.
From: 29.244 5.21.3.2 -/
structure UsageMessage where
  kind : MessageKind
  upAllocates : Option Bool := none
  cpSupports : Bool := true
  perSlice : Bool := false
  slices : List Bool := []
  again : Bool := false
deriving DecidableEq
def usageMessages (s : PfcpStep) : List UsageMessage := match s.happens with
  | .passes m _ => match m.message.all.contents 267, m.message.kind? with
    | [], _ | _, none => []
    | l, some k =>
      let me := s.before.node m.source
      [{ kind := k, upAllocates := me.knows .allocatesAddresses, cpSupports := (s.before.cpAnnounces m.source m.target .addressUsageReporting).getD true
         perSlice := (s.before.upAnnounces m.source m.target .perSliceResources m.message.all).getD false && me.knows .perSliceEnabled == some true
         slices := l.map fun o => ((elementsOf o).first 257).isSome, again := (s.before.toldBy m.source m.target).sent.toList.any (2 ≤ ·.1) }]
  | _ => []

/-- The UP function reports the usage of the UE IP addresses in PFCP Association Update Requests, and may update it in later Association Update Requests or Responses; it does so only if it allocates the addresses and the CP function supports the UE IP Address Usage Reporting. -/
abbrev usageComesInAssociationUpdates : Rule UsageMessage where
  sources := [⟨"29.244", "5.21.3.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := (x.kind = .associationUpdateRequest ∨ x.kind = .associationUpdateResponse ∧ x.again = true) ∧ x.upAllocates ≠ some false ∧ x.cpSupports = true
  respected := { kind := .associationUpdateRequest, perSlice := true, slices := [true], again := true }
  broken := { kind := .associationUpdateRequest, upAllocates := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageComesInAssociationUpdates.watch : Watch usageComesInAssociationUpdates where read := observe usageMessages

/-- If the Per Slice UP Resource management is supported and enabled in the UP function, each UE IP Address Usage Information also indicates the S-NSSAI. -/
abbrev usageNamesItsSlice : Rule UsageMessage where
  sources := [⟨"29.244", "5.21.3.2"⟩, ⟨"29.244", "5.35.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.perSlice = true
  demands x := ∀ b ∈ x.slices, b = true
  respected := { kind := .associationUpdateRequest, perSlice := true, slices := [true], again := true }
  broken := { kind := .associationUpdateRequest, perSlice := true, slices := [false] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageNamesItsSlice.watch : Watch usageNamesItsSlice where read := observe usageMessages

/-- The UP function may update the usage information that it had reported, with later PFCP Association Update Requests or Responses. -/
abbrev usageMayBeUpdated : Rule UsageMessage where
  sources := [⟨"29.244", "5.21.3.2"⟩]
  strength := .may
  actors := ["UP function"]
  applies _ := True
  demands x := x.again = true
  respected := { kind := .associationUpdateRequest, perSlice := true, slices := [true], again := true }
  broken := { kind := .associationUpdateRequest }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageMayBeUpdated.watch : Watch usageMayBeUpdated where read := observe usageMessages

end FiveG.Pfcp
