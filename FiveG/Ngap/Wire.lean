import FiveG.Aper
import FiveG.Ngap.Events

/-! How an NGAP message is written on the wire: 38.413 9.4 gives its types in ASN.1, and 9.5 their encoding, aligned PER. Here are the shape of the tables of `WireTypes.lean`, `WireSets.lean` and `WireMessages.lean`, which a program wrote from that ASN.1, and a reader of octets that follows them.
Nothing is demanded here: what is wrong in the octets is a finding, so that a rule can speak about it. The octets are judged against the tables of this version: a value, an identifier or a component that a later version has put after an extension mark is found as `later` and is not judged. -/
namespace FiveG.Ngap
open FiveG.Aper (Reader Outcome)

/-! ## The shape of the tables -/

/-- A type of the ASN.1 of NGAP. Sizes and values: the least one, the most, whether there is an extension mark, and what this version has after the mark.
`int`: an INTEGER, by the ranges it allows. `intUpTo`: an INTEGER whose most is one of `bounds`. `words`: an ENUMERATED. `bits`, `octets`, `text`: strings of bits, octets or characters, `anyOctets` and `anyText` without a size. `utf8`: a UTF8String, whose size in characters does not show in the encoding.
`none_`: NULL. `ref`: another type, by its name. `inOctets`: an OCTET STRING that holds a value of this type. `sequence`: its components, each with whether it is optional, and whether it has an extension mark. `choice`: its alternatives. `listOf`: a SEQUENCE OF, whose most is one of `bounds`.
`ies`, `extension`, `single`, `private_`: a container of IEs, of extensions, of one IE, or of private IEs, over the object set with this name.
From: 38.413 9.4.5 -/
inductive WireType where
  | int (ranges : List (Int × Int)) (mark : Bool) (after_ : List (Int × Int))
  | intUpTo (least : Nat) (most : String)
  | words (root : List String) (mark : Bool) (after_ : List String)
  | bits (least most : Nat) (mark : Bool) (after_ : List Nat)
  | octets (least most : Nat) (mark : Bool)
  | anyOctets
  | text (least most : Nat) (mark : Bool)
  | anyText
  | utf8
  | none_
  | ref (name : String)
  | inOctets (content : WireType)
  | sequence (components : List (String × Bool × WireType)) (mark : Bool)
  | choice (alternatives : List (String × WireType))
  | listOf (least : Nat) (most : String) (item : WireType)
  | ies (set : String)
  | extension (set : String)
  | single (set : String)
  | private_ (set : String)

/-- How often an element of an object set is there: `mandatory` is once, the two others at most once.
From: 38.413 9.4.6 -/
inductive WirePresence where
  | optional
  | conditional
  | mandatory
deriving DecidableEq

/-- An element of an object set: the number of its identifier, the name of this identifier without `id-`, the criticality and the presence that the set assigns to it, and its type. The elements of a set are in the order of the text.
From: 38.413 9.4.4, 38.413 9.4.5 -/
structure WireRow where
  id : Nat
  name : String
  criticality : IeCriticality
  presence : WirePresence
  type : WireType

/-- An elementary procedure: its code, the criticality of the procedure, and its messages, each by its title in 38.413 9.2 and by the type that the ASN.1 gives it. Without a successful outcome, it is a procedure without response.
From: 38.413 9.4.3, 38.413 9.4.7 -/
structure WireProcedure where
  code : Nat
  criticality : IeCriticality
  initiating : String × String
  successful : Option (String × String) := none
  unsuccessful : Option (String × String) := none
deriving DecidableEq

/-- The message of the procedure for this outcome: its title, and its type. -/
def WireProcedure.message (p : WireProcedure) : Outcome → Option (String × String)
  | .initiating => some p.initiating
  | .successful => p.successful
  | .unsuccessful => p.unsuccessful

/-- The greatest numbers that the ASN.1 gives by a name: how many items a list has, how many IEs a container.
From: 38.413 9.4.7 -/
def bounds : List (String × Nat) := [
  ("maxPrivateIEs", 65535), ("maxProtocolExtensions", 65535), ("maxProtocolIEs", 65535), ("maxnoofAllowedAreas", 16), ("maxnoofAllowedCAGsperPLMN", 256), ("maxnoofAllowedS-NSSAIs", 8), ("maxnoofBluetoothName", 4),
  ("maxnoofBPLMNs", 12), ("maxnoofCAGSperCell", 64), ("maxnoofCellIDforMDT", 32), ("maxnoofCellIDforWarning", 65535), ("maxnoofCellinAoI", 256), ("maxnoofCellinEAI", 65535), ("maxnoofCellinTAI", 65535),
  ("maxnoofCellsforMBS", 8192), ("maxnoofCellsingNB", 16384), ("maxnoofCellsinngeNB", 256), ("maxnoofCellsinNGRANNode", 16384), ("maxnoofCellsinUEHistoryInfo", 16), ("maxnoofCellsUEMovingTrajectory", 16), ("maxnoofDRBs", 32),
  ("maxnoofEmergencyAreaID", 65535), ("maxnoofEAIforRestart", 256), ("maxnoofEPLMNs", 15), ("maxnoofEPLMNsPlusOne", 16), ("maxnoofE-RABs", 256), ("maxnoofErrors", 256), ("maxnoofExtSliceItems", 65535), ("maxnoofForbTACs", 4096),
  ("maxnoofFreqforMDT", 8), ("maxnoofGUAMIs", 1024), ("maxnoofMBSAreaSessionIDs", 256), ("maxnoofMBSFSAs", 64), ("maxnoofMBSQoSFlows", 64), ("maxnoofMBSSessions", 32), ("maxnoofMBSSessionsofUE", 256),
  ("maxnoofMBSServiceAreaInformation", 256), ("maxnoofMDTPLMNs", 16), ("maxnoofMRBs", 32), ("maxnoofMultiConnectivity", 4), ("maxnoofMultiConnectivityMinusOne", 3), ("maxnoofNeighPCIforMDT", 32), ("maxnoofNGAPIESupportInfo", 32),
  ("maxnoofNGConnectionsToReset", 65536), ("maxnoofNRCellBands", 32), ("maxnoofNSAGs", 256), ("maxnoofPagingAreas", 64), ("maxnoofPC5QoSFlows", 2048), ("maxnoofPDUSessions", 256), ("maxnoofPLMNs", 12),
  ("maxnoofPSCellsPerPrimaryCellinUEHistoryInfo", 8), ("maxnoofQosFlows", 64), ("maxnoofQosParaSets", 8), ("maxnoofRANNodeinAoI", 64), ("maxnoofRecommendedCells", 16), ("maxnoofRecommendedRANNodes", 16), ("maxnoofAoI", 64),
  ("maxnoofAoIMinusOne", 63), ("maxnoofFlightInfoReportControl", 64), ("maxnoofReportedCells", 256), ("maxnoofSensorName", 3), ("maxnoofServedGUAMIs", 256), ("maxnoofSliceItems", 1024), ("maxnoofSuccessfulHOReports", 64),
  ("maxnoofTACs", 256), ("maxnoofTACsinNTN", 12), ("maxnoofTAforMDT", 8), ("maxnoofTAIforInactive", 16), ("maxnoofSupportedTAIforMBS", 256), ("maxnoofTAIforMBS", 1024), ("maxnoofTAIforPaging", 16), ("maxnoofTAIforRestart", 2048),
  ("maxnoofTAIforWarning", 65535), ("maxnoofTAIinAoI", 16), ("maxnoofTimePeriods", 2), ("maxnoofTNLAssociations", 32), ("maxnoofUEsforPaging", 4096), ("maxnoofUETypes", 8), ("maxnoofWLANName", 4), ("maxnoofXnExtTLAs", 16),
  ("maxnoofXnGTP-TLAs", 16), ("maxnoofXnTLAs", 2), ("maxnoofCandidateCells", 32), ("maxnoofTargetS-NSSAIs", 8), ("maxNRARFCN", 3279165), ("maxnoofCellIDforQMC", 32), ("maxnoofPLMNforQMC", 16), ("maxnoofUEAppLayerMeas", 16),
  ("maxnoofSNSSAIforQMC", 16), ("maxnoofTAforQMC", 8), ("maxnoofThresholdsForExcessPacketDelay", 255), ("maxnoofESNPNs", 15), ("maxnoofCandidateRelayUEs", 32), ("maxnoofSuccessfulPSCellChangeReports", 64),
  ("maxnoofCellsTSS", 16384), ("maxnoofPeriodicities", 8), ("maxnoofCAGforMDT", 256), ("maxnoofMDTSNPNs", 16), ("maxnoofPartiallyAllowedS-NSSAIs", 8), ("maxnoofRSPPQoSFlows", 2048), ("maxnoofSliceItemsforMDT", 1024),
  ("maxnoofAreaNTN", 8), ("maxnoofIntendedAreasforMBS", 65536), ("maxnoofRequestedSNSSAIs", 8), ("maxnoofReaders", 65535), ("maxnoofDevices", 65535), ("maxnoofAIoTAreas", 256), ("maxnoofThresholds", 8)]
def bound (name : String) : Nat := (bounds.lookup name).getD 0

/-! ## What a reading finds -/

/-- What the octets of a message, or of an IE, hold: a value that is not made of others, a container of IEs with their identifiers and criticalities in the order in which they come (`set`: the object set they are taken from), a container of a single IE, as the further alternatives of a choice have, an IE whose octets are no value of its type, or something that this version does not know.
From: 38.413 9.4.5, 38.413 9.4.8 -/
inductive WireFinding where
  | number (n : Int)
  | word (w : String)
  | bits (b : List Bool)
  | container (set : String) (ies : List (Nat × IeCriticality))
  | single (set : String) (id : Nat) (criticality : IeCriticality)
  | notAValue (set : String) (id : Nat)
  | later
deriving DecidableEq

/-! ## Reading aligned PER -/

/-- How many bits a number below or equal to `n` takes. -/
def bitsFor (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1
/-- The reader goes on only if this holds. -/
def check (b : Bool) : Reader Unit := if b then return () else failure

/-- A number from `least` to `most`: on as few bits as its range needs, on one or two octets, or on a length and octets. -/
def between (least most : Nat) : Reader Nat := do
  let top := most - least
  let n ← if top < 255 then Aper.nat (bitsFor top) else if top = 255 then Aper.toNat <$> Aper.octets 1 else if top < 65536 then Aper.toNat <$> Aper.octets 2 else do
    let k ← Aper.nat (bitsFor ((bitsFor top + 7) / 8 - 1))
    Aper.toNat <$> Aper.octets (k + 1)
  check (n ≤ top)
  return least + n

/-- A length without a bound, and what it counts: `r n` reads `n` of them. From 16384 on they come in pieces, each after a length of its own. `fuel`: how many pieces at most. -/
def counted {α : Type} (r : Nat → Reader (List α)) : (fuel : Nat) → Reader (List α)
  | 0 => failure
  | f + 1 => do
    Aper.align
    if ← Aper.flag then
      if ← Aper.flag then
        let k ← Aper.nat 6
        check (1 ≤ k && k ≤ 4)
        let l ← r (k * 16384)
        return l ++ (← counted r f)
      else r (← Aper.nat 14)
    else r (← Aper.nat 7)
/-- Octets after their length: an open type, or an OCTET STRING of any size. -/
def openOctets : Reader (List Bool) := counted (fun n => Aper.bits (8 * n)) 1000

/-- A size with a constraint, and what it counts. -/
def sizedWithin {α : Type} (r : Nat → Reader (List α)) (least most : Nat) (mark : Bool) : Reader (List α) := do
  let beyond ← if mark then Aper.flag else pure false
  if beyond || most ≥ 65536 then counted r 1000 else r (← between least most)

/-- An INTEGER without a constraint: its length, and its octets in two's complement. -/
def anyInteger : Reader Int := do
  let b ← openOctets
  check (!b.isEmpty)
  return if b.head? == some true then (Aper.toNat b : Int) - (2 ^ b.length : Nat) else Aper.toNat b

/-- The index of a value or of a component after an extension mark. -/
def smallNumber : Reader Nat := do
  if ← Aper.flag then Aper.toNat <$> openOctets else Aper.nat 6

/-- The octets are one whole value: nothing follows but the bits that fill the last octet, all 0. -/
def readWhole {α : Type} (r : Reader α) (b : List Bool) : Option α := match r ⟨b, 0⟩ with
  | some (a, s) => if !b.isEmpty && s.left.all (!·) && (s.left.length < 8 || (s.read = 0 && s.left.length = 8)) then some a else none
  | none => none

def wireCriticality : Reader IeCriticality := do
  match ← Aper.nat 2 with
  | 0 => return .reject
  | 1 => return .ignore
  | 2 => return .notify
  | _ => failure

/-- The components of a sequence, read one after the other: `there` says for each optional one whether it is there. -/
def readComponents (read : WireType → Reader (List WireFinding)) : List (String × Bool × WireType) → List Bool → Reader (List WireFinding)
  | [], _ => return []
  | (_, true, _) :: l, false :: there => readComponents read l there
  | (_, true, t) :: l, _ :: there => do return (← read t) ++ (← readComponents read l there)
  | (_, _, t) :: l, there => do return (← read t) ++ (← readComponents read l there)
/-- What a later version adds to a sequence. -/
def readAdditions : Reader (List WireFinding) := do
  let n ← (do if ← Aper.flag then counted (fun n => return [n]) 1 else return [(← Aper.nat 6) + 1])
  let there ← Aper.bits (n.headD 0)
  let _ ← Aper.times openOctets (there.count true)
  return [.later]

/-- An IE as it is in a container, before its value is read.
From: 38.413 9.4.8 -/
structure RawIe where
  id : Nat
  criticality : IeCriticality
  value : List Bool
def rawIe : Reader RawIe := do
  let id ← Aper.octets 2
  let c ← wireCriticality
  return ⟨Aper.toNat id, c, ← openOctets⟩
/-- A container: how many IEs it has, from `least` to `most`, and these IEs. -/
def rawIes (least most : Nat) : Reader (List RawIe) := do Aper.times rawIe (← between least most)

/-- What is found in the IEs of a container: the container, and what each IE holds. -/
def findIn (sets : String → List WireRow) (read : WireType → Reader (List WireFinding)) (set : String) (l : List RawIe) : List WireFinding :=
  .container set (l.map fun i => (i.id, i.criticality)) :: l.flatMap fun i => match (sets set).find? (·.id == i.id) with
    | some r => (readWhole (read r.type) i.value).getD [.notAValue set i.id]
    | none => [.later]

/-- What the octets of a value of this type hold. `types` and `sets`: the tables. `fuel`: how deep the types go. The reading fails when these octets are no such value; the value of an IE that is wrong is a finding and does not stop it. -/
def readValue (types : String → Option WireType) (sets : String → List WireRow) : (fuel : Nat) → WireType → Reader (List WireFinding)
  | 0, _ => failure
  | f + 1, t => match t with
    | .int ranges mark after_ => do
      if ← (if mark then Aper.flag else pure false) then
        let n ← anyInteger
        if after_.isEmpty then return [.later]
        check (after_.any fun (a, b) => a ≤ n && n ≤ b)
        return [.number n]
      let least := (ranges.head?.map (·.1)).getD 0
      let most := (ranges.getLast?.map (·.2)).getD 0
      let n := least + (← between 0 (most - least).toNat)
      check (ranges.any fun (a, b) => a ≤ n && n ≤ b)
      return [.number n]
    | .intUpTo least most => do return [.number (← between least (bound most))]
    | .words root mark after_ => do
      if ← (if mark then Aper.flag else pure false) then
        return [((after_[← smallNumber]?).map WireFinding.word).getD .later]
      match root[← between 0 (root.length - 1)]? with
      | some w => return [.word w]
      | none => failure
    | .bits least most mark after_ => do
      let b ← if !mark && least == most && most ≤ 16 then Aper.bits most else if mark && least == most && most ≤ 16 then (do
          if ← Aper.flag then counted Aper.bits 1000 else Aper.bits most)
        else sizedWithin (fun n => do Aper.align; Aper.bits n) least most mark
      check ((least ≤ b.length && b.length ≤ most) || after_.isEmpty || after_.contains b.length)
      return [.bits b]
    | .octets least most mark => do
      let b ← if !mark && least == most && most ≤ 2 then Aper.bits (8 * most) else sizedWithin (fun n => do Aper.align; Aper.bits (8 * n)) least most mark
      return [.bits b]
    | .anyOctets => do return [.bits (← openOctets)]
    | .text least most mark => do return [.bits (← sizedWithin (fun n => do Aper.align; Aper.bits (8 * n)) least most mark)]
    | .anyText => do return [.bits (← openOctets)]
    | .utf8 => do return [.bits (← openOctets)]
    | .none_ => return []
    | .ref n => match types n with
      | some t => readValue types sets f t
      | none => failure
    | .inOctets t => do
      match readWhole (readValue types sets f t) (← openOctets) with
      | some l => return l
      | none => failure
    | .sequence components mark => do
      let beyond ← if mark then Aper.flag else pure false
      let there ← Aper.bits (components.countP (·.2.1))
      let l ← readComponents (readValue types sets f) components there
      if beyond then return l ++ (← readAdditions) else return l
    | .choice alternatives => do
      match alternatives[← between 0 (alternatives.length - 1)]? with
      | some (_, t) => readValue types sets f t
      | none => failure
    | .listOf least most item => do
      return (← sizedWithin (Aper.times (readValue types sets f item)) least (bound most) false).flatten
    | .ies set => do return findIn sets (readValue types sets f) set (← rawIes 0 (bound "maxProtocolIEs"))
    | .extension set => do return findIn sets (readValue types sets f) set (← rawIes 1 (bound "maxProtocolExtensions"))
    | .single set => do
      let i ← rawIe
      return .single set i.id i.criticality :: (findIn sets (readValue types sets f) set [i]).drop 1
    | .private_ _ => do
      let _ ← Aper.times (do
        if ← Aper.flag then let _ ← openOctets else let _ ← between 0 65535
        let _ ← wireCriticality
        openOctets) (← between 1 (bound "maxPrivateIEs"))
      return []

/-! ## The PDU -/

/-- An NGAP PDU before its message is read: which of the messages of a procedure it is, the Procedure Code, the criticality, and the bits of the message.
From: 38.413 9.4.3 -/
structure WirePdu where
  outcome : Outcome
  code : Nat
  criticality : IeCriticality
  body : List Bool
deriving DecidableEq

def readPdu : Reader WirePdu := do
  let outcome ← (do match ← Aper.nat 3 with
    | 0 => return Outcome.initiating
    | 1 => return Outcome.successful
    | 2 => return Outcome.unsuccessful
    | _ => failure)
  let code ← Aper.octets 1
  let c ← wireCriticality
  return ⟨outcome, Aper.toNat code, c, ← openOctets⟩
/-- The PDU that these octets are. -/
def wirePdu (octets : List UInt8) : Option WirePdu := readWhole readPdu (Aper.ofOctets octets)

/-- The octets with these bits. -/
def octetsOfBits : List Bool → List UInt8
  | a :: b :: c :: d :: e :: f :: g :: h :: l => (Aper.toNat [a, b, c, d, e, f, g, h]).toUInt8 :: octetsOfBits l
  | _ => []

end FiveG.Ngap
