import FiveG.NrRrc.SiWords
import FiveG.NrRrc.General

/-! Which system information a UE must hold, when what it stores is valid, and how it learns of a change (38.331 5.2.2.1, 5.2.2.2). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops)
open FiveG.NrIdle (inRrc npnCapable supportsSliceReselection supportsOdSib1 ntnAccess atgAccess mbsBroadcastCapable wantsMbs inSib1)
open FiveG.Gtpu (pack unpack)

/-! ## 5.2.2.1: what the UE must hold -/

def siUpperSidelink := givenByUpper "configuration to receive or transmit NR sidelink communication or discovery"
def siUpperV2x := givenByUpper "configuration to receive or transmit V2X sidelink communication"
def siUpperSlPrs := givenByUpper "configuration to receive or transmit SL-PRS"
def siUpperPosSib := givenByUpper "request of a posSIB"
/-- The UE takes SI in this way rather than from its relay: an L2 U2N Remote UE is not required to. -/
def siOverUu {l : List Act} (x : RrcDeed l) : Bool := x.isNot remoteUe

/-- The blocks that a UE in RRC_IDLE or RRC_INACTIVE must hold in a valid version, each with what makes it necessary. -/
def siEssentialCases : List (Act × SiCase) :=
  [(siAcquires mib, siAlways), (siAcquires inSib1, siAlways), (siAcquires "SIB2", siAlways), (siAcquires "SIB3", siAlways), (siAcquires "SIB4", siAlways),
   (siAcquires "SIB5", siAll [supporting "E-UTRA"]), (siAcquires "SIB11", siAll [configuredWith "idle/inactive measurements"]),
   (siAcquires "SIB12", siAll [supporting "NR sidelink communication or discovery", siUpperSidelink]),
   (siAcquires "SIB13", siAll [supporting "V2X sidelink communication", siUpperV2x]), (siAcquires "SIB14", siAll [supporting "V2X sidelink communication", siUpperV2x]),
   (siAcquires "SIB15", siAll [givenByUpper "configuration to report disaster roaming related information"]),
   (siAcquires "SIB16", siAll [supportsSliceReselection, givenByUpper "NSAG information for cell reselection"]),
   (siAcquires "SIB17 or SIB17bis", siAll [fact "using TRS resources for power saving in RRC_IDLE and RRC_INACTIVE"]),
   (siAcquires "SIB19", siAll [ntnAccess]), (siAcquires "SIB22", siAll [atgAccess]), (siAcquires "SIB23", siAll [supporting "NR sidelink positioning", siUpperSlPrs])]

/-- A UE in RRC_IDLE or RRC_INACTIVE that holds no valid version of a block it needs acquires it: the MIB and SIB1 to SIB4 always; SIB5 when it supports E-UTRA; SIB11 when it is configured for idle or inactive measurements; SIB12, SIB13 and SIB14, SIB23 when it is capable of the sidelink use and upper layers configure it; SIB15 when they have it report disaster roaming; SIB16 for slice-based re-selection with NSAG information; SIB17 or SIB17bis when it saves power with TRS resources; SIB19 for NTN access; SIB22 for ATG access. An L2 U2N Remote UE is not required to take them over Uu. -/
abbrev siHoldsEssential : Rule (RrcDeed (siEssentialCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siIdleOrInactive x ∧ siOverUu x ∧ siDue x siEssentialCases ∧ x.isNot (siHolds x.deed.value)
  demands x := x.done = true
  respected := upon (meetsInRrc "need of system information") (siAcquires "SIB19") [inRrc idleState, ntnAccess]
  broken := upon (meetsInRrc "need of system information") (siAcquires "SIB19") [inRrc idleState, ntnAccess] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siHoldsEssential.watch : Watch siHoldsEssential where read := rrcDeeds (siEssentialCases.map (·.1))

/-- The blocks that a UE must hold whatever its state. -/
def siAnyStateCases : List (Act × SiCase) :=
  [(siAcquires "SIB20", siAll [mbsBroadcastCapable, wantsMbs]), (siAcquires "SIB26", siAll [supportsOdSib1]), (siAcquires "posSIB requested by upper layers", siAll [siUpperPosSib])]

/-- In any RRC state, a UE that holds no valid version of them acquires SIB20 when it is capable of MBS broadcast and receives or wants to receive such a service, SIB26 when it supports OD-SIB1, and the posSIB that upper layers request. -/
abbrev siHoldsInAnyState : Rule (RrcDeed (siAnyStateCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siOverUu x ∧ siDue x siAnyStateCases ∧ x.isNot (siHolds x.deed.value)
  demands x := x.done = true
  respected := upon (meetsInRrc "need of system information") (siAcquires "SIB20") [inConnected, mbsBroadcastCapable, wantsMbs]
  broken := upon (meetsInRrc "need of system information") (siAcquires "SIB20") [inConnected, mbsBroadcastCapable, wantsMbs] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siHoldsInAnyState.watch : Watch siHoldsInAnyState where read := rrcDeeds (siAnyStateCases.map (·.1))

/-! ## 5.2.2.2.1: when to acquire -/

def siUpperRequest := "system information, such as for positioning"
def siOccasions : List Act :=
  [meetsInRrc "cell selection", meetsInRrc "cell re-selection", meetsInRrc "return from out of coverage", meetsInRrc "completion of a reconfiguration with sync", meetsInRrc "entry into the network from another RAT",
   meetsInRrc "lack of a valid version of a stored or requested SIB or posSIB"]

/-- The UE applies the acquisition procedure of 5.2.2.3 when it selects or re-selects a cell, comes back from out of coverage, has completed a reconfiguration with sync, enters the network from another RAT, or is asked for system information by upper layers, and whenever it has no valid version of a stored SIB or posSIB or of a requested SIB. The change indication and the PWS notification come with a Short Message, whose rule is below. -/
abbrev siAcquiresUponOccasions : Rule (RrcDeed [siAcquires]) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siOverUu x ∧ (siOccasions.any (x.after ·) ∨ x.after (askedByUpper siUpperRequest)) ∧ x.deed = siAcquires
  demands x := x.done = true
  respected := upon (meetsInRrc "cell selection") siAcquires [inRrc idleState]
  broken := upon (meetsInRrc "cell selection") siAcquires [inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siAcquiresUponOccasions.watch : Watch siAcquiresUponOccasions where read := rrcDeeds [siAcquires]

/-- An L2 U2N Remote UE, which is not required to take system information over Uu, may decide to apply the acquisition procedure there. -/
abbrev siRemoteMayUseUu : Rule (RrcDeed [siAcquires]) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is remoteUe ∧ x.deed = siAcquires
  demands x := x.done = true
  respected := upon (meetsInRrc "need of system information") siAcquires [remoteUe, inRrc idleState]
  broken := upon (meetsInRrc "need of system information") siAcquires [remoteUe, inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siRemoteMayUseUu.watch : Watch siRemoteMayUseUu where read := rrcDeeds [siAcquires]

def siTellsParent := actsAs "5.8.9.8.2" "SIBs of interest to the L2 U2N Relay UE"
def siFromParent := actsAs "5.8.9.9.3" "SIBs from the L2 U2N Relay UE"
/-- An L2 U2N Remote UE in RRC_IDLE or RRC_INACTIVE may tell its connected parent relay which SIBs it is interested in, and receive them from it. -/
abbrev siRemoteMayAskParent : Rule (RrcDeed [siTellsParent, siFromParent]) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is remoteUe ∧ siIdleOrInactive x ∧ x.deed ∈ [siTellsParent, siFromParent]
  demands x := x.done = true
  respected := upon (meetsInRrc "need of system information") siTellsParent [remoteUe, inRrc idleState]
  broken := upon (meetsInRrc "need of system information") siTellsParent [remoteUe, inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siRemoteMayAskParent.watch : Watch siRemoteMayAskParent where read := rrcDeeds [siTellsParent, siFromParent]

/-! ## 5.2.2.2.1: what is stored with a block -/

/-- The name of a stored value that goes with the stored version of a SIB, or of a posSIB. -/
def siKept (what : String) : String := what ++ " of the stored version"
def siStoresWith (what : String) : Act := storing (siKept what)
def siStoresSib := storing "the acquired SIB"
def siStoresPosSib := storing "the acquired posSIB"
def siFirstIsPni := fact "in a cell whose first entry of NPN-IdentityInfoList is a PNI-NPN"
def siSibContext : List (Act × SiCase) :=
  [(siStoresWith "areaScope", siField "areaScope"), (siStoresWith "first PLMN-Identity of PLMN-IdentityInfoList", siNone [siNpnOnlyCell]),
   (siStoresWith "first SNPN identity of NPN-IdentityInfoList", fun x => x.is siNpnOnlyCell && x.isNot siFirstIsPni), (siStoresWith "first PNI-NPN identity of NPN-IdentityInfoList", siAll [siNpnOnlyCell, siFirstIsPni]),
   (siStoresWith "cellIdentity", siAlways), (siStoresWith "systemInformationAreaID", siField "systemInformationAreaID"), (siStoresWith "valueTag", siField "valueTag")]
def siPosSibContext : List (Act × SiCase) :=
  [(siStoresWith "areaScope", siField "areaScope"), (siStoresWith "cellIdentity", siAlways), (siStoresWith "systemInformationAreaID", siField "systemInformationAreaID"),
   (siStoresWith "valueTag", siField "valueTag"), (siStoresWith "expirationTime", siField "expirationTime")]

/-- A UE that stores a SIB acquired in a serving cell stores with it the areaScope, the systemInformationAreaID and the valueTag that go with the block in si-SchedulingInfo, each when present, the cellIdentity, and one network: the first PLMN identity of the cell, or, in an NPN-only cell, the first NPN identity, of an SNPN or of a PNI-NPN. What the scheduling information says of the block is written with the fields of the block. -/
abbrev siStoresSibContext : Rule (RrcDeed (siSibContext.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause.verb = (receivesRrc {}).verb ∧ x.didEarlier siStoresSib ∧ siInCases x siSibContext
  demands x := x.done = siDue x siSibContext
  respected := siAfterDeeds (siOn (siAcquired "SIB2" [("valueTag", "3")]) (siStoresWith "cellIdentity")) [siStoresSib]
  broken := siAfterDeeds (siOn (siAcquired "SIB2" [("valueTag", "3")]) (siStoresWith "cellIdentity") [] (done := false)) [siStoresSib]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siStoresSibContext.watch : Watch siStoresSibContext where read := rrcDeeds (siSibContext.map (·.1))

/-- A UE that stores a posSIB stores with it the cellIdentity, and the areaScope, the systemInformationAreaID, and the valueTag and expirationTime of assistanceDataSIB-Element, each when present. -/
abbrev siStoresPosSibContext : Rule (RrcDeed (siPosSibContext.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause.verb = (receivesRrc {}).verb ∧ x.didEarlier siStoresPosSib ∧ siInCases x siPosSibContext
  demands x := x.done = siDue x siPosSibContext
  respected := siAfterDeeds (siOn (siAcquired "posSIB" [("expirationTime", "10")]) (siStoresWith "expirationTime")) [siStoresPosSib]
  broken := siAfterDeeds (siOn (siAcquired "posSIB" [("expirationTime", "10")]) (siStoresWith "expirationTime") [] (done := false)) [siStoresPosSib]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siStoresPosSibContext.watch : Watch siStoresPosSibContext where read := rrcDeeds (siPosSibContext.map (·.1))

/-! ## 5.2.2.2.1: use and validity of what is stored -/

/-- Deed: the UE uses its stored version of this block instead of acquiring it. -/
def siUsesStored (block : String) : Act := applying ("stored version of " ++ block)
def siNeverFromStore : List String := [mib, inSib1, "SIB6", "SIB7", "SIB8"]
/-- The blocks that the examples and the watches name. -/
def siReusable : List String :=
  ["SIB2", "SIB3", "SIB4", "SIB5", "SIB9", "SIB10", "SIB11", "SIB12", "SIB13", "SIB14", "SIB15", "SIB16", "SIB17", "SIB17bis", "SIB18", "SIB19", "SIB20", "SIB21", "SIB22", "SIB23", "SIB24", "SIB25", "SIB26", "SIB27", "posSIB"]
/-- The deed uses a stored version that may be used: of a block that is not excluded, and valid. -/
def siReuseOpen {l : List Act} (x : RrcDeed l) : Bool := siReusable.any fun b => x.deed == siUsesStored b && x.is (siHolds b)
def siUses : List Act := (siNeverFromStore ++ siReusable).map siUsesStored

/-- The UE may use a valid stored version of any SIB but SIB1, SIB6, SIB7 and SIB8, for instance after a cell re-selection, a return from out of coverage or a change indication. -/
abbrev siMayUseStored : Rule (RrcDeed siUses) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := siReuseOpen x = true
  demands x := x.done = true
  respected := upon (meetsInRrc "cell re-selection") (siUsesStored "SIB3") [siHolds "SIB3"]
  broken := upon (meetsInRrc "cell re-selection") (siUsesStored "SIB3") [siHolds "SIB3"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMayUseStored.watch : Watch siMayUseStored where read := rrcDeeds siUses

/-- The UE uses no stored version of the MIB, SIB1, SIB6, SIB7 or SIB8, and no stored version of another block that is not valid. -/
abbrev siNoOtherStoredUse : Rule (RrcDeed siUses) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed ∈ siUses ∧ siReuseOpen x = false
  demands x := x.done = false
  respected := upon (meetsInRrc "cell re-selection") (siUsesStored "SIB6") [siHolds "SIB6"] (done := false)
  broken := upon (meetsInRrc "cell re-selection") (siUsesStored "SIB6") [siHolds "SIB6"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siNoOtherStoredUse.watch : Watch siNoOtherStoredUse where read := rrcDeeds siUses

def siThreeHoursOn := meetsInRrc "3 hours since a stored version of a SIB was confirmed as valid"
def siDeletesStored := discarding "stored version of that SIB"
/-- The UE deletes a stored version of a SIB 3 hours after it was last successfully confirmed as valid. -/
abbrev siDeletesAfterThreeHours : Rule (RrcDeed [siDeletesStored]) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after siThreeHoursOn ∧ x.deed = siDeletesStored
  demands x := x.done = true
  respected := upon siThreeHoursOn siDeletesStored
  broken := upon siThreeHoursOn siDeletesStored (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siDeletesAfterThreeHours.watch : Watch siDeletesAfterThreeHours where read := rrcDeeds [siDeletesStored]

/-- What the serving cell gives for the block, in the fields of the SIB1 acquired, equals what is stored with the version in question. What is absent on both sides is the same. -/
def siSame {l : List Act} (x : RrcDeed l) (fields : List String) : Bool := fields.all fun f => x.message.get f == x.value (siKept f)
def siPlmn := "first PLMN-Identity"
def siNpn := "first NPN identity"
/-- The stored version of a SIB is valid for the cell: with an areaScope that is stored and equal to the one received, the same network, the same systemInformationAreaID and the same valueTag; with none on either side, the same network, the same cellIdentity and the same valueTag. The network is the first NPN identity for an NPN capable UE in an NPN-only cell, and the first PLMN identity otherwise. -/
def siSibValid {l : List Act} (x : RrcDeed l) : Bool :=
  let network := if siNpnCase x then siNpn else siPlmn
  if (x.value (siKept "areaScope")).isSome then siSame x ["areaScope", network, "systemInformationAreaID", "valueTag"]
  else !x.message.has "areaScope" && siSame x [network, "cellIdentity", "valueTag"]
def siTakesSibAsValid := considering "the stored version of a SIB" "valid for the cell"

/-- Comparing a stored version of a SIB with the SIB1 of the serving cell, the UE considers it valid for the cell when, and only when, network and valueTag are the same and, with the same areaScope on both sides, the systemInformationAreaID is the same, or, with no areaScope on either side, the cellIdentity is the same. The network is the first NPN identity for an NPN capable UE in an NPN-only cell, otherwise the first PLMN identity. -/
abbrev siSibValidity : Rule (RrcDeed [siTakesSibAsValid]) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ x.deed = siTakesSibAsValid
  demands x := x.done = siSibValid x
  respected := siWithValues (siOn (siAcquired inSib1 [("areaScope", "true"), (siPlmn, "00101"), ("systemInformationAreaID", "7"), ("valueTag", "3")]) siTakesSibAsValid) [(siKept "areaScope", "true"), (siKept siPlmn, "00101"), (siKept "systemInformationAreaID", "7"), (siKept "valueTag", "3")]
  broken := siWithValues (siOn (siAcquired inSib1 [(siPlmn, "00101"), ("cellIdentity", "9"), ("valueTag", "3")]) siTakesSibAsValid) [(siKept siPlmn, "00101"), (siKept "cellIdentity", "8"), (siKept "valueTag", "3")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siSibValidity.watch : Watch siSibValidity where read := rrcDeeds [siTakesSibAsValid]

def siNotExpired := fact "before the expirationTime of the stored posSIB"
/-- The stored version of a posSIB is valid for the cell: the place matches, by areaScope and systemInformationAreaID, or by cellIdentity when neither side has an areaScope; and either the valueTag is the same or the stored expirationTime has not passed. -/
def siPosSibValid {l : List Act} (x : RrcDeed l) : Bool :=
  (if (x.value (siKept "areaScope")).isSome then siSame x ["areaScope", "systemInformationAreaID"] else !x.message.has "areaScope" && siSame x ["cellIdentity"]) &&
  ((x.message.has "valueTag" && siSame x ["valueTag"]) || x.is siNotExpired)
def siTakesPosSibAsValid := considering "the stored version of a posSIB" "valid for the cell"

/-- The UE considers a stored version of a posSIB valid for the cell when, and only when, the areaScope and the systemInformationAreaID are the same, or no side has an areaScope and the cellIdentity is the same, and moreover the valueTag is the same or the stored expirationTime has not passed. -/
abbrev siPosSibValidity : Rule (RrcDeed [siTakesPosSibAsValid]) where
  sources := [⟨"38.331", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got inSib1 ∧ x.deed = siTakesPosSibAsValid
  demands x := x.done = siPosSibValid x
  respected := siWithValues (siOn (siAcquired inSib1 [("cellIdentity", "9")]) siTakesPosSibAsValid [siNotExpired]) [(siKept "cellIdentity", "9")]
  broken := siWithValues (siOn (siAcquired inSib1 [("cellIdentity", "9")]) siTakesPosSibAsValid []) [(siKept "cellIdentity", "9")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siPosSibValidity.watch : Watch siPosSibValidity where read := rrcDeeds [siTakesPosSibAsValid]

/-! ## 5.2.2.2.2: modification period -/

/-- Cause: a radio frame starts, with its SFN, the H-SFN, and the number of radio frames of the modification period. -/
def siFrame (sfn hsfn period : Nat) : Act := (meetsInRrc "start of a radio frame").of (pack [sfn, hsfn, period])
def siFrameNumbers {l : List Act} (x : RrcDeed l) : Nat × Nat × Nat := match (unpack x.cause.about : List Nat) with
  | [s, h, m] => (s, h, m)
  | _ => (0, 0, 1)
def siHsfnGiven := sibHas inSib1 "hyperSFN"
def siEdrx := configuredWith "eDRX"
def siPeriodStarts := considering "a modification period" "starting"
/-- The frame is a boundary: its number, counted from H-SFN 0 when SIB1 gives the H-SFN and the UE uses eDRX, is a multiple of the period. -/
def siIsBoundary (counted : Bool) (n : Nat × Nat × Nat) : Bool := ((if counted then n.2.1 * 1024 else 0) + n.1) % n.2.2 == 0

/-- A modification period of m radio frames starts where, and only where, the SFN is a multiple of m; where SIB1 provides the H-SFN and the UE is configured with eDRX, where H-SFN times 1024 plus SFN is. -/
abbrev siModificationBoundary : Rule (RrcDeed [siPeriodStarts]) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (siFrame 0 0 0) ∧ x.deed = siPeriodStarts
  demands x := x.done = siIsBoundary (x.is siHsfnGiven && x.is siEdrx) (siFrameNumbers x)
  respected := upon (siFrame 128 3 64) siPeriodStarts
  broken := upon (siFrame 130 3 64) siPeriodStarts
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siModificationBoundary.watch : Watch siModificationBoundary where read := rrcDeeds [siPeriodStarts]

def siEdrxLonger := configuredWith "an IDLE eDRX cycle longer than the modification period"
def siEdrxPeriodStarts := considering "an eDRX acquisition period" "starting"
/-- For a UE in RRC_IDLE or RRC_INACTIVE whose IDLE eDRX cycle is longer than the modification period, an eDRX acquisition period starts in the hyperframes whose H-SFN is a multiple of 1024, and in no other. -/
abbrev siEdrxBoundary : Rule (RrcDeed [siEdrxPeriodStarts]) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siIdleOrInactive x ∧ x.is siEdrxLonger ∧ x.after (siFrame 0 0 0) ∧ (siFrameNumbers x).1 = 0 ∧ x.deed = siEdrxPeriodStarts
  demands x := x.done = ((siFrameNumbers x).2.1 % 1024 == 0)
  respected := upon (siFrame 0 0 64) siEdrxPeriodStarts [inRrc idleState, siEdrxLonger]
  broken := upon (siFrame 0 512 64) siEdrxPeriodStarts [inRrc idleState, siEdrxLonger]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siEdrxBoundary.watch : Watch siEdrxBoundary where read := rrcDeeds [siEdrxPeriodStarts]

def siPeriodTurns := meetsInRrc "start of a modification period"
def siSendsChange := carriesOut "transmission of an SI change indication"
def siBroadcastsUpdate := carriesOut "broadcast of updated system information other than ETWS, CMAS, positioning assistance data and the NTN information that the field descriptions except"
def siIndicatedBefore := fact "having transmitted an SI change indication in the modification period before"
/-- The network broadcasts updated system information in the modification period after the one in which it transmitted the change indication, and not otherwise. ETWS, CMAS, SI messages for positioning and some NTN information are outside this rule. -/
abbrev siUpdateAfterIndication : Rule (RrcDeed [siBroadcastsUpdate]) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.after siPeriodTurns ∧ x.deed = siBroadcastsUpdate
  demands x := x.done = x.is siIndicatedBefore
  respected := upon siPeriodTurns siBroadcastsUpdate [siIndicatedBefore]
  broken := upon siPeriodTurns siBroadcastsUpdate [siIndicatedBefore] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siUpdateAfterIndication.watch : Watch siUpdateAfterIndication where read := rrcDeeds [siBroadcastsUpdate]

def siRepeatsChange := carriesOut "repetition of the SI change indication within the preceding modification period or eDRX acquisition period"
/-- The network may repeat the change indication within the modification period, or the eDRX acquisition period, that precedes the change. -/
abbrev siMayRepeatIndication : Rule (RrcDeed [siRepeatsChange]) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.after (meetsInRrc "coming change of system information") ∧ x.deed = siRepeatsChange
  demands x := x.done = true
  respected := upon (meetsInRrc "coming change of system information") siRepeatsChange
  broken := upon (meetsInRrc "coming change of system information") siRepeatsChange (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMayRepeatIndication.watch : Watch siMayRepeatIndication where read := rrcDeeds [siRepeatsChange]

def siPosSibChange := meetsInRrc "change of an SI message that contains posSIBs, and of no other"
/-- The change indication does not apply to SI messages that contain posSIBs: when only these change, the network sends none. -/
abbrev siNoIndicationForPosSib : Rule (RrcDeed [siSendsChange]) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.after siPosSibChange ∧ x.deed = siSendsChange
  demands x := x.done = false
  respected := upon siPosSibChange siSendsChange (done := false)
  broken := upon siPosSibChange siSendsChange
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siNoIndicationForPosSib.watch : Watch siNoIndicationForPosSib where read := rrcDeeds [siSendsChange]

/-! ## 5.2.2.2.2: monitoring -/

def siCommonSearch := configuredWith "common search space on the active BWP to monitor paging, with pagingSearchSpace, searchSpaceSIB1 and searchSpaceOtherSystemInformation"
def siBwpWithCdSsb := fact "in SDT on an initial downlink BWP associated with a CD-SSB"
/-- The UE looks only in the paging occasions that are its own by 38.304: in RRC_IDLE, in RRC_INACTIVE outside SDT, and during SDT when T319a does not run and CG-SDT is used with its extended periodicity. -/
def siOwnOccasions : SiCase := fun x => x.inState idleState || (x.inState inactiveState && (x.isNot sdtOngoing || (!x.runs t319a && x.is generalExtendedCgSdt)))
def siConnectedOccasions : SiCase := fun x => x.inState connectedState && x.is siCommonSearch
def siSdtOccasions : SiCase := fun x => x.inState inactiveState && x.is sdtOngoing && !siOwnOccasions x && x.is siBwpWithCdSsb
def siListens (what : String) : Act := carriesOut ("monitoring for " ++ what)
def siChangeCases : List (Act × SiCase) :=
  [(siListens "SI change indication in its own paging occasions of 38.304", siOwnOccasions),
   (siListens "SI change indication at least once per modification period, in any paging occasion but those only for UEs that support paging adaptation", siConnectedOccasions),
   (siListens "SI change indication at least once per modification period, in any paging occasion", siSdtOccasions)]
def siPwsCapable : SiCase := siAny [supporting "ETWS", supporting "CMAS"]
def siPwsCases : List (Act × SiCase) :=
  [(siListens "PWS notification in its own paging occasions of 38.304", fun x => siPwsCapable x && siOwnOccasions x),
   (siListens "PWS notification at least once every defaultPagingCycle, in any paging occasion but those only for UEs that support paging adaptation", fun x => siPwsCapable x && siConnectedOccasions x),
   (siListens "PWS notification at least once every defaultPagingCycle, in any paging occasion", fun x => siPwsCapable x && siSdtOccasions x)]
/-- An L2 U2N Remote UE without common search space for paging is not required to monitor. -/
def siMonitorExempt {l : List Act} (x : RrcDeed l) : Bool := x.is remoteUe && x.isNot siCommonSearch

/-- The UE monitors for the SI change indication in its own paging occasions in RRC_IDLE, in RRC_INACTIVE outside SDT, and during SDT when T319a does not run and CG-SDT is selected with cg-SDT-PeriodicityExt; in RRC_CONNECTED with common search space on the active BWP, at least once per modification period in any paging occasion but those only for UEs that support paging adaptation; in the other cases of SDT, when the initial downlink BWP has a CD-SSB, at least once per modification period in any paging occasion. An L2 U2N Remote UE without common search space for paging need not. -/
abbrev siMonitorsChange : Rule (RrcDeed (siChangeCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ siMonitorExempt x ∧ siDue x siChangeCases
  demands x := x.done = true
  respected := upon (meetsInRrc "a paging occasion") (siListens "SI change indication in its own paging occasions of 38.304") [inRrc idleState]
  broken := upon (meetsInRrc "a paging occasion") (siListens "SI change indication in its own paging occasions of 38.304") [inRrc inactiveState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMonitorsChange.watch : Watch siMonitorsChange where read := rrcDeeds (siChangeCases.map (·.1))

/-- A UE capable of ETWS or CMAS monitors for PWS notifications in the same occasions, with the defaultPagingCycle in place of the modification period. -/
abbrev siMonitorsPws : Rule (RrcDeed (siPwsCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ siMonitorExempt x ∧ siDue x siPwsCases
  demands x := x.done = true
  respected := upon (meetsInRrc "a paging occasion") (siListens "PWS notification in its own paging occasions of 38.304") [inRrc idleState, supporting "CMAS"]
  broken := upon (meetsInRrc "a paging occasion") (siListens "PWS notification in its own paging occasions of 38.304") [inRrc idleState, supporting "CMAS"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siMonitorsPws.watch : Watch siMonitorsPws where read := rrcDeeds (siPwsCases.map (·.1))

def siRelayChange := meetsInRrc "change of system information, or PWS notification, in the cell of its relay"
def siUpdateFromRelay := actsAs "5.8.9.9.3" "updated system information and SIB6, SIB7, SIB8 from the connected L2 U2N Relay UE"
/-- An L2 U2N Remote UE whose active BWP has no common search space to monitor paging obtains the updated system information and SIB6, SIB7 and SIB8 from its connected relay. -/
abbrev siRemoteUpdatedByRelay : Rule (RrcDeed [siUpdateFromRelay]) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siMonitorExempt x ∧ x.after siRelayChange ∧ x.deed = siUpdateFromRelay
  demands x := x.done = true
  respected := upon siRelayChange siUpdateFromRelay [remoteUe]
  broken := upon siRelayChange siUpdateFromRelay [remoteUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siRemoteUpdatedByRelay.watch : Watch siRemoteUpdatedByRelay where read := rrcDeeds [siUpdateFromRelay]

/-! ## 5.2.2.2.2: the Short Message -/

/-- Cause: a Short Message on PDCCH with P-RNTI, with the bits that are set. -/
def siShortMessage (bits : List String) : Act := receivesRrc { name := "Short Message", fields := bits.map (·, present) }
def siPwsBit := "etwsAndCmasIndication"
def siChangeBit := "systemInfoModification"
def siEdrxChangeBit := "systemInfoModification-eDRX"
def siSearchForBoth := configuredWith "searchSpaceSIB1 and searchSpaceOtherSystemInformation on the active BWP or the initial BWP"
def siAtOnce (block : String) : Act := carriesOut ("immediate acquisition of " ++ block)
def siPwsAlert : SiCase := fun x => siPwsCapable x && x.message.has siPwsBit && x.is siSearchForBoth
def siFromNextPeriod := siAcquires "from the start of the next modification period"
def siFromNextEdrxPeriod := siAcquires "from the start of the next eDRX acquisition period"
def siShortMessageCases : List (Act × SiCase) :=
  [(siAtOnce inSib1, siPwsAlert),
   (siAtOnce "SIB6", fun x => siPwsAlert x && x.is (supporting "ETWS") && x.is (siScheduled "SIB6")), (siAtOnce "SIB7", fun x => siPwsAlert x && x.is (supporting "ETWS") && x.is (siScheduled "SIB7")),
   (siAtOnce "SIB8", fun x => siPwsAlert x && x.is (supporting "CMAS") && x.is (siScheduled "SIB8")),
   (siFromNextPeriod, fun x => x.isNot siEdrxLonger && x.message.has siChangeBit), (siFromNextEdrxPeriod, fun x => x.is siEdrxLonger && x.message.has siEdrxChangeBit)]

/-- On a Short Message with etwsAndCmasIndication, a UE capable of ETWS or CMAS that has searchSpaceSIB1 and searchSpaceOtherSystemInformation on the active or initial BWP acquires SIB1 again at once, then, when they are scheduled, SIB6 and SIB7 if it is capable of ETWS and SIB8 if it is capable of CMAS. With systemInfoModification, a UE whose IDLE eDRX cycle is not longer than the modification period applies the acquisition procedure from the next modification period; with systemInfoModification-eDRX, a UE whose cycle is longer applies it from the next eDRX acquisition period. Without these conditions the Short Message causes none of it. -/
abbrev siActsOnShortMessage : Rule (RrcDeed (siShortMessageCases.map (·.1))) where
  sources := [⟨"38.331", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got "Short Message" ∧ siInCases x siShortMessageCases
  demands x := x.done = siDue x siShortMessageCases
  respected := siOn (siShortMessage [siChangeBit]) siFromNextPeriod [inRrc idleState]
  broken := siOn (siShortMessage [siChangeBit]) siFromNextPeriod [inRrc idleState] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def siActsOnShortMessage.watch : Watch siActsOnShortMessage where read := rrcDeeds (siShortMessageCases.map (·.1))

end FiveG.NrRrc
