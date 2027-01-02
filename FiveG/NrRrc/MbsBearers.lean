import FiveG.NrRrc.MbsMcch

/-! The MRBs of MBS broadcast (38.331 5.9.3) and of MBS multicast in RRC_INACTIVE (5.10.3): when they are established and released, and how. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc interestedInBroadcast)

/-! ## Broadcast MRBs: when -/

/-- Causes: the UE is to start, or to stop, the reception of a session of an MBS broadcast service, for one of the reasons of 5.9.3.2. Facts: it is MBS ISA capable; the service is associated with an ISA; the UE is in this ISA; its active BWP has the common search space of searchSpaceMTCH or searchSpaceMCCH. -/
def mbsStartsSession := meetsInRrc "start of the reception of a session of an MBS broadcast service of interest"
def mbsStopsSession := meetsInRrc "end of the reception of a session of an MBS broadcast service"
def mbsIsaCapable := supporting "MBS ISA"
def mbsHasIsa := fact "with an ISA associated with the MBS broadcast service"
def mbsInIsa := fact "located within the ISA associated with the MBS broadcast service"
def mbsMtchBwp := fact "with an active BWP that has the common search space of searchSpaceMTCH or searchSpaceMCCH"
def mbsBearerUe : SiCase := fun x => x.is mbsCapable && mbsWants x && (siIdleOrInactive x || (x.inState connectedState && x.is mbsMtchBwp)) && (x.isNot mbsIsaCapable || x.isNot mbsHasIsa || x.is mbsInIsa)
def mbsEstablishment := actsAs "5.9.3.3"
def mbsRelease := actsAs "5.9.3.4"
/-- To start the reception of a session of an MBS broadcast service that it is interested in, the UE applies the broadcast MRB establishment. This is for an MBS capable UE, interested in the service or receiving it, in RRC_IDLE, RRC_INACTIVE, or RRC_CONNECTED with an active BWP that has the common search space of searchSpaceMTCH or searchSpaceMCCH; an MBS ISA capable UE must also be within the ISA associated with the service, if there is one. Another UE does not apply it. -/
abbrev mbsEstablishesWhen : Rule (RrcDeed [mbsEstablishment]) where
  sources := [⟨"38.331", "5.9.3.1"⟩, ⟨"38.331", "5.9.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = mbsStartsSession
  demands x := x.done = mbsBearerUe (x.retag [])
  respected := siOn mbsStartsSession mbsEstablishment [inRrc idleState, mbsCapable, interestedInBroadcast]
  broken := siOn mbsStartsSession mbsEstablishment [inRrc idleState, mbsCapable, interestedInBroadcast, mbsIsaCapable, mbsHasIsa]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsEstablishesWhen.watch : Watch mbsEstablishesWhen where read := rrcDeeds [mbsEstablishment]

/-- To stop the reception of a session of an MBS broadcast service, the UE applies the broadcast MRB release. -/
abbrev mbsReleasesWhen : Rule (RrcDeed [mbsRelease]) where
  sources := [⟨"38.331", "5.9.3.1"⟩, ⟨"38.331", "5.9.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = mbsStopsSession
  demands x := x.done = true
  respected := siOn mbsStopsSession mbsRelease
  broken := siOn mbsStopsSession mbsRelease [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsReleasesWhen.watch : Watch mbsReleasesWhen where read := rrcDeeds [mbsRelease]

/-! ## The establishment and the release of an MRB -/

/-- Causes: a broadcast MRB, or a multicast one, is established; is released. Facts: an SDAP entity exists for the mbs-SessionId; another MRB is associated with it; the UE is told to stop monitoring the G-RNTI. -/
def mbsEstablishing (which : String) : Act := meetsInRrc "establishment of an MRB" which
def mbsReleasing (which : String) : Act := meetsInRrc "release of an MRB" which
def mbsSdapThere := fact "with an SDAP entity for the mbs-SessionId"
def mbsSdapUsed := fact "with an MRB still associated with the SDAP entity of the mbs-SessionId"
def mbsGRntiStopped := fact "indicated to stop monitoring the G-RNTI of the session"
/-- The names of the fields, for broadcast and for multicast. -/
def mbsNames : List (String × String × String × String × String) :=
  [("broadcast", "MRB-InfoBroadcast, and the configuration of 9.1.1.7", "mbs-SessionInfoList", "searchSpaceMTCH", "MBSBroadcastConfiguration"), ("multicast", "mrb-ListMulticast", "mbs-SessionInfoListMulticast", "searchSpaceMulticastMTCH", "MBSMulticastConfiguration")]
def mbsSdapUp := carriesOut "establishment of an SDAP entity as 37.324 5.1.1 says"
def mbsSdapDown := carriesOut "release of the SDAP entity as 37.324 5.1.2 says"
def mbsPlane (what : String) : Act := informsUpper (what ++ " of the user plane resources for the mbs-SessionId")
def mbsUpCase (which : String) : SiCase := fun x => x.cause == mbsEstablishing which
def mbsUpCases : List (Act × SiCase) := mbsNames.flatMap (fun (w, mrb, session, search, _) =>
  [(carriesOut ("establishment of a PDCP entity and an RLC entity by " ++ mrb), mbsUpCase w), (carriesOut ("configuration of the physical layer by " ++ session ++ ", " ++ search ++ " and pdsch-ConfigMTCH"), mbsUpCase w)]) ++
  [(carriesOut "configuration of the MAC layer by mtch-SchedulingInfo", fun x => x.is (configuredWith "mtch-SchedulingInfo")), (mbsSdapUp, siNone [mbsSdapThere]), (mbsPlane "establishment", siNone [mbsSdapThere]),
   (carriesOut "reception of DL-SCH for the broadcast MRB, on the cell of MBSBroadcastConfiguration, with g-RNTI and, if included, mtch-SchedulingInfo", mbsUpCase "broadcast"), (carriesOut "reception of DL-SCH for the multicast MRB with g-RNTI and, if included, mtch-SchedulingInfo", fun x => mbsUpCase "multicast" x && x.isNot mbsGRntiStopped)]
/-- When it establishes an MRB, the UE establishes a PDCP and an RLC entity: for broadcast by MRB-InfoBroadcast of MBSBroadcastConfiguration and by 9.1.1.7, for multicast by mrb-ListMulticast of MBSMulticastConfiguration. It configures MAC by mtch-SchedulingInfo, if included, and the physical layer by mbs-SessionInfoList, searchSpaceMTCH and pdsch-ConfigMTCH, or, for multicast, mbs-SessionInfoListMulticast, searchSpaceMulticastMTCH and pdsch-ConfigMTCH.
    If, and only if, there is no SDAP entity for the mbs-SessionId, it establishes one as 37.324 says and tells upper layers that the user plane resources of the session are established.
    It then receives DL-SCH for the MRB with g-RNTI, and mtch-SchedulingInfo if included: for broadcast on the cell where it received the message; for multicast unless it is told to stop monitoring this G-RNTI. -/
abbrev mbsEstablishes : Rule (RrcDeed (mbsUpCases.map (·.1))) where
  sources := [⟨"38.331", "5.9.3.3"⟩, ⟨"38.331", "5.10.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (mbsKinds.map mbsEstablishing).contains x.cause = true ∧ siInCases x mbsUpCases
  demands x := x.done = siDue x mbsUpCases
  respected := siOn (mbsEstablishing "broadcast") mbsSdapUp
  broken := siOn (mbsEstablishing "multicast") mbsSdapUp [mbsSdapThere]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsEstablishes.watch : Watch mbsEstablishes where read := rrcDeeds (mbsUpCases.map (·.1))

def mbsDownCases : List (Act × SiCase) := [(carriesOut "release of the PDCP entity and the RLC entity of the MRB, with the related MAC and physical layer configuration", siAlways), (mbsSdapDown, siNone [mbsSdapUsed]), (mbsPlane "release", siNone [mbsSdapUsed])]
/-- When it releases a broadcast or a multicast MRB, the UE releases its PDCP and RLC entities with the related MAC and physical layer configuration. If, and only if, no MRB is associated any more with the SDAP entity of the mbs-SessionId, it releases this entity as 37.324 says, and tells upper layers that the user plane resources of the session are released. -/
abbrev mbsReleases : Rule (RrcDeed (mbsDownCases.map (·.1))) where
  sources := [⟨"38.331", "5.9.3.4"⟩, ⟨"38.331", "5.10.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (mbsKinds.map mbsReleasing).contains x.cause = true ∧ siInCases x mbsDownCases
  demands x := x.done = siDue x mbsDownCases
  respected := siOn (mbsReleasing "broadcast") mbsSdapDown
  broken := siOn (mbsReleasing "broadcast") mbsSdapDown [mbsSdapUsed]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsReleases.watch : Watch mbsReleases where read := rrcDeeds (mbsDownCases.map (·.1))

/-! ## Multicast MRBs when the UE moves -/

/-- Causes, for a UE that receives multicast in RRC_INACTIVE: its PTM configuration is updated by multicast MCCH; it moves to another cell; it goes from RRC_CONNECTED to RRC_INACTIVE in the same cell; it goes back to RRC_CONNECTED. Fact: the PDCP COUNT of the MRB is synchronized within the RNA in the new cell. -/
def mbsPtmUpdated := meetsInRrc "PTM configuration updated via multicast MCCH"
def mbsMoves := meetsInRrc "selection or reselection of a cell by a UE that receives multicast in RRC_INACTIVE"
def mbsInactiveSame := meetsInRrc "transition from RRC_CONNECTED to RRC_INACTIVE in the same cell"
def mbsBackConnected := meetsInRrc "transition from RRC_INACTIVE to RRC_CONNECTED"
def mbsCountSynced := fact "in a cell where the PDCP COUNT of the multicast MRB is synchronized within the RNA"
def mbsModifies := carriesOut "modification of the multicast MRB"
def mbsRebuilds := carriesOut "release and establishment of the multicast MRB"
/-- When the PTM configuration is updated via multicast MCCH, and when it moves to a cell where the PDCP COUNT of the multicast MRB is not synchronized within the RNA, the UE may modify the MRB, or release it and establish it. When it moves to a cell where this COUNT is synchronized, it may modify the MRB. -/
abbrev mbsMayChange : Rule (RrcDeed [mbsModifies, mbsRebuilds]) where
  sources := [⟨"38.331", "5.10.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.cause = mbsPtmUpdated ∨ (x.cause = mbsMoves ∧ (x.isDeed mbsModifies || x.isNot mbsCountSynced) = true)
  demands x := x.done = true
  respected := siOn mbsMoves mbsModifies [mbsCountSynced]
  broken := siOn mbsPtmUpdated mbsRebuilds [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMayChange.watch : Watch mbsMayChange where read := rrcDeeds [mbsModifies, mbsRebuilds]

def mbsMoveCases : List (Act × SiCase) := [(macReset, siAlways), (tellsLower "PDCP COUNT of the multicast MRB not synchronized", siNone [mbsCountSynced])]
/-- A UE that receives multicast in RRC_INACTIVE resets MAC when it selects or re-selects a cell. If the PDCP COUNT of a multicast MRB is not synchronized in the new cell, and only then, it tells lower layers so. -/
abbrev mbsMovesCell : Rule (RrcDeed (mbsMoveCases.map (·.1))) where
  sources := [⟨"38.331", "5.10.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = mbsMoves ∧ siInCases x mbsMoveCases
  demands x := x.done = siDue x mbsMoveCases
  respected := siOn mbsMoves (tellsLower "PDCP COUNT of the multicast MRB not synchronized")
  broken := siOn mbsMoves (tellsLower "PDCP COUNT of the multicast MRB not synchronized") [mbsCountSynced]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMovesCell.watch : Watch mbsMovesCell where read := rrcDeeds (mbsMoveCases.map (·.1))

def mbsGoesOn := carriesOut "use in RRC_INACTIVE of the multicast MRBs of RRC_CONNECTED, with the same LCIDs"
/-- When it goes from RRC_CONNECTED to RRC_INACTIVE in the same cell, the UE may go on with the multicast MRBs of RRC_CONNECTED, which then keep their LCIDs. -/
abbrev mbsMayGoOn : Rule (RrcDeed [mbsGoesOn]) where
  sources := [⟨"38.331", "5.10.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.cause = mbsInactiveSame
  demands x := x.done = true
  respected := siOn mbsInactiveSame mbsGoesOn
  broken := siOn mbsInactiveSame mbsGoesOn [] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsMayGoOn.watch : Watch mbsMayGoOn where read := rrcDeeds [mbsGoesOn]

def mbsFullConfig := fact "indicated to perform a full configuration"
def mbsBackCases : List (Act × SiCase) := [(releasing "multicast MRBs configured in RRCRelease or on multicast MCCH", siAlways), (carriesOut "delta configuration on the stored MRB configuration of RRC_CONNECTED", siNone [mbsFullConfig])]
/-- When it goes from RRC_INACTIVE to RRC_CONNECTED, the UE releases the MRBs that RRCRelease or multicast MCCH configured, and, unless it is told to perform a full configuration, applies a delta configuration on the MRB configuration stored from RRC_CONNECTED. -/
abbrev mbsReturns : Rule (RrcDeed (mbsBackCases.map (·.1))) where
  sources := [⟨"38.331", "5.10.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = mbsBackConnected ∧ siInCases x mbsBackCases
  demands x := x.done = siDue x mbsBackCases
  respected := siOn mbsBackConnected (carriesOut "delta configuration on the stored MRB configuration of RRC_CONNECTED")
  broken := siOn mbsBackConnected (carriesOut "delta configuration on the stored MRB configuration of RRC_CONNECTED") [mbsFullConfig]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsReturns.watch : Watch mbsReturns where read := rrcDeeds (mbsBackCases.map (·.1))

/-- A UE receives a broadcast session, then stops; another receives multicast in RRC_INACTIVE, moves, and goes back to RRC_CONNECTED. -/
def mbsBearersScenario : List Event := siCourse
  [siPlain mbsStartsSession [inRrc idleState, mbsCapable, interestedInBroadcast] [mbsEstablishment] ++ siTurn (mbsEstablishing "broadcast") [] mbsUpCases ++ siPlain mbsStopsSession [] [mbsRelease] ++ siTurn (mbsReleasing "broadcast") [] mbsDownCases,
   siPlain mbsInactiveSame [inRrc inactiveState, siMulticastInactive] [mbsGoesOn] ++ siTurn mbsMoves [] mbsMoveCases ++ uponCause mbsPtmUpdated [mbsModifies] ++ siTurn mbsBackConnected [] mbsBackCases]
def mbsBearersSubject : Subject where
  title := "MRBs of MBS broadcast and of multicast in RRC_INACTIVE"
  members := [⟨mbsEstablishesWhen.watch⟩, ⟨mbsReleasesWhen.watch⟩, ⟨mbsEstablishes.watch⟩, ⟨mbsReleases.watch⟩, ⟨mbsMayChange.watch⟩, ⟨mbsMovesCell.watch⟩, ⟨mbsMayGoOn.watch⟩, ⟨mbsReturns.watch⟩]
  scenario := mbsBearersScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
