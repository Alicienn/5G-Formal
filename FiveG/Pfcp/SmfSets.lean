import FiveG.Pfcp.ServiceReading

/-! UPFs controlled by sets of SMFs, and the restoration of sets of PFCP sessions (5.22). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## UPFs controlled by a set of SMFs -/

/-- A UPF that can be controlled by an SMF set, or an MB-UPF by a set of MB-SMFs, supports the procedures of MPAS: one association with each SMF of the set. -/
abbrev severalAssociationsAreSupported : Rule (Service [.supportsSeveralAssociations]) where
  sources := [⟨"29.244", "5.22.1"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.calledFor [(.supportsSeveralAssociations, [[.controlledBySmfSets]])] = true
  demands x := x.done = true
  respected := ⟨.supportsSeveralAssociations, [.controlledBySmfSets], true⟩
  broken := ⟨.supportsSeveralAssociations, [.controlledBySmfSets], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalAssociationsAreSupported.watch : Watch severalAssociationsAreSupported where read := observe (services [.supportsSeveralAssociations])

/-- Such a UPF may also support those of SSET: one association for the whole set. -/
abbrev oneAssociationMayBeSupported : Rule (Service [.supportsOneAssociation]) where
  sources := [⟨"29.244", "5.22.1"⟩]
  strength := .may
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.calledFor [(.supportsOneAssociation, [[.controlledBySmfSets]])] = true
  demands x := x.done = true
  respected := ⟨.supportsOneAssociation, [.controlledBySmfSets], true⟩
  broken := ⟨.supportsOneAssociation, [.controlledBySmfSets], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneAssociationMayBeSupported.watch : Watch oneAssociationMayBeSupported where read := observe (services [.supportsOneAssociation])

/-- With one association for the SMF set, the PFCP Association Setup Request of the SMF has the FQDN of the set as Node ID, and SSET set in the CP Function Features. -/
abbrev oneAssociationStandsForTheSet : Rule (AimSeen [.setWideAssociation]) where
  sources := [⟨"29.244", "5.22.2"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := x.message = .associationSetupRequest ∧ (((x.request.first 60).getD []).head?.map (·.toNat % 16)) = some 2 ∧ ((x.request.first 60).getD []).drop 1 = x.value ∧ x.request.bit 89 4 = true
  respected := { aim := .setWideAssociation, value := [3, 115, 101, 116], message := .associationSetupRequest, request := [(60, [2, 3, 115, 101, 116]), (96, [0, 0, 0, 1]), (89, [8])], after := [] }
  broken := { aim := .setWideAssociation, value := [3, 115, 101, 116], message := .associationSetupRequest, request := [(60, [0, 10, 0, 0, 1]), (89, [8])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneAssociationStandsForTheSet.watch : Watch oneAssociationStandsForTheSet where read := observe (aimsSeen [.setWideAssociation])

/-- With SSET, the SMF set has one single association with the UPF: no other SMF of the set sets up a second one. -/
abbrev associationOfTheSetIsSingle : Rule (Service [.setsUpASecondAssociation]) where
  sources := [⟨"29.244", "5.22.2"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies x := x.calledFor [(.setsUpASecondAssociation, [[.oneAssociationForTheSet]])] = true
  demands x := x.done = false
  respected := ⟨.setsUpASecondAssociation, [.oneAssociationForTheSet], false⟩
  broken := ⟨.setsUpASecondAssociation, [.oneAssociationForTheSet], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associationOfTheSetIsSingle.watch : Watch associationOfTheSetIsSingle where read := observe (services [.setsUpASecondAssociation])

/-- With one association for each SMF of the set, the SMF gives its own Node ID, an FQDN or an IP address, the FQDN of the set as SMF Set ID, the same for all its SMFs, and MPAS in the CP Function Features: in its PFCP Association Setup Request, or in its response when the UPF sets up the association. -/
abbrev eachSmfNamesItsSet : Rule (AimSeen [.ownAssociation]) where
  sources := [⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := x.message ∈ [.associationSetupRequest, .associationSetupResponse] ∧ (x.request.first 60).isSome = true ∧ ((x.request.first 60).getD []).drop 1 ≠ x.value ∧ ((x.request.first 180).getD []).drop 1 = x.value ∧ x.request.bit 89 6 = true
  respected := { aim := .ownAssociation, value := [3, 115, 101, 116], message := .associationSetupRequest, request := [(60, [0, 10, 0, 0, 1]), (96, [0, 0, 0, 1]), (89, [32]), (180, [0, 3, 115, 101, 116])], after := [] }
  broken := { aim := .ownAssociation, value := [3, 115, 101, 116], message := .associationSetupRequest, request := [(60, [2, 3, 115, 101, 116]), (180, [0, 3, 115, 101, 116]), (89, [32])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachSmfNamesItsSet.watch : Watch eachSmfNamesItsSet where read := observe (aimsSeen [.ownAssociation])

/-- Each deed with the circumstances that call for it. -/
def eachSmfHasItsAssociationCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.setsUpItsAssociation, [[.inTheSet]]), (.releasesItsAssociation, [[.leftTheSet]])]
/-- With MPAS, each SMF of the set, also one added later, sets up its own association with the UPF; one that is removed from the set releases it. -/
abbrev eachSmfHasItsAssociation : Rule (Service [.setsUpItsAssociation, .releasesItsAssociation]) where
  sources := [⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies x := x.calledFor eachSmfHasItsAssociationCases = true
  demands x := x.done = true
  respected := ⟨.setsUpItsAssociation, [.inTheSet], true⟩
  broken := ⟨.setsUpItsAssociation, [.inTheSet], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachSmfHasItsAssociation.watch : Watch eachSmfHasItsAssociation where read := observe (services [.setsUpItsAssociation, .releasesItsAssociation])

/-- A message of an SMF that announced SSET or MPAS, in which it can give Alternative SMF IP Addresses. `given`: it has one.
From: 29.244 5.22.2, 29.244 5.22.3 -/
structure AlternativesGiven where
  message : MessageKind
  given : Bool
deriving DecidableEq
def alternativesGiven (s : PfcpStep) : List AlternativesGiven := match s.happens with
  | .passes m _ =>
    let l := m.message.all
    if s.before.side m.source m.target != some .cp || ![CpFeature.smfSetSessions, .smfSetAssociations].any (fun f => s.before.cpAnnounces m.source m.target f l == some true) then []
    else ([.associationSetupRequest, .associationUpdateRequest, .sessionEstablishmentRequest, .sessionModificationRequest, .sessionReportResponse].filter m.message.is).map (⟨·, l.has 178⟩)
  | _ => []
/-- An SMF that uses SSET or MPAS may give Alternative SMF IP Addresses in the PFCP Association Setup Request, in later PFCP Association Update Requests and, for one session, in its PFCP Session Establishment and Modification Requests and Session Report Responses; these last ones are for the UPF to use, if it supports this, instead of those of the association when it moves the session. -/
abbrev alternativesMayBeGiven : Rule (AlternativesGiven) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := x.given = true
  respected := ⟨.associationSetupRequest, true⟩
  broken := ⟨.associationUpdateRequest, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativesMayBeGiven.watch : Watch alternativesMayBeGiven where read := observe alternativesGiven

def fseidsAssigned (s : PfcpStep) : List FseidAssigned := match s.happens with | .acts _ (.assignsFseid x) => [x] | _ => []
/-- The CP F-SEID that an SMF assigns when it establishes a PFCP session is unique within the SMF set. -/
abbrev fseidIsUniqueInTheSet : Rule (FseidAssigned) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := x.fseid ∉ x.others
  respected := ⟨[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], [[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 9]]⟩
  broken := ⟨[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], [[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fseidIsUniqueInTheSet.watch : Watch fseidIsUniqueInTheSet where read := observe fseidsAssigned

/-- The SEID in it may be used by several SMFs of the set, with another address. -/
abbrev seidMayRepeatInTheSet : Rule (FseidAssigned) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := (x.fseid.drop 1).take 8 ∈ x.others.map (fun o => (o.drop 1).take 8)
  respected := ⟨[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], [[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 9]]⟩
  broken := ⟨[2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], [[2, 0, 0, 0, 0, 0, 0, 0, 8, 10, 0, 0, 9]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seidMayRepeatInTheSet.watch : Watch seidMayRepeatInTheSet where read := observe fseidsAssigned

/-- Each deed with the circumstances that call for it. -/
def anySmfMayAskCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.changesTheSessionOfAnother, [[.oneAssociationForTheSet], [.associationForEachSmf]]), (.changesTheAssociationOfTheSet, [[.oneAssociationForTheSet]])]
/-- Any SMF of the set may modify or delete a PFCP session, and, with one association for the set, update or release this association. -/
abbrev anySmfMayAsk : Rule (Service [.changesTheSessionOfAnother, .changesTheAssociationOfTheSet]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF"]
  applies x := x.calledFor anySmfMayAskCases = true
  demands x := x.done = true
  respected := ⟨.changesTheSessionOfAnother, [.oneAssociationForTheSet], true⟩
  broken := ⟨.changesTheSessionOfAnother, [.oneAssociationForTheSet], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anySmfMayAsk.watch : Watch anySmfMayAsk where read := observe (services [.changesTheSessionOfAnother, .changesTheAssociationOfTheSet])

/-- The UPF allows these requests to come from any other SMF of the same set and, with MPAS, from any other association of the set. -/
abbrev otherSmfIsAllowed : Rule (Service [.allowsTheOtherSmf]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.calledFor [(.allowsTheOtherSmf, [[.otherSmfOfTheSetAsks]])] = true
  demands x := x.done = true
  respected := ⟨.allowsTheOtherSmf, [.otherSmfOfTheSetAsks], true⟩
  broken := ⟨.allowsTheOtherSmf, [.otherSmfOfTheSetAsks], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherSmfIsAllowed.watch : Watch otherSmfIsAllowed where read := observe (services [.allowsTheOtherSmf])

/-- With MPAS, an SMF that takes over the control of a PFCP session provides its own Node ID. -/
abbrev newSmfGivesItsNodeId : Rule (AimSeen [.takesControl]) where
  sources := [⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := (x.request.contents 60).contains x.value = true
  respected := { aim := .takesControl, value := [0, 10, 0, 0, 3], message := .sessionModificationRequest, request := [(60, [0, 10, 0, 0, 3])], before := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .takesControl, value := [0, 10, 0, 0, 3], message := .sessionModificationRequest, request := [(57, [2, 0, 0, 0, 0, 0, 0, 0, 70, 10, 0, 0, 3])], before := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSmfGivesItsNodeId.watch : Watch newSmfGivesItsNodeId where read := observe (aimsSeen [.takesControl])

/-- An SMF may give a new CP F-SEID in a PFCP Session Modification Request: at any time, with the address of a new SMF, a new SEID or both, and also when it takes over the session. -/
abbrev fseidMayBeUpdated : Rule (AimSeen [.takesControl, .movesTheSession]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := x.message = .sessionModificationRequest ∧ x.request.has 57 = true
  respected := { aim := .movesTheSession, message := .sessionModificationRequest, request := [(57, [2, 0, 0, 0, 0, 0, 0, 0, 70, 10, 0, 0, 3])], before := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  broken := { aim := .movesTheSession, message := .sessionModificationRequest, request := [(60, [0, 10, 0, 0, 3])], before := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fseidMayBeUpdated.watch : Watch fseidMayBeUpdated where read := observe (aimsSeen [.takesControl, .movesTheSession])


/-! ## From one SMF of a set to another -/

/-- Each deed with the circumstances that call for it. -/
def upfTurnsToAnotherEntityCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.turnsToAnotherEntity, [[.smfDoesNotRespond], [.errorFromTheSmf], [.heartbeatFailed, .associationForEachSmf]])]
/-- The UPF sends the requests for a PFCP session to another PFCP entity of the SMF, or to another SMF of the set, with MPAS one with which it has an association for the same SMF Set ID, when the address in the CP F-SEID does not respond, when a GTP-U Error Indication comes from the SMF for the N4-u tunnel of the session, and, with MPAS, after a heartbeat failure towards this address. -/
abbrev upfTurnsToAnotherEntity : Rule (Service [.turnsToAnotherEntity]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.calledFor upfTurnsToAnotherEntityCases = true
  demands x := x.done = true
  respected := ⟨.turnsToAnotherEntity, [.smfDoesNotRespond], true⟩
  broken := ⟨.turnsToAnotherEntity, [.smfDoesNotRespond], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfTurnsToAnotherEntity.watch : Watch upfTurnsToAnotherEntity where read := observe (services [.turnsToAnotherEntity])

def alternativesChosen (s : PfcpStep) : List AlternativeChosen := match s.happens with | .acts _ (.choosesAlternative x) => [x] | _ => []
/-- The UPF first uses an Alternative SMF IP Address with the PPE flag, whenever that is possible. Otherwise it uses one without this flag; or, with one association for the set, it finds another SMF by the FQDN of the set in the Node ID. -/
abbrev alternativeIsChosenInOrder : Rule (AlternativeChosen) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies _ := True
  demands x := if x.preferredUsable = true then x.way = .preferred else x.way ≠ .preferred ∧ (x.way = .other → x.otherUsable = true) ∧ (x.single = true → x.way ∈ [.other, .foundByTheName])
  respected := ⟨true, false, true, .foundByTheName⟩
  broken := ⟨false, true, true, .other⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeIsChosenInOrder.watch : Watch alternativeIsChosenInOrder where read := observe alternativesChosen

/-- When no address with the PPE flag can be used, the UPF may use an Alternative SMF IP Address without it. -/
abbrev otherAlternativeMayBeUsed : Rule (AlternativeChosen) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .may
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.preferredUsable = false ∧ x.otherUsable = true
  demands x := x.way = .other
  respected := ⟨false, false, true, .other⟩
  broken := ⟨true, false, true, .foundByTheName⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAlternativeMayBeUsed.watch : Watch otherAlternativeMayBeUsed where read := observe alternativesChosen

/-- A request that the UPF sends for a PFCP session to another PFCP entity, or to a new SMF, also after a redirection, has a SEID of zero in its header and the CP F-SEID that the previous SMF assigned. -/
abbrev oldFseidComesAlong : Rule (AimSeen [.towardsAnotherEntity]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies _ := True
  demands x := x.seid = some 0 ∧ x.request.contents 57 = [x.value]
  respected := { aim := .towardsAnotherEntity, value := [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], message := .sessionReportRequest, seid := some 0, request := [(39, [64]), (57, [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1])], after := [] }
  broken := { aim := .towardsAnotherEntity, value := [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1], message := .sessionReportRequest, seid := some 7, request := [(39, [64]), (57, [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldFseidComesAlong.watch : Watch oldFseidComesAlong where read := observe (aimsSeen [.towardsAnotherEntity])

/-- In the PFCP Session Report Request that moves a session towards an alternative SMF, the UPF sets UISR in the Report Type when it has no other report to send, or when uplink payload packets wait for a new N4-u tunnel; in this last case it also sets the flag PPPCP. Otherwise the Report Type is that of the other report. -/
abbrev moveHasItsReportType : Rule (AimSeen [.sessionTurnedAway]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩, ⟨"29.244", "7.5.8.1"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies _ := True
  demands x := (x.request.bit 39 7 = true ↔ bitOf x.value 1 1 = false ∨ bitOf x.value 1 2 = true) ∧ (bitOf x.value 1 2 = true → x.request.bit 161 2 = true) ∧ (bitOf x.value 1 1 = true → [1, 2, 3, 4, 5, 6].any (x.request.bit 39) = true)
  respected := { aim := .sessionTurnedAway, value := [2], message := .sessionReportRequest, seid := some 0, request := [(39, [64]), (57, [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1]), (161, [2]), (382, [1])], after := [] }
  broken := { aim := .sessionTurnedAway, value := [2], message := .sessionReportRequest, seid := some 0, request := [(39, [64])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moveHasItsReportType.watch : Watch moveHasItsReportType where read := observe (aimsSeen [.sessionTurnedAway])

/-- In this request, the UPF may give an SMF Change Reason. -/
abbrev reasonOfTheMoveMayBeGiven : Rule (AimSeen [.sessionTurnedAway]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .may
  actors := ["UPF", "UP function", "MB-UPF"]
  applies _ := True
  demands x := x.request.has 382 = true
  respected := { aim := .sessionTurnedAway, value := [2], message := .sessionReportRequest, seid := some 0, request := [(39, [64]), (57, [2, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 1]), (161, [2]), (382, [1])], after := [] }
  broken := { aim := .sessionTurnedAway, value := [2], message := .sessionReportRequest, seid := some 0, request := [(39, [64])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reasonOfTheMoveMayBeGiven.watch : Watch reasonOfTheMoveMayBeGiven where read := observe (aimsSeen [.sessionTurnedAway])

/-- An SMF that receives a request of a UPF with a SEID of zero and the CP F-SEID of a previous SMF of the set takes over the control of the PFCP session, unless the request has to be redirected to another SMF of the set. -/
abbrev smfTakesTheSessionOver : Rule (Service [.takesTheSessionOver]) where
  sources := [⟨"29.244", "5.22.1"⟩, ⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies x := x.calledFor [(.takesTheSessionOver, [[.askedWithTheOldFseid]])] = true ∧ .otherSmfNeeded ∉ x.known
  demands x := x.done = true
  respected := ⟨.takesTheSessionOver, [.askedWithTheOldFseid], true⟩
  broken := ⟨.takesTheSessionOver, [.askedWithTheOldFseid], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTakesTheSessionOver.watch : Watch smfTakesTheSessionOver where read := observe (services [.takesTheSessionOver])

/-- Each deed with the circumstances that call for it. -/
def requestMayGoToAnotherSmfCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.redirectsTheRequest, [[.sessionRequestOfTheUpf]]), (.forwardsTheRequest, [[.sessionRequestOfTheUpf]])]
/-- An SMF may redirect a PFCP session related request of a UPF to another PFCP entity of the same SMF, or to another SMF of the set, or may itself forward it there. -/
abbrev requestMayGoToAnotherSmf : Rule (Service [.redirectsTheRequest, .forwardsTheRequest]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF"]
  applies x := x.calledFor requestMayGoToAnotherSmfCases = true
  demands x := x.done = true
  respected := ⟨.redirectsTheRequest, [.sessionRequestOfTheUpf], true⟩
  broken := ⟨.redirectsTheRequest, [.sessionRequestOfTheUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayGoToAnotherSmf.watch : Watch requestMayGoToAnotherSmf where read := observe (services [.redirectsTheRequest, .forwardsTheRequest])

/-- A PFCP Session Report Response with the cause "Redirection Requested", and its Alternative SMF IP Addresses.
From: 29.244 5.22.2, 29.244 5.22.3 -/
structure RedirectionSent where
  alternatives : List Octets
deriving DecidableEq
def redirectionsSent (s : PfcpStep) : List RedirectionSent := match s.happens with
  | .passes m _ => if m.message.is .sessionReportResponse && m.message.cause == some 78 then [⟨m.message.all.contents 178⟩] else []
  | _ => []
/-- A response with the cause "Redirection Requested" has the IP address of the new entity. -/
abbrev redirectionNamesTheNewEntity : Rule (RedirectionSent) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := x.alternatives ≠ [] ∧ [] ∉ x.alternatives
  respected := ⟨[[2, 10, 0, 0, 3]]⟩
  broken := ⟨[]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionNamesTheNewEntity.watch : Watch redirectionNamesTheNewEntity where read := observe redirectionsSent

/-- The entity that answers a forwarded request gives the UPF a CP F-SEID with its own IP address, and the same SEID or another one. -/
abbrev newEntityGivesItsFseid : Rule (AimSeen [.answersInstead]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := (x.request.first 57).any (fun o => x.value.isSuffixOf (o.drop 9)) = true ∨ (x.request.first 57).any (fun o => ((o.drop 9).take 4) == x.value) = true
  respected := { aim := .answersInstead, value := [10, 0, 0, 3], message := .sessionReportResponse, request := [(19, [1]), (57, [2, 0, 0, 0, 0, 0, 0, 0, 70, 10, 0, 0, 3]), (21, [1, 0, 0, 0, 9, 10, 0, 0, 3])], after := [] }
  broken := { aim := .answersInstead, value := [10, 0, 0, 3], message := .sessionReportResponse, request := [(19, [1])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEntityGivesItsFseid.watch : Watch newEntityGivesItsFseid where read := observe (aimsSeen [.answersInstead])

/-- It may also give the N4-u F-TEID to which the UPF sends the data from then on. -/
abbrev newEntityMayGiveItsTunnel : Rule (AimSeen [.answersInstead]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩, ⟨"23.527", "4.4.3.2"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF"]
  applies _ := True
  demands x := x.request.has 21 = true
  respected := { aim := .answersInstead, value := [10, 0, 0, 3], message := .sessionReportResponse, request := [(19, [1]), (57, [2, 0, 0, 0, 0, 0, 0, 0, 70, 10, 0, 0, 3]), (21, [1, 0, 0, 0, 9, 10, 0, 0, 3])], after := [] }
  broken := { aim := .answersInstead, value := [10, 0, 0, 3], message := .sessionReportResponse, request := [(19, [1]), (57, [2, 0, 0, 0, 0, 0, 0, 0, 70, 10, 0, 0, 3])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEntityMayGiveItsTunnel.watch : Watch newEntityMayGiveItsTunnel where read := observe (aimsSeen [.answersInstead])

/-- When an accepted PFCP Session Report Response gives a new N4-u F-TEID, the UPF sends the data for the SMF there. -/
abbrev newTunnelIsUsed : Rule (Handling [.sendsToTheNewTunnel]) where
  sources := [⟨"29.244", "7.5.9.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .newTunnelToTheSmf ∈ x.known
  demands x := x.done = true
  respected := ⟨.sendsToTheNewTunnel, [.newTunnelToTheSmf], true⟩
  broken := ⟨.sendsToTheNewTunnel, [.newTunnelToTheSmf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newTunnelIsUsed.watch : Watch newTunnelIsUsed where read := observe (handlings [.sendsToTheNewTunnel])


/-! ## Restoration within a set of SMFs -/

/-- When a heartbeat failure is detected towards the address in the CP F-SEID, the UPF starts the SMF restoration procedures for the PFCP sessions that other SMFs of the set can control. -/
abbrev heartbeatFailureStartsRestoration : Rule (Service [.startsTheSmfRestoration]) where
  sources := [⟨"29.244", "5.22.2"⟩, ⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.calledFor [(.startsTheSmfRestoration, [[.heartbeatFailed]])] = true
  demands x := x.done = true
  respected := ⟨.startsTheSmfRestoration, [.heartbeatFailed], true⟩
  broken := ⟨.startsTheSmfRestoration, [.heartbeatFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartbeatFailureStartsRestoration.watch : Watch heartbeatFailureStartsRestoration where read := observe (services [.startsTheSmfRestoration])

/-- When the association with one SMF of the set is released, or removed after a failure, while the UPF has another one with an SMF of the set, the UPF moves the PFCP sessions of this SMF to other SMFs of the set. -/
abbrev sessionsMoveToTheSet : Rule (Service [.movesItsSessions]) where
  sources := [⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.calledFor [(.movesItsSessions, [[.associationReleased, .anotherAssociationRemains], [.failedPeerRemoved, .anotherAssociationRemains]])] = true
  demands x := x.done = true
  respected := ⟨.movesItsSessions, [.associationReleased, .anotherAssociationRemains], true⟩
  broken := ⟨.movesItsSessions, [.associationReleased, .anotherAssociationRemains], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsMoveToTheSet.watch : Watch sessionsMoveToTheSet where read := observe (services [.movesItsSessions])

/-- With MPAS, the SMF or the UPF that detects a failure of the other one removes the association locally. -/
abbrev failedPeerLosesItsAssociation : Rule (Service [.removesTheAssociation]) where
  sources := [⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["SMF", "UPF", "CP function", "UP function"]
  applies x := x.calledFor [(.removesTheAssociation, [[.associationForEachSmf, .peerFailed]])] = true
  demands x := x.done = true
  respected := ⟨.removesTheAssociation, [.associationForEachSmf, .peerFailed], true⟩
  broken := ⟨.removesTheAssociation, [.associationForEachSmf, .peerFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPeerLosesItsAssociation.watch : Watch failedPeerLosesItsAssociation where read := observe (services [.removesTheAssociation])

/-- To move to another SMF set with all its PFCP sessions, an SMF may give the SMF Set ID of the new set in a PFCP Association Update. -/
abbrev setIdMayBeUpdated : Rule (Service [.updatesItsSetId]) where
  sources := [⟨"29.244", "5.22.3"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF"]
  applies x := x.calledFor [(.updatesItsSetId, [[.movesToAnotherSet]])] = true
  demands x := x.done = true
  respected := ⟨.updatesItsSetId, [.movesToAnotherSet], true⟩
  broken := ⟨.updatesItsSetId, [.movesToAnotherSet], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setIdMayBeUpdated.watch : Watch setIdMayBeUpdated where read := observe (services [.updatesItsSetId])

/-- Each deed with the circumstances that call for it. -/
def newSetIdIsUsedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.keepsTheSessionsOfTheSmf, [[.newSetIdReceived]]), (.usesTheNewSetId, [[.newSetIdReceived]])]
/-- When a PFCP Association Update Request has a new SMF Set ID, the UPF keeps the PFCP sessions of this SMF, and uses the new SMF Set ID if it has to select another SMF for them later. -/
abbrev newSetIdIsUsed : Rule (Service [.keepsTheSessionsOfTheSmf, .usesTheNewSetId]) where
  sources := [⟨"29.244", "5.22.3"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.calledFor newSetIdIsUsedCases = true
  demands x := x.done = true
  respected := ⟨.keepsTheSessionsOfTheSmf, [.newSetIdReceived], true⟩
  broken := ⟨.keepsTheSessionsOfTheSmf, [.newSetIdReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSetIdIsUsed.watch : Watch newSetIdIsUsed where read := observe (services [.keepsTheSessionsOfTheSmf, .usesTheNewSetId])

/-- The Group Ids, IE type 291, or the FQ-CSIDs, 65, that a message of an SMF gives to a PFCP session, when the UP function announced RESPS and the SMF announced SSET or MPAS.
From: 29.244 5.22.4 -/
structure RestorationId where
  message : MessageKind
  type : Nat
  count : Nat
deriving DecidableEq
def restorationIds (s : PfcpStep) : List RestorationId := match s.happens with
  | .passes m _ =>
    let kinds := [MessageKind.sessionEstablishmentRequest, .sessionModificationRequest, .sessionReportResponse].filter m.message.is
    if kinds.isEmpty || s.before.upAnnounces m.source m.target .sessionRestoration != some true || ![CpFeature.smfSetSessions, .smfSetAssociations].any (fun f => s.before.cpAnnounces m.source m.target f == some true) then []
    else kinds.flatMap fun k => [291, 65].map fun t => ⟨k, t, (m.message.all.contents t).length⟩
  | _ => []
/-- An SMF of a set may give a PFCP session a globally unique Group Id when it establishes the session, and update it in a PFCP Session Modification Request; or, with partial failure handling, assign it an FQ-CSID. An SMF that receives PFCP Session Report Requests for sessions moved to it may give a new one of either in its response. -/
abbrev restorationIdMayBeGiven : Rule (RestorationId) where
  sources := [⟨"29.244", "5.22.4"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF", "PGW-C"]
  applies _ := True
  demands x := x.count ≠ 0
  respected := ⟨.sessionEstablishmentRequest, 291, 1⟩
  broken := ⟨.sessionModificationRequest, 291, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationIdMayBeGiven.watch : Watch restorationIdMayBeGiven where read := observe restorationIds

/-- A PFCP session has at most one Group Id. -/
abbrev oneGroupIdAtMost : Rule (RestorationId) where
  sources := [⟨"29.244", "5.22.4"⟩]
  strength := .must
  actors := ["SMF", "CP function", "MB-SMF", "PGW-C"]
  applies x := x.type = 291
  demands x := x.count ≤ 1
  respected := ⟨.sessionEstablishmentRequest, 291, 1⟩
  broken := ⟨.sessionEstablishmentRequest, 291, 2⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneGroupIdAtMost.watch : Watch oneGroupIdAtMost where read := observe restorationIds

/-- The UP function stores the Group Id of a PFCP session. -/
abbrev groupIdIsStored : Rule (Service [.storesTheGroupId]) where
  sources := [⟨"29.244", "5.22.4"⟩]
  strength := .must
  actors := ["UPF", "UP function", "MB-UPF"]
  applies x := x.calledFor [(.storesTheGroupId, [[.groupIdReceived]])] = true
  demands x := x.done = true
  respected := ⟨.storesTheGroupId, [.groupIdReceived], true⟩
  broken := ⟨.storesTheGroupId, [.groupIdReceived], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupIdIsStored.watch : Watch groupIdIsStored where read := observe (services [.storesTheGroupId])

/-- Each deed with the circumstances that call for it. -/
def sessionsMayBeMovedTogetherCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.asksToMoveSessions, [[.byFqCsid], [.byGroupId], [.byCpAddress]])]
/-- An SMF of the set may ask the UP function, with a PFCP Session Set Modification Request, to send the PFCP Session Report Requests for a set of sessions to the same or to another SMF. It names the sessions by FQ-CSIDs, by Group Ids or by addresses of the CP function, and may give different sets different addresses. -/
abbrev sessionsMayBeMovedTogether : Rule (Service [.asksToMoveSessions]) where
  sources := [⟨"29.244", "5.22.4"⟩, ⟨"23.527", "4.7.3"⟩]
  strength := .may
  actors := ["SMF", "CP function", "MB-SMF", "PGW-C"]
  applies x := x.calledFor sessionsMayBeMovedTogetherCases = true
  demands x := x.done = true
  respected := ⟨.asksToMoveSessions, [.byFqCsid], true⟩
  broken := ⟨.asksToMoveSessions, [.byFqCsid], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsMayBeMovedTogether.watch : Watch sessionsMayBeMovedTogether where read := observe (services [.asksToMoveSessions])

end FiveG.Pfcp
