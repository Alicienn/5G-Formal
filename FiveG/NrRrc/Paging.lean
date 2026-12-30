import FiveG.NrRrc.Reading

/-! Paging (38.331 5.3.2): what the network puts in a Paging message, and what a UE does with it.

## How paging is written

* A Paging message has one field `ue-Identity` for each PagingRecord, its value being the identity itself, in any spelling that is the same for the UE; `accessType <identity>` when that record has accessType; `pagingCause <identity>` when a paging cause is determined for it.
  It has one field `tmgi` for each TMGI of its pagingGroupList, `inactiveReceptionAllowed` with the TMGI for each one that has that indication, and `mt-SDT` with the value `present` when it has the mt-SDT indication.
* A PagingRecord that an L2 U2N Remote UE gets from its connected parent L2 U2N Relay UE in a UuMessageTransferSidelink is written as a Paging message with that one record, received with the way `fromRelay`.
* The identities of the UE are stored values: `hasValue pagingFullIRnti _` for the fullI-RNTI that it stored, `hasValue pagingUpperIdentity _` for the identity that upper layers allocated.
* The MBS sessions are facts: `pagingJoined t` (the UE has joined the session of TMGI `t`), `pagingInactiveReception t` (it is configured to receive this multicast session in RRC_INACTIVE).
* The network pages at the paging occasion of a UE: its cause is then `meetsInRrc pagingOccasion`.
* Forwarding a TMGI to upper layers is `pagingTmgi t`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word)

/-! ## Words of this clause -/

def pagingFullIRnti := "fullI-RNTI stored by the UE"
def pagingUpperIdentity := "UE identity allocated by upper layers"
/-- Cause of the network: the paging occasion of a UE, as 38.304 gives it. -/
def pagingOccasion := "paging occasion of the UE of 38.304"
def pagingJoined (tmgi : String) : Act := { verb := "has joined the MBS session of the TMGI", value := tmgi }
def pagingInactiveReception (tmgi : String) : Act := { verb := "is configured to receive in RRC_INACTIVE the multicast session of the TMGI", value := tmgi }
/-- Facts: upper layers configured the UE with Access Identity 1; with Access Identity 2; with one or more of the Access Identities 11 to 15. -/
def pagingAi1 := fact "configured by upper layers with Access Identity 1"
def pagingAi2 := fact "configured by upper layers with Access Identity 2"
def pagingAiHigh := fact "configured by upper layers with an Access Identity from 11 to 15"
/-- Facts: upper layers indicate that they support the paging cause; the conditions of 5.3.13.1b to initiate SDT for a resumption on RAN paging are met. -/
def pagingCauseSupported := fact "told by upper layers that they support the paging cause"
def pagingSdtConditions := fact "meeting the conditions of 5.3.13.1b for SDT in a resumption on RAN paging"
/-- Facts on multicast in RRC_INACTIVE: G-RNTIs are configured for the TMGIs; the UE was notified to stop monitoring the G-RNTI of all the joined multicast sessions configured for RRC_INACTIVE;
of at least one session of the pagingGroupList whose PTM configuration was not in RRCRelease; multicast MCCH is present. -/
def pagingGRntiConfigured := fact "configured with the G-RNTIs of the TMGIs of the paging"
def pagingStoppedAll := fact "notified to stop monitoring the G-RNTI of every joined multicast session configured for RRC_INACTIVE"
def pagingStoppedOneWithoutPtm := fact "notified to stop monitoring the G-RNTI of a paged multicast session without PTM configuration in RRCRelease"
def pagingMcchPresent := fact "with multicast MCCH present"
/-- Fact of an L2 U2N Relay UE in single hop, or L2 Last U2N Relay UE: a remote or child UE gave this identity in sl-PagingIdentityRemoteUE of a RemoteUEInformationSidelink. -/
def pagingRemoteIdentity (identity : String) : Act := { verb := "holds from RemoteUEInformationSidelink the paging identity", value := identity }

/-- Deeds: forward to upper layers the ue-Identity, the accessType, the paging cause, a TMGI. -/
def pagingForwardsIdentity := forwardsUpper "ue-Identity"
def pagingForwardsAccessType := forwardsUpper "accessType"
def pagingForwardsCause := forwardsUpper "paging cause"
def pagingTmgiKind := forwardsUpper "TMGI"
def pagingTmgi (tmgi : String) : Act := pagingTmgiKind.of (letters tmgi)
/-- Deeds of an RRC_INACTIVE UE paged for multicast: start monitoring the G-RNTIs, apply the multicast PTM configuration of RRCRelease, start monitoring the Multicast MCCH-RNTI, acquire MBSMulticastConfiguration on multicast MCCH. -/
def pagingMonitorsGRnti := carriesOut "start of the monitoring of the G-RNTIs of the paged TMGIs"
def pagingAppliesPtm := applying "multicast PTM configuration of RRCRelease"
def pagingMonitorsMcch := carriesOut "start of the monitoring of the Multicast MCCH-RNTI"
def pagingAcquiresMulticast := carriesOut "acquisition of MBSMulticastConfiguration on multicast MCCH"
/-- The resumption of 5.3.13 with each resumeCause that paging can ask for. -/
def pagingResumes : List Act := ["mps-PriorityAccess", "mcs-PriorityAccess", "highPriorityAccess", "mt-SDT", "mt-Access"].map (fun c => initiates "5.3.13" c)

/-! ## What the message says to the UE -/

def pagingRecords (m : RrcMessage) : List String := m.all ueIdentity
/-- A record matches the stored fullI-RNTI; the identity of upper layers. -/
def pagingMatchesFull {l : List Act} (x : RrcDeed l) : Bool := (x.value pagingFullIRnti).any fun v => (pagingRecords x.message).contains v
def pagingMatchesUpper {l : List Act} (x : RrcDeed l) : Bool := (x.value pagingUpperIdentity).any fun v => (pagingRecords x.message).contains v
/-- The record that matches the identity of upper layers, when it is not also the stored fullI-RNTI. -/
def pagingUpperRecord {l : List Act} (x : RrcDeed l) : Option String :=
  (x.value pagingUpperIdentity).filter fun v => (pagingRecords x.message).contains v && x.value pagingFullIRnti != some v
/-- A record is for this UE as upper layers know it: in RRC_IDLE, it matches their identity; in RRC_INACTIVE, it matches their identity and not the stored fullI-RNTI. -/
def pagingCnRecord {l : List Act} (x : RrcDeed l) : Option String :=
  if x.inState idleState then (x.value pagingUpperIdentity).filter fun v => (pagingRecords x.message).contains v
  else if x.inState inactiveState then pagingUpperRecord x else none
/-- The TMGIs of the pagingGroupList whose session the UE has joined. -/
def pagingJoinedListed {l : List Act} (x : RrcDeed l) : List String := (x.message.all tmgiField).filter fun t => x.is (pagingJoined t)
/-- The resumeCause that the Access Identities ask for, if one does. -/
def pagingIdentityCause {l : List Act} (x : RrcDeed l) : Option String :=
  if x.is pagingAi1 then some "mps-PriorityAccess" else if x.is pagingAi2 then some "mcs-PriorityAccess" else if x.is pagingAiHigh then some "highPriorityAccess" else none
/-- MT-SDT is possible: the indication is there, 5.3.13.1b allows it, and the pagingGroupList is absent, or has no joined session, or all the joined sessions of it are configured for RRC_INACTIVE with inactiveReceptionAllowed. -/
def pagingMtSdt {l : List Act} (x : RrcDeed l) : Bool :=
  let j := pagingJoinedListed x
  x.message.has mtSdtIndication && x.is pagingSdtConditions &&
    (!x.message.has tmgiField || j.isEmpty || j.all fun t => x.is (pagingInactiveReception t) && x.message.says "inactiveReceptionAllowed" t)
/-- An RRC_INACTIVE UE paged for joined MBS sessions, without a record that matches either of its identities (or without records). -/
def pagingGroupOnly {l : List Act} (x : RrcDeed l) : Bool :=
  x.inState inactiveState && !(pagingJoinedListed x).isEmpty && ((pagingRecords x.message).isEmpty || (!pagingMatchesFull x && !pagingMatchesUpper x))
/-- One of its joined paged sessions is not configured for RRC_INACTIVE; one lacks inactiveReceptionAllowed. -/
def pagingNotAllInactive {l : List Act} (x : RrcDeed l) : Bool := (pagingJoinedListed x).any fun t => x.isNot (pagingInactiveReception t)
def pagingAllowanceMissing {l : List Act} (x : RrcDeed l) : Bool := (pagingJoinedListed x).any fun t => !x.message.says "inactiveReceptionAllowed" t
/-- The resumeCause that 5.3.2.3 asks for: on RAN paging, from the Access Identities, else mt-SDT when possible, else mt-Access; on paging for multicast, from the Access Identities, else mt-Access. `none`: no resumption is asked. -/
def pagingResumeCause {l : List Act} (x : RrcDeed l) : Option String :=
  if x.inState inactiveState && pagingMatchesFull x then some ((pagingIdentityCause x).getD (if pagingMtSdt x then "mt-SDT" else "mt-Access"))
  else if pagingGroupOnly x && pagingNotAllInactive x then some ((pagingIdentityCause x).getD "mt-Access") else none
/-- What an RRC_INACTIVE UE paged only for multicast sessions configured for RRC_INACTIVE does: 5.3.13.1d when one lacks inactiveReceptionAllowed; otherwise it monitors the G-RNTIs, if configured, and then applies the PTM configuration and acquires the configuration as its notifications say. -/
def pagingGroupDeedDue {l : List Act} (x : RrcDeed l) : Bool :=
  let resume := pagingNotAllInactive x; let oneD := !resume && pagingAllowanceMissing x; let monitor := !resume && !oneD
  let all := x.is pagingStoppedAll; let one := x.is pagingStoppedOneWithoutPtm
  if x.isDeed (actsAs "5.3.13.1d") then oneD
  else if x.isDeed pagingMonitorsGRnti then monitor && x.is pagingGRntiConfigured
  else if x.isDeed pagingAppliesPtm then monitor && (all || one)
  else if x.isDeed pagingMonitorsMcch then monitor && all && x.is pagingMcchPresent
  else monitor && ((all && x.is pagingMcchPresent) || (!all && one))
def pagingGroupDeeds : List Act := [actsAs "5.3.13.1d", pagingMonitorsGRnti, pagingAppliesPtm, pagingMonitorsMcch, pagingAcquiresMulticast]

/-! ## The network -/

/-- The network sends the Paging message at the paging occasion of the UE, as 38.304 gives it. -/
abbrev pagingAtOccasion : Rule (RrcDeed [submission paging]) where
  sources := [⟨"38.331", "5.3.2.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits paging ∧ x.done = true
  demands x := x.after (meetsInRrc pagingOccasion) = true
  respected := upon (meetsInRrc pagingOccasion) (submitsRrc { name := paging, fields := [(ueIdentity, "a")] })
  broken := upon (meetsInRrc "something else") (submitsRrc { name := paging, fields := [(ueIdentity, "a")] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingAtOccasion.watch : Watch pagingAtOccasion where read := rrcDeeds [submission paging]

/-- The network may page several UEs in one Paging message, with one PagingRecord for each of them. -/
abbrev pagingSeveralUes : Rule (RrcDeed [submission paging]) where
  sources := [⟨"38.331", "5.3.2.2"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.submits paging ∧ (pagingRecords x.sent).length ≥ 2
  demands x := x.done = true
  respected := upon (meetsInRrc pagingOccasion) (submitsRrc { name := paging, fields := [(ueIdentity, "a"), (ueIdentity, "b")] })
  broken := upon (meetsInRrc pagingOccasion) (submitsRrc { name := paging, fields := [(ueIdentity, "a"), (ueIdentity, "b")] }) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingSeveralUes.watch : Watch pagingSeveralUes where read := rrcDeeds [submission paging]

/-- The network may put one or more TMGIs in a Paging message, to page the UEs of these MBS multicast sessions. -/
abbrev pagingWithTmgis : Rule (RrcDeed [submission paging]) where
  sources := [⟨"38.331", "5.3.2.2"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.submits paging ∧ x.sent.has tmgiField
  demands x := x.done = true
  respected := upon (meetsInRrc pagingOccasion) (submitsRrc { name := paging, fields := [(tmgiField, "t")] })
  broken := upon (meetsInRrc pagingOccasion) (submitsRrc { name := paging, fields := [(tmgiField, "t")] }) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingWithTmgis.watch : Watch pagingWithTmgis where read := rrcDeeds [submission paging]

/-! ## The UE -/

/-- A UE paged with a record for the identity of upper layers, in RRC_IDLE, or in RRC_INACTIVE when the record is not its stored fullI-RNTI, forwards the ue-Identity to upper layers, and the accessType when the record has one; otherwise it forwards neither. -/
abbrev pagingForwardsRecord : Rule (RrcDeed [pagingForwardsIdentity, pagingForwardsAccessType]) where
  sources := [⟨"38.331", "5.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got paging
  demands x := x.done = ((pagingCnRecord x).isSome && (x.isDeed pagingForwardsIdentity || (pagingCnRecord x).any (fun v => x.message.has ("accessType " ++ v))))
  respected := { gets (l := [pagingForwardsIdentity, pagingForwardsAccessType]) { name := paging, fields := [(ueIdentity, "u")] } pagingForwardsIdentity [FiveG.NrIdle.rrcIdle] with values := [(pagingUpperIdentity, "u")] }
  broken := { gets (l := [pagingForwardsIdentity, pagingForwardsAccessType]) { name := paging, fields := [(ueIdentity, "u")] } pagingForwardsIdentity [FiveG.NrIdle.rrcIdle] (done := false) with values := [(pagingUpperIdentity, "u")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingForwardsRecord.watch : Watch pagingForwardsRecord where read := rrcDeeds [pagingForwardsIdentity, pagingForwardsAccessType]

/-- In the same case, the UE forwards the paging cause, when one is determined for the record, exactly when upper layers indicate that they support it. -/
abbrev pagingCauseOnlyIfSupported : Rule (RrcDeed [pagingForwardsCause]) where
  sources := [⟨"38.331", "5.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got paging ∧ (pagingCnRecord x).any (fun v => x.message.has ("pagingCause " ++ v))
  demands x := x.done = x.is pagingCauseSupported
  respected := { gets (l := [pagingForwardsCause]) { name := paging, fields := [(ueIdentity, "u"), ("pagingCause u", "voice")] } pagingForwardsCause [FiveG.NrIdle.rrcIdle, pagingCauseSupported] with values := [(pagingUpperIdentity, "u")] }
  broken := { gets (l := [pagingForwardsCause]) { name := paging, fields := [(ueIdentity, "u"), ("pagingCause u", "voice")] } pagingForwardsCause [FiveG.NrIdle.rrcIdle] with values := [(pagingUpperIdentity, "u")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingCauseOnlyIfSupported.watch : Watch pagingCauseOnlyIfSupported where read := rrcDeeds [pagingForwardsCause]

/-- An RRC_INACTIVE UE initiates the resumption of 5.3.13, with this resumeCause and no other: paged with a record for its stored fullI-RNTI, mps-PriorityAccess with Access Identity 1, else mcs-PriorityAccess with Access Identity 2, else highPriorityAccess with one of 11 to 15,
else mt-SDT when the Paging has the mt-SDT indication, 5.3.13.1b allows SDT, and the pagingGroupList is absent, or has no joined session, or all its joined sessions are received in RRC_INACTIVE with inactiveReceptionAllowed; else mt-Access.
Paged for joined MBS sessions without a record for either of its identities, when one of these sessions is not configured for RRC_INACTIVE: the same choice by Access Identity, else mt-Access. -/
abbrev pagingResumesWithCause : Rule (RrcDeed pagingResumes) where
  sources := [⟨"38.331", "5.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got paging ∧ (pagingResumeCause x).isSome
  demands x := x.done = (pagingResumeCause x == some x.deed.value)
  respected := { gets (l := pagingResumes) { name := paging, fields := [(ueIdentity, "i")] } (initiates "5.3.13" "mt-Access") [FiveG.NrIdle.inactive] with values := [(pagingFullIRnti, "i")] }
  broken := { gets (l := pagingResumes) { name := paging, fields := [(ueIdentity, "i")] } (initiates "5.3.13" "mt-Access") [FiveG.NrIdle.inactive, pagingAi1] with values := [(pagingFullIRnti, "i")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingResumesWithCause.watch : Watch pagingResumesWithCause where read := rrcDeeds pagingResumes

/-- An RRC_INACTIVE UE paged with a record for the identity of upper layers that is not its stored fullI-RNTI performs the actions upon going to RRC_IDLE of 5.3.11, with release cause 'other'; paged otherwise, it does not. -/
abbrev pagingIdleOnCorePaging : Rule (RrcDeed [goesToIdle causeOther]) where
  sources := [⟨"38.331", "5.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got paging ∧ x.inState inactiveState
  demands x := x.done = (pagingUpperRecord x).isSome
  respected := { gets (l := [goesToIdle causeOther]) { name := paging, fields := [(ueIdentity, "u")] } (goesToIdle causeOther) [FiveG.NrIdle.inactive] with values := [(pagingUpperIdentity, "u")] }
  broken := { gets (l := [goesToIdle causeOther]) { name := paging, fields := [(ueIdentity, "u")] } (goesToIdle causeOther) [FiveG.NrIdle.inactive] (done := false) with values := [(pagingUpperIdentity, "u")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingIdleOnCorePaging.watch : Watch pagingIdleOnCorePaging where read := rrcDeeds [goesToIdle causeOther]

/-- A UE in RRC_IDLE forwards to upper layers each TMGI of the pagingGroupList whose MBS session it has joined, and no other TMGI.
A UE in RRC_INACTIVE paged for joined MBS sessions, with a record for the identity of upper layers, forwards the joined TMGIs of the list, and no TMGI outside the list. -/
abbrev pagingForwardsTmgis : Rule (RrcDeed [pagingTmgiKind]) where
  sources := [⟨"38.331", "5.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got paging ∧ (x.inState idleState ∨ (x.inState inactiveState ∧ !(pagingJoinedListed x).isEmpty ∧ pagingMatchesUpper x))
  demands x := let t := word x.deed.about
    if (pagingJoinedListed x).contains t then x.done = true else if x.inState idleState || !(x.message.all tmgiField).contains t then x.done = false else True
  respected := gets { name := paging, fields := [(tmgiField, "t1")] } (pagingTmgi "t1") [FiveG.NrIdle.rrcIdle, pagingJoined "t1"]
  broken := gets { name := paging, fields := [(tmgiField, "t1")] } (pagingTmgi "t1") [FiveG.NrIdle.rrcIdle]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingForwardsTmgis.watch : Watch pagingForwardsTmgis where read := rrcDeeds [pagingTmgiKind]

/-- An RRC_INACTIVE UE paged for joined MBS sessions, without a record for either of its identities, and all of whose paged joined sessions are configured for RRC_INACTIVE: if one of them lacks inactiveReceptionAllowed, it performs 5.3.13.1d and nothing of the rest;
otherwise it starts monitoring the G-RNTIs, if configured; notified to stop monitoring the G-RNTIs of all its joined sessions for RRC_INACTIVE, it applies the multicast PTM configuration of RRCRelease and, with multicast MCCH, monitors the Multicast MCCH-RNTI and acquires MBSMulticastConfiguration;
otherwise, notified to stop for a paged session without PTM configuration in RRCRelease, it applies that configuration and acquires MBSMulticastConfiguration. When a paged joined session is not configured for RRC_INACTIVE, it resumes instead and does none of these. -/
abbrev pagingMulticastInactive : Rule (RrcDeed pagingGroupDeeds) where
  sources := [⟨"38.331", "5.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got paging ∧ pagingGroupOnly x = true
  demands x := x.done = pagingGroupDeedDue x
  respected := gets { name := paging, fields := [(tmgiField, "t1")] } (actsAs "5.3.13.1d") [FiveG.NrIdle.inactive, pagingJoined "t1", pagingInactiveReception "t1"]
  broken := gets { name := paging, fields := [(tmgiField, "t1")] } pagingMonitorsGRnti [FiveG.NrIdle.inactive, pagingJoined "t1", pagingInactiveReception "t1", pagingGRntiConfigured]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingMulticastInactive.watch : Watch pagingMulticastInactive where read := rrcDeeds pagingGroupDeeds

/-- An L2 U2N Relay UE in single hop, or an L2 Last U2N Relay UE, paged with a record for the identity that a remote or child UE gave in RemoteUEInformationSidelink, initiates the Uu message transfer in sidelink to that UE, as 5.8.9.9 says, and only then. -/
abbrev pagingRelaysToRemote : Rule (RrcDeed [actsAs "5.8.9.9"]) where
  sources := [⟨"38.331", "5.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got paging ∧ x.is relayUe
  demands x := x.done = (pagingRecords x.message).any (fun v => x.is (pagingRemoteIdentity v))
  respected := gets { name := paging, fields := [(ueIdentity, "x9")] } (actsAs "5.8.9.9") [relayUe, pagingRemoteIdentity "x9"]
  broken := gets { name := paging, fields := [(ueIdentity, "x9")] } (actsAs "5.8.9.9") [relayUe, pagingRemoteIdentity "x9"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingRelaysToRemote.watch : Watch pagingRelaysToRemote where read := rrcDeeds [actsAs "5.8.9.9"]

/-! ## Pairs -/

/-- A Paging message at the paging occasion, for two UEs and one TMGI, sent: the three rules of the network agree. -/
def pagingNetworkExample : RrcDeed [submission paging] :=
  upon (meetsInRrc pagingOccasion) (submitsRrc { name := paging, fields := [(ueIdentity, "a"), (ueIdentity, "b"), (tmgiField, "t")] })
def pagingAtOccasion_with_pagingSeveralUes : Agree pagingAtOccasion pagingSeveralUes := ⟨pagingNetworkExample, by decide +kernel⟩
def pagingAtOccasion_with_pagingWithTmgis : Agree pagingAtOccasion pagingWithTmgis := ⟨pagingNetworkExample, by decide +kernel⟩
def pagingSeveralUes_with_pagingWithTmgis : Agree pagingSeveralUes pagingWithTmgis := ⟨pagingNetworkExample, by decide +kernel⟩

end FiveG.NrRrc
