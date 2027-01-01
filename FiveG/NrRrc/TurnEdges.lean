import FiveG.NrRrc.General
import FiveG.NrRrc.Paging
import FiveG.NrRrc.Security
import FiveG.NrRrc.Idle
import FiveG.NrRrc.ReestMessages
import FiveG.NrRrc.Story

/-! What the clauses of 5.3 exclude, or ask by their "either … or", beside the rules of their own files: a PagingRecord that comes from a relay (5.3.2.3), a DRB that CounterCheckResponse leaves out (5.3.6.3), the recovery that replaces the request (5.3.7.3), the values of the request (5.3.7.4),
the release of a UE in RRC_INACTIVE (5.3.8.2), and the selection of a cell or of a relay (5.3.8.3, 5.3.11). Each file says how its deeds are written. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact story starts)
open FiveG.Gtpu (pack unpack)

/-! ## A PagingRecord from the parent relay (5.3.2.3) -/

def pagingRelayDeeds : List Act := [pagingForwardsIdentity, pagingForwardsAccessType, pagingForwardsCause, goesToIdle causeOther] ++ pagingResumes
/-- The deed is due for the record that came. -/
def pagingRelayDue {l : List Act} (x : RrcDeed l) : Bool :=
  if x.isDeed pagingForwardsIdentity then (pagingCnRecord x).isSome
  else if x.isDeed pagingForwardsAccessType then (pagingCnRecord x).any fun v => x.message.has ("accessType " ++ v)
  else if x.isDeed pagingForwardsCause then x.is pagingCauseSupported && (pagingCnRecord x).any fun v => x.message.has ("pagingCause " ++ v)
  else if x.isDeed (goesToIdle causeOther) then x.inState inactiveState && (pagingUpperRecord x).isSome
  else pagingResumeCause x == some x.deed.value

/-- An L2 U2N Remote UE treats the PagingRecord that its connected parent L2 U2N Relay UE forwards in UuMessageTransferSidelink as a UE treats a record of a Paging message. If it is for the identity of upper layers, in RRC_IDLE, or in RRC_INACTIVE when it is not for the stored fullI-RNTI, the UE forwards the ue-Identity, the accessType if there is one, and the paging cause if there is one and upper layers support it;
in RRC_INACTIVE it then goes to RRC_IDLE with release cause 'other'. If it is for the stored fullI-RNTI, in RRC_INACTIVE, the UE initiates the resumption of 5.3.13 with the resumeCause of its Access Identities, else mt-Access. It does none of these for a record that is for neither. -/
abbrev pagingFromParentRelay : Rule (RrcDeed pagingRelayDeeds) where
  sources := [⟨"38.331", "5.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is remoteUe ∧ x.cause.verb = (receivesRrc {}).verb ∧ x.cause.value = fromRelay ∧ x.message.name = paging ∧ (x.inState idleState ∨ x.inState inactiveState)
  demands x := x.done = pagingRelayDue x
  respected := { (upon (receivesRrc { name := paging, fields := [(ueIdentity, "u")] } fromRelay) pagingForwardsIdentity [remoteUe, FiveG.NrIdle.rrcIdle] : RrcDeed pagingRelayDeeds) with message := { name := paging, fields := [(ueIdentity, "u")] }, values := [(pagingUpperIdentity, "u")] }
  broken := { (upon (receivesRrc { name := paging, fields := [(ueIdentity, "i")] } fromRelay) (initiates "5.3.13" "mt-Access") [remoteUe, FiveG.NrIdle.inactive] (done := false) : RrcDeed pagingRelayDeeds) with message := { name := paging, fields := [(ueIdentity, "i")] }, values := [(pagingFullIRnti, "i")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingFromParentRelay.watch : Watch pagingFromParentRelay where read := rrcDeeds pagingRelayDeeds

/-! ## A DRB that the response leaves out (5.3.6.3) -/

/-- CounterCheckResponse has no other DRB than those that 5.3.6.3 puts there: an established DRB whose COUNTs have, in both directions, the most significant bits that drb-CountMSB-InfoList says is not in its drb-CountInfoList. -/
abbrev leavesOutMatchingDrbs : Rule (RrcDeed [submission counterCheckResponse]) where
  sources := [⟨"38.331", "5.3.6.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got counterCheck ∧ x.submits counterCheckResponse ∧ x.done = true
  demands x := ∀ d ∈ x.sent.all drbIdentity, d ∈ (expectedCounts x.message x.known).map (·.1)
  respected := gets { name := counterCheck, fields := [(drbIdentity, "1")], numbers := [(msbUp "1", 0), (msbDown "1", 0)] } (submitsRrc { name := counterCheckResponse }) [drbWithCounts "1" (some 5) (some 6)]
  broken := gets { name := counterCheck, fields := [(drbIdentity, "1")], numbers := [(msbUp "1", 0), (msbDown "1", 0)] }
    (submitsRrc { name := counterCheckResponse, fields := [(drbIdentity, "1")], numbers := [(countUp "1", 4), (countDown "1", 5)] }) [drbWithCounts "1" (some 5) (some 6)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesOutMatchingDrbs.watch : Watch leavesOutMatchingDrbs where read := rrcDeeds [submission counterCheckResponse]
/-- One DRB agrees with the list; the other is not in it. -/
def answersCounterCheck_with_leavesOutMatchingDrbs : Agree answersCounterCheck leavesOutMatchingDrbs :=
  ⟨gets { name := counterCheck, fields := [(drbIdentity, "1")], numbers := [(msbUp "1", 0), (msbDown "1", 0)] }
    (submitsRrc { name := counterCheckResponse, fields := [(drbIdentity, "2")], numbers := [(countUp "2", 4), (countDown "2", 5)] }) [drbWithCounts "1" (some 5) (some 6), drbWithCounts "2" (some 5) (some 6)], by decide +kernel⟩

/-! ## The recovery that replaces the request (5.3.7.3) -/

def reestRequestPath : List Act := [starts t301, ccchConfiguration, actsAs "5.3.7.4", submission rrcReestablishmentRequest]

/-- When the cell that the UE selected serves for conditional reconfiguration or for LTM, the UE recovers by it and does not ask for a re-establishment: it does not start T301, does not apply the CCCH configuration for the request, and neither prepares nor submits RRCReestablishmentRequest.
The default configurations of the physical layer and of MAC are not judged here: a stored reconfiguration with fullConfig asks for defaults too (5.3.5.11). -/
abbrev reestRecoversWithoutRequest : Rule (RrcDeed reestRequestPath) where
  sources := [⟨"38.331", "5.3.7.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reestChoCase x = true ∨ reestLtmCase x = true
  demands x := x.done = false
  respected := upon (meetsInRrc reestSuitableCell) (starts t301) [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptCondReconfig", reestChoCandidate] (done := false)
  broken := upon (meetsInRrc reestSuitableCell) (actsAs "5.3.7.4") [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptLTM-Switch", reestLtmCandidate, reestLtmNoIds]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestRecoversWithoutRequest.watch : Watch reestRecoversWithoutRequest where read := rrcDeeds reestRequestPath

/-! ## The values of RRCReestablishmentRequest (5.3.7.4) -/

/-- The two cells that the identity of the UE can come from: the source PCell, and the PCell where the re-establishment was triggered. -/
def reestSourcePCell := "source PCell"
def reestTriggerPCell := "PCell of the trigger of the re-establishment"
/-- The cell of the identity: the source PCell after a failure of reconfiguration with sync or of mobility from NR, otherwise the PCell of the trigger. -/
def reestIdentityCell {l : List Act} (x : RrcDeed l) : String := if reestAfterSync x || reestDue x reestMobilityFailure then reestSourcePCell else reestTriggerPCell
/-- Stored values of the UE for each of these cells: the C-RNTI that it used there, and the physical cell identity. -/
def reestCRntiIn (cell : String) : String := "C-RNTI used in the " ++ cell
def reestPciOf (cell : String) : String := "physical cell identity of the " ++ cell
/-- Stored value: the 16 least significant bits of the MAC-I that the UE calculated for the request. -/
def reestMacBits := "16 least significant bits of the MAC-I calculated for shortMAC-I"

/-- The ue-Identity of RRCReestablishmentRequest is the one of the UE in the source PCell, after a failure of reconfiguration with sync or of mobility from NR, and in the PCell of the trigger otherwise: c-RNTI is the C-RNTI used there, physCellId the physical cell identity of this cell. shortMAC-I is the 16 least significant bits of the MAC-I of the next rule. -/
abbrev reestIdentityValues : Rule (RrcDeed [submission rrcReestablishmentRequest, submission rrcReestablishmentComplete]) where
  sources := [⟨"38.331", "5.3.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.submits rrcReestablishmentRequest = true ∧ x.done = true
  demands x := (x.sent.get "c-RNTI").isSome = true ∧ x.sent.get "c-RNTI" = x.value (reestCRntiIn (reestIdentityCell x)) ∧
    (x.sent.get "physCellId").isSome = true ∧ x.sent.get "physCellId" = x.value (reestPciOf (reestIdentityCell x)) ∧ (x.sent.get "shortMAC-I").isSome = true ∧ x.sent.get "shortMAC-I" = x.value reestMacBits
  respected := { (upon (meetsInRrc reestSuitableCell) (submitsRrc { name := rrcReestablishmentRequest, fields := [("c-RNTI", "17"), ("physCellId", "3"), ("shortMAC-I", "beef")] }) [reestDueTo reestSync] : RrcDeed [submission rrcReestablishmentRequest, submission rrcReestablishmentComplete])
    with values := [(reestCRntiIn reestSourcePCell, "17"), (reestPciOf reestSourcePCell, "3"), (reestCRntiIn reestTriggerPCell, "40"), (reestPciOf reestTriggerPCell, "5"), (reestMacBits, "beef")] }
  broken := { (upon (meetsInRrc reestSuitableCell) (submitsRrc { name := rrcReestablishmentRequest, fields := [("c-RNTI", "40"), ("physCellId", "5"), ("shortMAC-I", "beef")] }) [reestDueTo reestSync] : RrcDeed [submission rrcReestablishmentRequest, submission rrcReestablishmentComplete])
    with values := [(reestCRntiIn reestSourcePCell, "17"), (reestPciOf reestSourcePCell, "3"), (reestCRntiIn reestTriggerPCell, "40"), (reestPciOf reestTriggerPCell, "5"), (reestMacBits, "beef")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestIdentityValues.watch : Watch reestIdentityValues where read := rrcDeeds [submission rrcReestablishmentRequest, submission rrcReestablishmentComplete]

/-- Deed: the UE calculates the MAC-I for shortMAC-I over this, with the KRRCint and the integrity protection algorithm of this cell, and these COUNT, BEARER and DIRECTION. -/
def reestCalculatesMac (over cell : String) (count bearer direction : Nat) : Act :=
  { verb := "calculates the MAC-I for shortMAC-I", about := pack ({ name := over, fields := [("cell", cell)], numbers := [("COUNT", count), ("BEARER", bearer), ("DIRECTION", direction)] } : RrcMessage) }
def reestMacInput := "VarShortMAC-Input encoded as in clause 8"

/-- The MAC-I behind shortMAC-I is calculated over the encoding of VarShortMAC-Input, with the KRRCint and the integrity protection algorithm that were used in the cell that gives the identity, every bit of COUNT (32), BEARER (5) and DIRECTION (1) being one. -/
abbrev reestMacCalculation : Rule (RrcDeed [{ verb := (reestCalculatesMac "" "" 0 0 0).verb }]) where
  sources := [⟨"38.331", "5.3.7.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.deed = reestCalculatesMac reestMacInput (reestIdentityCell x) (2 ^ 32 - 1) 31 1
  respected := upon (meetsInRrc reestSuitableCell) (reestCalculatesMac reestMacInput reestTriggerPCell (2 ^ 32 - 1) 31 1) [reestDueTo reestRlf]
  broken := upon (meetsInRrc reestSuitableCell) (reestCalculatesMac reestMacInput reestTriggerPCell 0 0 0) [reestDueTo reestRlf]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestMacCalculation.watch : Watch reestMacCalculation where read := rrcDeeds [{ verb := (reestCalculatesMac "" "" 0 0 0).verb }]

/-! ## The release of a UE in RRC_INACTIVE (5.3.8.2) -/

/-- Fact of the network: the UE is trying to resume, for its connection, an RNA update or SDT, and has no answer yet. The reception of the request itself, and an SDT procedure under way, need no such fact. -/
def releaseTriesToResume := networkSees "trying to resume"

/-- The network sends RRCRelease to a UE in RRC_INACTIVE, to keep it there or to send it to RRC_IDLE, only when this UE tries to resume: a suspended connection, for an RNA update, or for SDT. -/
abbrev releaseInactiveOnlyWhenResuming : Rule (RrcDeed [submission rrcRelease]) where
  sources := [⟨"38.331", "5.3.8.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits rrcRelease ∧ x.done = true ∧ x.inState inactiveState ∧ x.isNot inConnected
  demands x := x.gotOne [rrcResumeRequest, rrcResumeRequest1] ∨ x.is releaseTriesToResume ∨ x.is sdtOngoing
  respected := gets { name := rrcResumeRequest } (submitsRrc (releaseMsg [(suspendConfig, present)])) [FiveG.NrIdle.inRrc inactiveState]
  broken := upon noAct (submitsRrc (releaseMsg)) [FiveG.NrIdle.inRrc inactiveState]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseInactiveOnlyWhenResuming.watch : Watch releaseInactiveOnlyWhenResuming where read := rrcDeeds [submission rrcRelease]

theorem releaseSuspendNeedsBearers_apart_releaseInactiveOnlyWhenResuming : Apart releaseSuspendNeedsBearers releaseInactiveOnlyWhenResuming := ⟨fun x h k => x.notBoth inConnected h.2.2.2 k.2.2.2⟩
def releaseMayRedirect_with_releaseInactiveOnlyWhenResuming : Agree releaseMayRedirect releaseInactiveOnlyWhenResuming :=
  ⟨gets { name := rrcResumeRequest } (submitsRrc (releaseMsg [(redirectedCarrierInfo, "nr")])) [FiveG.NrIdle.inRrc inactiveState], by decide +kernel⟩

/-- The network resumes a connection with a further bearer, whose establishment fails: it releases the connection while the UE is still trying to resume. -/
def generalReleaseOnFailure_with_releaseInactiveOnlyWhenResuming : Agree generalReleaseOnFailure releaseInactiveOnlyWhenResuming :=
  ⟨upon generalBearerSetupFailed (submitsRrc (releaseMsg)) [FiveG.NrIdle.inRrc inactiveState, releaseTriesToResume], by decide +kernel⟩

/-! ## A cell, a relay, or both (5.3.8.3, 5.3.11) -/

/-- A UE capable of L2 U2N Remote UE that enters RRC_INACTIVE on suspension, or RRC_IDLE, performs at least one of cell selection and relay selection (write first the one that it does). -/
abbrev releaseSelectsOneOrBoth : Rule (RrcDeed [cellSelection, relaySelection]) where
  sources := [⟨"38.331", "5.3.8.3"⟩, ⟨"38.331", "5.3.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed ∈ [cellSelection, relaySelection] ∧ x.is remoteCapable ∧ releaseSelects x = true
  demands x := x.done = true ∨ x.didEarlier cellSelection = true ∨ x.didEarlier relaySelection = true
  respected := idleAfter relaySelection [remoteCapable]
  broken := releaseSuspendAt [] cellSelection [remoteCapable] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseSelectsOneOrBoth.watch : Watch releaseSelectsOneOrBoth where read := rrcDeeds [cellSelection, relaySelection]

/-! ## Scenarios -/

/-- A Remote UE in RRC_IDLE paged through its relay goes back to RRC_IDLE later and selects a relay; a UE answers CounterCheck with no DRB, loses its link, recovers by a stored reconfiguration; another one asks for a re-establishment. -/
def turnEdgesScenario : List Event :=
  story 1 "Remote" (aUe ++ knowing [remoteUe, remoteCapable, FiveG.NrIdle.inRrc idleState, hasValue pagingUpperIdentity "u"] ++
    uponCause (receivesRrc { name := paging, fields := [(ueIdentity, "u")] } fromRelay) [pagingForwardsIdentity] [pagingForwardsAccessType, pagingForwardsCause] ++
    uponCause (FiveG.Nas.expires t346g) [goesToIdle causeOther, relaySelection] [cellSelection] ++ settling) ++
  story 101 "UE" (aUe ++ knowing [inConnected, drbWithCounts "1" (some 5) (some 6)] ++
    uponCause (receivesRrc { name := counterCheck, fields := [(drbIdentity, "1")], numbers := [(msbUp "1", 0), (msbDown "1", 0)] }) [submitsRrc { name := counterCheckResponse }] ++
    knowing [timerRuns t311, reestDueTo reestRlf, configuredWith "attemptCondReconfig", reestChoCandidate] ++
    uponCause (meetsInRrc reestSuitableCell) [] [starts t301, actsAs "5.3.7.4"] ++ settling) ++
  story 201 "UE2" (aUe ++ knowing [timerRuns t311, reestDueTo reestRlf, hasValue (reestCRntiIn reestTriggerPCell) "40", hasValue (reestPciOf reestTriggerPCell) "5", hasValue reestMacBits "beef"] ++
    uponCause (meetsInRrc reestSuitableCell) [starts t301, actsAs "5.3.7.4", reestCalculatesMac reestMacInput reestTriggerPCell (2 ^ 32 - 1) 31 1,
      submitsRrc { name := rrcReestablishmentRequest, fields := [("c-RNTI", "40"), ("physCellId", "5"), ("shortMAC-I", "beef"), (reestablishmentCause, "otherFailure")] }] ++ settling)

def turnEdgesSubject : Subject where
  title := "A record from a relay, a recovery without request, the identity in a request, and a cell or a relay after the release"
  members := [⟨pagingFromParentRelay.watch⟩, ⟨leavesOutMatchingDrbs.watch⟩, ⟨reestRecoversWithoutRequest.watch⟩, ⟨reestIdentityValues.watch⟩, ⟨reestMacCalculation.watch⟩, ⟨releaseSelectsOneOrBoth.watch⟩]
  scenario := turnEdgesScenario
  together := Or.inr (by decide +kernel)

/-- A UE in RRC_INACTIVE asks to resume for an RNA update, and the network leaves it there. -/
def releaseInactiveScenario : List Event :=
  story 1 "NW" (aNetwork ++ knowing [FiveG.NrIdle.inRrc inactiveState] ++ uponCause (receivesRrc { name := rrcResumeRequest }) [submitsRrc (releaseMsg [(suspendConfig, present)])] ++ settling)
def releaseInactiveSubject : Subject where
  title := "The release of a UE in RRC_INACTIVE answers its request to resume"
  members := [⟨releaseInactiveOnlyWhenResuming.watch⟩]
  scenario := releaseInactiveScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
