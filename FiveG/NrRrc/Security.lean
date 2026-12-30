import FiveG.NrRrc.Reading

/-! The initial AS security activation (38.331 5.3.4) and the counter check (5.3.6). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact)
open FiveG.Gtpu (Packs pack unpack)

/-! ## Words of these clauses -/

def verifiesCommand := asksLower "verify the integrity protection of SecurityModeCommand with the indicated algorithm and KRRCint"
def integrityAtOnce := asksLower "apply SRB integrity protection with the indicated algorithm and KRRCint from now on, SecurityModeComplete included"
def cipheringAfter := asksLower "apply SRB ciphering with the indicated algorithm and KRRCenc once the procedure is complete, SecurityModeComplete excluded"
def keepsPriorConfiguration := carriesOut "keep using the configuration from before SecurityModeCommand, without integrity protection or ciphering"
/-- The deeds of the rules below: the first steps on SecurityModeCommand; those that activate AS security; those of a failed check. -/
def commandFirstSteps : List Act := [derives kgnb, derives kRrcInt, verifiesCommand]
def activationSteps : List Act := [derives kRrcEnc, derives kUpEnc, derives kUpInt, integrityAtOnce, cipheringAfter, securityActivated, submission securityModeComplete]
def failureSteps : List Act := [keepsPriorConfiguration, submission securityModeFailure]

/-! ## Initial AS security activation -/

/-- On SecurityModeCommand, the UE derives KgNB and the KRRCint of the integrity algorithm that the message indicates, and asks lower layers to check the integrity of the message with them. -/
abbrev securityCommandFirstSteps : Rule (RrcDeed commandFirstSteps) where
  sources := [⟨"38.331", "5.3.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got securityModeCommand ∧ x.deed ∈ [derives kgnb, derives kRrcInt, verifiesCommand]
  demands x := x.done = true
  respected := gets { name := securityModeCommand } (derives kgnb)
  broken := gets { name := securityModeCommand } (derives kgnb) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityCommandFirstSteps.watch : Watch securityCommandFirstSteps where read := rrcDeeds commandFirstSteps

/-- When the command passes the integrity check, the UE derives KRRCenc, KUPenc and KUPint, has integrity protection applied at once and ciphering after the procedure, takes AS security as activated, and submits SecurityModeComplete. -/
abbrev securityCommandPasses : Rule (RrcDeed activationSteps) where
  sources := [⟨"38.331", "5.3.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got securityModeCommand ∧ x.is checkPasses ∧ (x.deed ∈ [derives kRrcEnc, derives kUpEnc, derives kUpInt, integrityAtOnce, cipheringAfter, securityActivated] ∨ x.submits securityModeComplete)
  demands x := x.done = true
  respected := gets { name := securityModeCommand } (submitsRrc { name := securityModeComplete }) [checkPasses]
  broken := gets { name := securityModeCommand } (submitsNamed securityModeComplete) [checkPasses] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityCommandPasses.watch : Watch securityCommandPasses where read := rrcDeeds activationSteps

/-- When the command fails the integrity check, the UE keeps the configuration it had, and submits SecurityModeFailure. -/
abbrev securityCommandFails : Rule (RrcDeed failureSteps) where
  sources := [⟨"38.331", "5.3.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got securityModeCommand ∧ x.isNot checkPasses ∧ (x.deed = keepsPriorConfiguration ∨ x.submits securityModeFailure)
  demands x := x.done = true
  respected := gets { name := securityModeCommand } (submitsRrc { name := securityModeFailure })
  broken := gets { name := securityModeCommand } (submitsNamed securityModeFailure) (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securityCommandFails.watch : Watch securityCommandFails where read := rrcDeeds failureSteps

/-- When the command fails the check, the UE applies neither integrity protection nor ciphering, does not take AS security as activated, and does not submit SecurityModeComplete. -/
abbrev noSecurityOnFailedCheck : Rule (RrcDeed activationSteps) where
  sources := [⟨"38.331", "5.3.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got securityModeCommand ∧ x.isNot checkPasses ∧ (x.deed ∈ [integrityAtOnce, cipheringAfter, securityActivated] ∨ x.submits securityModeComplete)
  demands x := x.done = false
  respected := gets { name := securityModeCommand } (submitsNamed securityModeComplete) (done := false)
  broken := gets { name := securityModeCommand } integrityAtOnce
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSecurityOnFailedCheck.watch : Watch noSecurityOnFailedCheck where read := rrcDeeds activationSteps

/-- When the command passes the check, the UE does not submit SecurityModeFailure. -/
abbrev noFailureOnPassedCheck : Rule (RrcDeed failureSteps) where
  sources := [⟨"38.331", "5.3.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got securityModeCommand ∧ x.is checkPasses ∧ x.submits securityModeFailure
  demands x := x.done = false
  respected := gets { name := securityModeCommand } (submitsNamed securityModeFailure) [checkPasses] (done := false)
  broken := gets { name := securityModeCommand } (submitsRrc { name := securityModeFailure }) [checkPasses]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFailureOnPassedCheck.watch : Watch noFailureOnPassedCheck where read := rrcDeeds failureSteps

/-- The network sends SecurityModeCommand only to a UE in RRC_CONNECTED, while SRB1 is the only bearer established: before SRB2, any DRB and any multicast MRB. -/
abbrev commandOnlyOverSrb1 : Rule (RrcDeed [submission securityModeCommand]) where
  sources := [⟨"38.331", "5.3.4.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.submits securityModeCommand ∧ x.done = true
  demands x := x.is inConnected ∧ x.isNot srb2Up ∧ x.isNot drbUp
  respected := { deed := submitsRrc { name := securityModeCommand }, known := [inConnected] }
  broken := { deed := submitsRrc { name := securityModeCommand }, known := [inConnected, srb2Up] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandOnlyOverSrb1.watch : Watch commandOnlyOverSrb1 where read := rrcDeeds [submission securityModeCommand]

/-! ## Counter check

A DRB is named by its drb-Identity, written as a number. The CounterCheck gives, for each DRB of its drb-CountMSB-InfoList, the field `drb-Identity` with the DRB and the numbers `countMSB-Uplink DRB` and `countMSB-Downlink DRB`;
the CounterCheckResponse gives, for each DRB of its drb-CountInfoList, the field `drb-Identity` and the numbers `count-Uplink DRB` and `count-Downlink DRB`. -/

def drbIdentity := "drb-Identity"
def msbUp (drb : String) : String := "countMSB-Uplink " ++ drb
def msbDown (drb : String) : String := "countMSB-Downlink " ++ drb
def countUp (drb : String) : String := "count-Uplink " ++ drb
def countDown (drb : String) : String := "count-Downlink " ++ drb

/-- Fact: the DRB is established, with these values of TX_NEXT and RX_NEXT of its PDCP entity (38.323); `none` for the direction that a uni-directional bearer does not have. -/
def drbWithCounts (drb : String) (txNext rxNext : Option Nat) : Act := { verb := "has established the DRB with TX_NEXT and RX_NEXT", name := drb, about := pack (txNext, rxNext) }
/-- The DRBs established, each with its two COUNTs to report: TX_NEXT − 1 and RX_NEXT − 1, or 0 for a direction that it does not have. -/
def countsKnown (known : List Act) : List (String × Nat × Nat) := known.filterMap fun a =>
  if a.verb == (drbWithCounts "" none none).verb then let (t, r) : Option Nat × Option Nat := unpack a.about; some (a.name, (t.map (· - 1)).getD 0, (r.map (· - 1)).getD 0) else none
/-- The 25 most significant bits of a COUNT of 32 bits. -/
def msbOf (count : Nat) : Nat := count / 128

/-- What the response must say of each DRB: established and not in the list, or established and in the list with a most significant part that differs, with its COUNTs; in the list and not established, with the most significant part of the list and zeros below. -/
def expectedCounts (check : RrcMessage) (known : List Act) : List (String × Nat × Nat) :=
  let listed := check.all drbIdentity; let own := countsKnown known
  (own.filter fun (d, u, w) => !listed.contains d || check.number (msbUp d) != some (msbOf u) || check.number (msbDown d) != some (msbOf w)) ++
  (listed.filter fun d => !own.any (·.1 == d)).map fun d => (d, (check.number (msbUp d)).getD 0 * 128, (check.number (msbDown d)).getD 0 * 128)

/-- The response reports these DRBs with these COUNTs. -/
def reports (response : RrcMessage) (l : List (String × Nat × Nat)) : Bool :=
  l.all fun (d, u, w) => response.says drbIdentity d && response.number (countUp d) == some u && response.number (countDown d) == some w

/-- On CounterCheck, the UE submits CounterCheckResponse. Its drb-CountInfoList has each DRB that is established but not in the drb-CountMSB-InfoList, and each one that is established and in it with the most significant bits of a COUNT, in either direction, other than the list says, with TX_NEXT − 1 and RX_NEXT − 1 as its COUNTs, 0 for a direction that a uni-directional bearer does not have;
and each DRB of the drb-CountMSB-InfoList that is not established, with the most significant bits of the list and zeros as least significant bits. -/
abbrev answersCounterCheck : Rule (RrcDeed [submission counterCheckResponse]) where
  sources := [⟨"38.331", "5.3.6.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got counterCheck ∧ x.submits counterCheckResponse
  demands x := x.done = true ∧ reports x.sent (expectedCounts x.message x.known)
  respected := gets { name := counterCheck, fields := [(drbIdentity, "2")], numbers := [(msbUp "2", 1), (msbDown "2", 1)] }
    (submitsRrc { name := counterCheckResponse, fields := [(drbIdentity, "1"), (drbIdentity, "2")], numbers := [(countUp "1", 4), (countDown "1", 0), (countUp "2", 128), (countDown "2", 128)] })
    [drbWithCounts "1" (some 5) none]
  broken := gets { name := counterCheck, fields := [(drbIdentity, "2")], numbers := [(msbUp "2", 1), (msbDown "2", 1)] }
    (submitsRrc { name := counterCheckResponse, fields := [(drbIdentity, "2")], numbers := [(countUp "2", 128), (countDown "2", 128)] })
    [drbWithCounts "1" (some 5) none]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersCounterCheck.watch : Watch answersCounterCheck where read := rrcDeeds [submission counterCheckResponse]

/-! ## Pairs -/

theorem securityCommandPasses_apart_noSecurityOnFailedCheck : Apart securityCommandPasses noSecurityOnFailedCheck := ⟨fun x h k => x.notBoth checkPasses h.2.1 k.2.1⟩
theorem securityCommandFails_apart_noFailureOnPassedCheck : Apart securityCommandFails noFailureOnPassedCheck := ⟨fun x h k => x.notBoth checkPasses k.2.1 h.2.1⟩

end FiveG.NrRrc

