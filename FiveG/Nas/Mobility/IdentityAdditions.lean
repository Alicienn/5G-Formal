import FiveG.Nas.General.Vocabulary
import FiveG.Nas.Mobility.Vocabulary

/-! More demands on the update status, the identities and the authorizations of the UE (24.501 5.1.3.2.2, 5.3.2, 5.3.3, 5.3.5.1) -/
namespace FiveG.Nas

def statusAtStake := mmCause "the UE is about to change its 5GS update status"
def statusByProcedure := fact "one that has just executed a registration, a network-initiated de-registration, a primary authentication and key agreement, a service request or a paging procedure"
def statusByGutiDeletion := fact "one that has just deleted its 5G-GUTI in 5GMM-REGISTERED"
def statusByTaiChange := fact "one whose current TAI has just changed to one outside its registration area while T3346 runs"
def changesUpdateStatus := mmDeed "changes its 5GS update status"
def fillsIdentityOf := mmCause "the UE puts its identity in a message other than a registration request"
def inIdentityResponse := fact "sending an IDENTITY RESPONSE"
def suciWasAsked := fact "asked by the network for its SUCI"
def inDeregistrationRequest := fact "sending a DEREGISTRATION REQUEST"
def putsSuciThere := mmDeed "includes a SUCI in this message"
def putsGutiThere := mmDeed "includes its valid 5G-GUTI in this message"
def putsSTmsiThere := mmDeed "includes its valid 5G-S-TMSI in this message"
def reachedByPaging := mmCause "the AMF has reached a UE by paging"
def servicedAfterPaging := fact "one where the UE answered the paging by a successful service request procedure"
def resumedAfterPaging := fact "one where the UE, in 5GMM-IDLE mode with suspend indication, answered the paging by resuming its connection, in an NGAP UE context resume or an NGAP path switch"
def newGutiBeforeRelease := mmDeed "assigns a new 5G-GUTI before the N1 NAS signalling connection is released or suspended"
def fillsAuthorizations := mmCause "the network fills the Feature authorization indication IE of a REGISTRATION ACCEPT or a CONFIGURATION UPDATE COMMAND"
def saidHpaep := fact "serving a UE that supports HPAEP"
def conveysHpasePolicy := mmDeed "conveys in the HPASE bit its policy on the exemption of high priority access UEs from service area restrictions"

def statusChangesOnlySoCases : List StepCase :=
  [([], [statusByProcedure, statusByGutiDeletion, statusByTaiChange], [changesUpdateStatus])]

/-- The UE changes its 5GS update status only after a registration, a network-initiated de-registration, a primary authentication and key agreement, a service request or a paging procedure, after the deletion of its 5G-GUTI in 5GMM-REGISTERED, or for a change of TAI to one outside the registration area while T3346 runs. -/
abbrev statusChangesOnlySo : Rule (Step statusAtStake) where
  sources := [⟨"24.501", "5.1.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase statusChangesOnlySoCases
  demands x := x.done = false
  respected := { facts := [(statusByProcedure, false), (statusByGutiDeletion, false), (statusByTaiChange, false)], deed := changesUpdateStatus, done := false }
  broken := { facts := [(statusByProcedure, false), (statusByGutiDeletion, false), (statusByTaiChange, false)], deed := changesUpdateStatus, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusChangesOnlySo.watch : Watch statusChangesOnlySo where read := fun es => onlyAbout (statusChangesOnlySoCases.flatMap (·.2.2)) (ueSteps statusAtStake .whole es)

def suciInOtherMessagesCases : List StepCase :=
  [([inIdentityResponse, suciWasAsked], [], [putsSuciThere]),
   ([inDeregistrationRequest], [hasValidGuti], [putsSuciThere])]

/-- The UE includes a SUCI in the IDENTITY RESPONSE when the network asks for it, and in the DEREGISTRATION REQUEST when it has no valid 5G-GUTI. -/
abbrev suciInOtherMessages : Rule (Step fillsIdentityOf) where
  sources := [⟨"24.501", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase suciInOtherMessagesCases
  demands x := x.done = true
  respected := { facts := [(inIdentityResponse, true), (suciWasAsked, true)], deed := putsSuciThere, done := true }
  broken := { facts := [(inIdentityResponse, true), (suciWasAsked, true)], deed := putsSuciThere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suciInOtherMessages.watch : Watch suciInOtherMessages where read := fun es => onlyAbout (suciInOtherMessagesCases.flatMap (·.2.2)) (ueSteps fillsIdentityOf .whole es)

def gutiInOtherMessagesCases : List StepCase :=
  [([inDeregistrationRequest, hasValidGuti], [], [putsGutiThere]),
   ([byServiceRequest], [], [putsSTmsiThere])]

/-- The UE includes its valid 5G-GUTI, if it has one, in the DEREGISTRATION REQUEST, and its valid 5G-S-TMSI as its identity in the SERVICE REQUEST. -/
abbrev gutiInOtherMessages : Rule (Step fillsIdentityOf) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase gutiInOtherMessagesCases
  demands x := x.done = true
  respected := { facts := [(inDeregistrationRequest, true), (hasValidGuti, true)], deed := putsGutiThere, done := true }
  broken := { facts := [(inDeregistrationRequest, true), (hasValidGuti, true)], deed := putsGutiThere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gutiInOtherMessages.watch : Watch gutiInOtherMessages where read := fun es => onlyAbout (gutiInOtherMessagesCases.flatMap (·.2.2)) (ueSteps fillsIdentityOf .whole es)

def newGutiAfterPagingCases : List StepCase :=
  [([servicedAfterPaging], [], [newGutiBeforeRelease]),
   ([resumedAfterPaging], [], [newGutiBeforeRelease])]

/-- The AMF assigns a new 5G-GUTI to a UE that answered a paging by a successful service request, or by the resumption of its suspended connection, before the N1 NAS signalling connection is released or suspended. -/
abbrev newGutiAfterPaging : Rule (Step reachedByPaging) where
  sources := [⟨"24.501", "5.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newGutiAfterPagingCases
  demands x := x.done = true
  respected := { facts := [(servicedAfterPaging, true)], deed := newGutiBeforeRelease, done := true }
  broken := { facts := [(servicedAfterPaging, true)], deed := newGutiBeforeRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newGutiAfterPaging.watch : Watch newGutiAfterPaging where read := fun es => onlyAbout (newGutiAfterPagingCases.flatMap (·.2.2)) (networkSteps reachedByPaging .whole es)

def hpaseOnlyIfSupportedCases : List StepCase :=
  [([], [saidHpaep], [conveysHpasePolicy])]

/-- The network conveys its policy in the HPASE bit only to a UE that supports HPAEP. -/
abbrev hpaseOnlyIfSupported : Rule (Step fillsAuthorizations) where
  sources := [⟨"24.501", "5.3.5.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase hpaseOnlyIfSupportedCases
  demands x := x.done = false
  respected := { facts := [(saidHpaep, false)], deed := conveysHpasePolicy, done := false }
  broken := { facts := [(saidHpaep, false)], deed := conveysHpasePolicy, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hpaseOnlyIfSupported.watch : Watch hpaseOnlyIfSupported where read := fun es => onlyAbout (hpaseOnlyIfSupportedCases.flatMap (·.2.2)) (networkSteps fillsAuthorizations .whole es)

end FiveG.Nas
