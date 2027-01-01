import FiveG.Nas.Registration.Vocabulary

/-! More demands on failed registrations and on the request of an update (24.501 5.5.1.2.5, 5.5.1.2.6, 5.5.1.2.7, 5.5.1.3.2) -/
namespace FiveG.Nas

def initialRejectedSo := regCause "the UE receives the REGISTRATION REJECT of an initial registration, as far as the choice of its behaviour is concerned"
def causeTreatedThere := fact "one whose 5GMM cause value is among those that 5.5.1.2.5 treats"
def takesAsAbnormal := regDeed "considers this an abnormal case and behaves as 5.5.1.2.7 says"
def tookShortWay := fact "one where the REGISTRATION REQUEST received has the NAS message container IE"
def amfReadsUpdate := regCause "the AMF receives the REGISTRATION REQUEST of a mobility and periodic registration update"
def processesContained := regDeed "processes the REGISTRATION REQUEST obtained from the NAS message container IE"
def completesSecurityInUpdate := regCause "the UE sends the SECURITY MODE COMPLETE during its mobility and periodic registration update"
def cameFromS1Idle := fact "one that sent its REGISTRATION REQUEST after an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode"
def hadValidContext := fact "one that had a valid 5G NAS security context when it sent its REGISTRATION REQUEST"
def containsWholeUpdate := regDeed "includes the entire REGISTRATION REQUEST, cleartext and non-cleartext IEs, in the NAS message container IE"

def otherCausesAbnormalCases : List StepCase :=
  [([], [causeTreatedThere], [takesAsAbnormal])]

/-- A 5GMM cause value that the clause does not treat makes an abnormal case: the UE behaves as 5.5.1.2.7 says. -/
abbrev otherCausesAbnormal : Rule (Step initialRejectedSo) where
  sources := [⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase otherCausesAbnormalCases
  demands x := x.done = true
  respected := { facts := [(causeTreatedThere, false)], deed := takesAsAbnormal, done := true }
  broken := { facts := [(causeTreatedThere, false)], deed := takesAsAbnormal, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherCausesAbnormal.watch : Watch otherCausesAbnormal where read := fun es => onlyAbout (otherCausesAbnormalCases.flatMap (·.2.2)) (ueSteps initialRejectedSo .whole es)

def peiRefusedInSharedCases : List StepCase :=
  [([causeIs 5, sharedNetwork], [], [actsAsOrdinaryReject])]

/-- In a shared network, the UE does what 5.5.1.2.5 says for the rejection of its emergency registration with cause #5 too. -/
abbrev peiRefusedInShared : Rule (Step emergencyRefused) where
  sources := [⟨"24.501", "5.5.1.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase peiRefusedInSharedCases
  demands x := x.done = true
  respected := { facts := [(causeIs 5, true), (sharedNetwork, true)], deed := actsAsOrdinaryReject, done := true }
  broken := { facts := [(causeIs 5, true), (sharedNetwork, true)], deed := actsAsOrdinaryReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peiRefusedInShared.watch : Watch peiRefusedInShared where read := fun es => onlyAbout (peiRefusedInSharedCases.flatMap (·.2.2)) (ueSteps emergencyRefused .whole es)

def doesNotCountThenCases : List StepCase :=
  [([failedByD1], [], [countsAttempt]),
   ([initialIsEmergency], [], [countsAttempt]),
   ([initialForEmergencySession], [], [countsAttempt])]

/-- After a failed initial registration, the UE does not increment the registration attempt counter in case d1), for an emergency registration, or for one of another type for an emergency PDU session. -/
abbrev doesNotCountThen : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase doesNotCountThenCases
  demands x := x.done = false
  respected := { facts := [(failedByD1, true)], deed := countsAttempt, done := false }
  broken := { facts := [(failedByD1, true)], deed := countsAttempt, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotCountThen.watch : Watch doesNotCountThen where read := fun es => onlyAbout (doesNotCountThenCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

def emergencyDoesNotWaitCases : List StepCase :=
  [([initialIsEmergency], [attemptsAtFive], [startsT3511Now, enters attemptingRegistration])]

/-- After a failed initial registration for emergency services, the UE does not start T3511 nor enter 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION for it while the registration attempt counter is below 5. -/
abbrev emergencyDoesNotWait : Rule (Step initialFailed) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyDoesNotWaitCases
  demands x := x.done = false
  respected := { facts := [(initialIsEmergency, true), (attemptsAtFive, false)], deed := startsT3511Now, done := false }
  broken := { facts := [(initialIsEmergency, true), (attemptsAtFive, false)], deed := startsT3511Now, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyDoesNotWait.watch : Watch emergencyDoesNotWait where read := fun es => onlyAbout (emergencyDoesNotWaitCases.flatMap (·.2.2)) (ueSteps initialFailed .whole es)

def processesContainedRequestCases : List StepCase :=
  [([tookShortWay], [], [processesContained])]

/-- If the REGISTRATION REQUEST has the NAS message container IE, the AMF processes the REGISTRATION REQUEST obtained from it. -/
abbrev processesContainedRequest : Rule (Step amfReadsUpdate) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase processesContainedRequestCases
  demands x := x.done = true
  respected := { facts := [(tookShortWay, true)], deed := processesContained, done := true }
  broken := { facts := [(tookShortWay, true)], deed := processesContained, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def processesContainedRequest.watch : Watch processesContainedRequest where read := fun es => onlyAbout (processesContainedRequestCases.flatMap (·.2.2)) (networkSteps amfReadsUpdate .whole es)

def completesWithWholeUpdateCases : List StepCase :=
  [([cameFromS1Idle], [hadValidContext], [containsWholeUpdate])]

/-- A UE that had no valid 5G NAS security context when it sent its REGISTRATION REQUEST after an inter-system change from S1 mode to N1 mode in 5GMM-IDLE mode includes the entire message in the NAS message container IE of the SECURITY MODE COMPLETE. -/
abbrev completesWithWholeUpdate : Rule (Step completesSecurityInUpdate) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase completesWithWholeUpdateCases
  demands x := x.done = true
  respected := { facts := [(cameFromS1Idle, true), (hadValidContext, false)], deed := containsWholeUpdate, done := true }
  broken := { facts := [(cameFromS1Idle, true), (hadValidContext, false)], deed := containsWholeUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completesWithWholeUpdate.watch : Watch completesWithWholeUpdate where read := fun es => onlyAbout (completesWithWholeUpdateCases.flatMap (·.2.2)) (ueSteps completesSecurityInUpdate .whole es)

end FiveG.Nas
