import FiveG.Nas.Registration.Vocabulary
import FiveG.Nas.Reading

/-! More demands of the general clauses (24.501 4.4.2.1.1, 4.6.2.2, 4.26, 5.1.3.2.2, 5.5.4.4) -/
namespace FiveG.Nas

def namesContextKsi := genCause "a node gives the ngKSI of a 5G NAS security context"
def ksiOfNative := fact "giving the ngKSI of a native 5G NAS security context"
def ksiOfMapped := fact "giving the ngKSI of its current 5G NAS security context, a mapped one"
def ksiFromAmfKey := genDeed "gives the ngKSI the value of the KSIAMF"
def ksiFromAsmeKey := genDeed "gives the ngKSI the value of the KSIASME"
def ksiSaysNative := genDeed "sets the type of security context flag of the ngKSI to native security context"
def ksiSaysMapped := genDeed "sets the type of security context flag of the ngKSI to mapped security context"
def protectsModeCommand := genCause "the AMF integrity protects a SECURITY MODE COMMAND with a 5G NAS security context"
def commandNamesItsContext := genDeed "puts the ngKSI of this very context in the ngKSI IE of the SECURITY MODE COMMAND"
def emptyPartialComes := genCause "the UE receives a new partially rejected NSSAI that has no S-NSSAI"
def deletesPartialOnly := genDeed "deletes the partially rejected NSSAI that it stored"
def deletesRaRejectedToo := genDeed "deletes its rejected NSSAI for the current registration area because of it"
def delayBudgetComes := genCause "the network receives from a UE the non-3GPP delay budget for QoS flows of a PIN"
def weighsDelayBudget := genDeed "takes this delay budget into account, so that the PINE gets its end-to-end QoS"
def hasStatusToStore := genCause "the UE has a 5GS update status to store"
def statusFileOnUsim := fact "with a USIM that has the file for the 5GS update status"
def storesNothingLasting := fact "registered for emergency services or configured for eCall only mode, when annex C lets it store nothing in a lasting way"
def statusOnUsim := genDeed "stores the 5GS update status in the non-volatile memory of the USIM"
def statusInMe := genDeed "stores the 5GS update status in the non-volatile memory of the ME"
def statusPerSnpn := genDeed "stores in the non-volatile memory of the ME a 5GS update status of its own for each SNPN of the list of subscriber data"
def relayKeyRequestComes := genCause "the AMF receives a RELAY KEY REQUEST"
def processesRelayRequest := genDeed "processes the RELAY KEY REQUEST"
def asksAusfOfRelayed := genDeed "interacts with the AUSF of the 5G ProSe remote UE or 5G ProSe end UE as 33.503 says"

def ksiFollowsContextCases : List StepCase :=
  [([ksiOfNative], [], [ksiFromAmfKey, ksiSaysNative]),
   ([ksiOfMapped], [], [ksiFromAsmeKey, ksiSaysMapped])]

/-- The ngKSI of a native 5G NAS security context is the KSIAMF with the flag of a native context; that of a current context which is mapped is the KSIASME with the flag of a mapped one. -/
abbrev ksiFollowsContext : Rule (Step namesContextKsi) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase ksiFollowsContextCases
  demands x := x.done = true
  respected := { facts := [(ksiOfNative, true)], deed := ksiFromAmfKey, done := true }
  broken := { facts := [(ksiOfNative, true)], deed := ksiFromAmfKey, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ksiFollowsContext.watch : Watch ksiFollowsContext where read := fun es => onlyAbout (ksiFollowsContextCases.flatMap (·.2.2)) (ueSteps namesContextKsi .whole es ++ networkSteps namesContextKsi .whole es)

def commandGivesKsiOfItsContextCases : List StepCase :=
  [([], [], [commandNamesItsContext])]

/-- The ngKSI IE of a SECURITY MODE COMMAND designates the 5G NAS security context that protects the integrity of this message. -/
abbrev commandGivesKsiOfItsContext : Rule (Step protectsModeCommand) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase commandGivesKsiOfItsContextCases
  demands x := x.done = true
  respected := { facts := [], deed := commandNamesItsContext, done := true }
  broken := { facts := [], deed := commandNamesItsContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandGivesKsiOfItsContext.watch : Watch commandGivesKsiOfItsContext where read := fun es => onlyAbout (commandGivesKsiOfItsContextCases.flatMap (·.2.2)) (networkSteps protectsModeCommand .whole es)

def emptyPartialEndsPartialCases : List StepCase :=
  [([], [], [deletesPartialOnly])]

/-- An empty new partially rejected NSSAI makes the UE delete the one that it stored. -/
abbrev emptyPartialEndsPartial : Rule (Step emptyPartialComes) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emptyPartialEndsPartialCases
  demands x := x.done = true
  respected := { facts := [], deed := deletesPartialOnly, done := true }
  broken := { facts := [], deed := deletesPartialOnly, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyPartialEndsPartial.watch : Watch emptyPartialEndsPartial where read := fun es => onlyAbout (emptyPartialEndsPartialCases.flatMap (·.2.2)) (ueSteps emptyPartialComes .whole es)

def emptyPartialSparesRejectedCases : List StepCase :=
  [([], [], [deletesRaRejectedToo])]

/-- It is no reason to delete the rejected NSSAI for the current registration area, which is another list. -/
abbrev emptyPartialSparesRejected : Rule (Step emptyPartialComes) where
  sources := [⟨"24.501", "4.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emptyPartialSparesRejectedCases
  demands x := x.done = false
  respected := { facts := [], deed := deletesRaRejectedToo, done := false }
  broken := { facts := [], deed := deletesRaRejectedToo, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyPartialSparesRejected.watch : Watch emptyPartialSparesRejected where read := fun es => onlyAbout (emptyPartialSparesRejectedCases.flatMap (·.2.2)) (ueSteps emptyPartialComes .whole es)

def networkWeighsDelayBudgetCases : List StepCase :=
  [([], [], [weighsDelayBudget])]

/-- The network reckons with the delay budget of the part between the PEGC and the PINE that it was given when it sees to the end-to-end QoS of the PINE. -/
abbrev networkWeighsDelayBudget : Rule (Step delayBudgetComes) where
  sources := [⟨"24.501", "4.26"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase networkWeighsDelayBudgetCases
  demands x := x.done = true
  respected := { facts := [], deed := weighsDelayBudget, done := true }
  broken := { facts := [], deed := weighsDelayBudget, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkWeighsDelayBudget.watch : Watch networkWeighsDelayBudget where read := fun es => onlyAbout (networkWeighsDelayBudgetCases.flatMap (·.2.2)) (networkSteps delayBudgetComes .whole es)

def updateStatusHasItsPlaceCases : List StepCase :=
  [([statusFileOnUsim], [snpnMode, storesNothingLasting], [statusOnUsim]),
   ([], [snpnMode, statusFileOnUsim, storesNothingLasting], [statusInMe]),
   ([snpnMode], [storesNothingLasting], [statusPerSnpn])]

/-- Out of SNPN access operation mode, the 5GS update status is kept on the USIM when the USIM has the file for it, otherwise in the ME; in this mode, in the ME, one for each subscribed SNPN. Annex C sets apart the UE registered for emergency services or configured for eCall only mode. -/
abbrev updateStatusHasItsPlace : Rule (Step hasStatusToStore) where
  sources := [⟨"24.501", "5.1.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateStatusHasItsPlaceCases
  demands x := x.done = true
  respected := { facts := [(statusFileOnUsim, true), (snpnMode, false), (storesNothingLasting, false)], deed := statusOnUsim, done := true }
  broken := { facts := [(statusFileOnUsim, true), (snpnMode, false), (storesNothingLasting, false)], deed := statusOnUsim, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateStatusHasItsPlace.watch : Watch updateStatusHasItsPlace where read := fun es => onlyAbout (updateStatusHasItsPlaceCases.flatMap (·.2.2)) (ueSteps hasStatusToStore .whole es)

def amfHandlesRelayKeyRequestCases : List StepCase :=
  [([], [], [processesRelayRequest, asksAusfOfRelayed])]

/-- The AMF handles a RELAY KEY REQUEST with the AUSF of the UE behind the relay, the remote or the end one, in the way of 33.503. -/
abbrev amfHandlesRelayKeyRequest : Rule (Step relayKeyRequestComes) where
  sources := [⟨"24.501", "5.5.4.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfHandlesRelayKeyRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := processesRelayRequest, done := true }
  broken := { facts := [], deed := processesRelayRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfHandlesRelayKeyRequest.watch : Watch amfHandlesRelayKeyRequest where read := fun es => onlyAbout (amfHandlesRelayKeyRequestCases.flatMap (·.2.2)) (networkSteps relayKeyRequestComes .whole es)

end FiveG.Nas
