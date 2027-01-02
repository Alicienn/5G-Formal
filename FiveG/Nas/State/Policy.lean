import FiveG.Nas.General.Vocabulary
import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Mobility.Vocabulary
import FiveG.Nas.Registration.Vocabulary

/-! The delivery of UE policies between the PCF and the UE (24.501 annex D). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## PTI and identifiers -/

def isPcf := fact "the PCF that serves one UE for UE policies"
def pcfInitiates := genCause "the PCF initiates a UE policy delivery procedure"
def ueInitiatesPolicy := genCause "the UE initiates a UE policy delivery procedure"
def answersPolicy := genCause "the UE or the PCF sends a response message, or the PCF a command message, as the result of a UE policy delivery message that it received"
def matchesHplmn := genCause "the UE or the PCF evaluates whether the PLMN ID part of a UPSI refers to the HPLMN"
def codeOfImsi := fact "given a PLMN ID equal to the HPLMN code derived from the IMSI"
def byUeRequest := fact "on a UE POLICY PROVISIONING REQUEST of the UE"
def usesPtiOfPcf := genDeed "uses a valid PTI from 80H to FEH"
def usesPtiOfUe := genDeed "uses a valid PTI from 01H to 77H"
def repeatsPti := genDeed "puts in its message the PTI of the message received"
def putsOtherPti := genDeed "puts in its message another PTI than that of the message received"
def deemsHplmn := genDeed "considers that it refers to the HPLMN"
/-! ## The network-requested UE policy management -/

def pcfManages := genCause "the PCF initiates the network-requested UE policy management procedure"
def commandComes := genCause "the UE receives a MANAGE UE POLICY COMMAND with a PTI that no such procedure uses"
def commandExecuted := genCause "the UE has handled all instructions of a MANAGE UE POLICY COMMAND"
def completeComes := genCause "the PCF receives a MANAGE UE POLICY COMPLETE"
def commandRejectComes := genCause "the PCF receives a MANAGE UE POLICY COMMAND REJECT"
def ueNotReachable := genCause "the AMF tells the PCF that the UE is not reachable"
def t3501Expires := genCause "T3501 of the PCF expires"
def badInstruction := genCause "the UE receives an instruction about a UE policy section that it may not accept"
def policyAnswerLost := genCause "the lower layers tell the UE that its MANAGE UE POLICY COMPLETE or COMMAND REJECT was not transmitted"
def commandRepeated := genCause "the UE receives a MANAGE UE POLICY COMMAND with the PTI of one that it received before"
def sectionsKept := genCause "the UE has stored UE policy sections"
def byProvisioningRequest := fact "triggered by a UE-requested provisioning of V2X, ProSe, A2X or RSLPP policies"
def homePcf := fact "a PCF of the HPLMN or of the subscribed SNPN"
def vpsSupported := fact "with a UE that supports VPS URSP"
def sectionKnown := fact "about a UPSI for which the UE has a stored UE policy section"
def sectionEmpty := fact "about an instruction whose UE policy section is empty"
def classmarkGiven := fact "given the UE policy network classmark IE"
def homeWithoutEhplmn := fact "with an empty or absent EHPLMN list and the HPLMN as RPLMN"
def homeWithEhplmn := fact "with an EHPLMN list that is not empty and an EHPLMN as RPLMN"
def homeSnpn := fact "with the subscribed SNPN as RSNPN"
def vpsGiven := fact "given the VPS URSP configuration"
def fullTuples := fact "given the replacement type full list of tuples"
def tuplesGiven := fact "given one or more tuples"
def vpsStored := fact "with a stored VPS URSP configuration"
def tupleStored := fact "about a tuple whose ID is in its stored VPS URSP configuration"
def tupleReceived := fact "about a tuple whose ID is in the received VPS URSP configuration"
def tupleWithUpsc := fact "about a received tuple with one or more UPSCs"
def allExecuted := fact "after executing all instructions successfully"
def fromSnpn := fact "about a UE policy section received from an SNPN"
def otherNetworkSection := fact "about a section for a network that is neither its RPLMN or registered SNPN nor its HPLMN or subscribed SNPN"
def newSectionsToStore := fact "with new UE policy sections to store"
def registersInOtherNetwork := fact "registering in another PLMN or SNPN than that of the section"
def aboutUrsp := fact "about a UE policy part of type URSP"
def aboutAndsp := fact "about a UE policy part of type ANDSP"
def upsiNotHplmn := fact "about a UPSI whose PLMN ID part is not the PLMN ID of its HPLMN"
def upsiNotRplmn := fact "about a UPSI whose PLMN ID part is not the PLMN ID of its RPLMN"
def upsiNotSelectedSnpn := fact "about a UPSI whose PLMN ID part is not that of the selected SNPN"
def upsiNotSubscribedSnpn := fact "about a UPSI whose PLMN ID part is not that of the subscribed SNPN"
def upsiNotRsnpn := fact "about a UPSI whose PLMN ID part is not that of its RSNPN"
def upsiOfSelectedSnpn := fact "about a UPSI whose PLMN ID part is that of the selected SNPN"
def visitsSnpn := fact "with a non-subscribed SNPN as RSNPN"
def storedIndicationForbids := fact "with a stored handling indication that forbids the URSP of non-subscribed SNPNs"
def noStoredIndication := fact "without a stored handling indication for the URSP of non-subscribed SNPNs"
def configuredIndicationForbids := fact "with a preconfigured handling indication that forbids the URSP of non-subscribed SNPNs"
def policyExpiriesLeft := fact "at one of the first four expiries of T3501"
def policyFifthExpiry := fact "at the fifth expiry of T3501"
def copiesRequestPti := genDeed "sets the PTI IE to that of the UE POLICY PROVISIONING REQUEST"
def allocatesPolicyPti := genDeed "allocates a PTI not in use and sets the PTI IE to it"
def putsSections := genDeed "includes the UE policy section management list IE with the sections to add, modify or delete"
def putsNetworkClassmark := genDeed "includes the UE policy network classmark IE with the handling indication for the URSP of non-subscribed SNPNs"
def putsVpsConfiguration := genDeed "includes the VPS URSP configuration IE"
def sendsPolicyCommand := genDeed "sends the MANAGE UE POLICY COMMAND to the UE via the AMF"
def startsT3501 := genDeed "starts T3501"
def stopsT3501 := genDeed "stops T3501"
def resendsPolicyCommand := genDeed "retransmits the MANAGE UE POLICY COMMAND and resets and starts T3501"
def abortsPolicy := genDeed "aborts the procedure and releases the PTI"
def storesSection := genDeed "stores the UE policy section received"
def replacesSection := genDeed "replaces the stored UE policy section by the one received"
def deletesSection := genDeed "deletes the stored UE policy section"
def replacesHandling := genDeed "deletes the stored handling indication for the URSP of non-subscribed SNPNs, if any, and stores the one received, for the selected entry or PLMN subscription"
def deletesVps := genDeed "deletes the stored VPS URSP configuration, if any"
def storesVps := genDeed "stores the received VPS URSP configuration, but, at its choice, tuples without UPSC"
def deletesTuple := genDeed "deletes the stored tuple"
def replacesTuple := genDeed "replaces the stored tuple by the one received"
def keepsTuple := genDeed "keeps the stored tuple"
def ignoresTuple := genDeed "ignores the received tuple"
def addsTuple := genDeed "adds the received tuple to the stored VPS URSP configuration"
def tiesNid := genDeed "associates the NID of the SNPN with the UPSI of the section"
def keepsSection := genDeed "continues to store the section"
def sendsPolicyComplete := genDeed "sends by the NAS transport procedure a MANAGE UE POLICY COMPLETE with the PTI of the command"
def sendsPolicyReject := genDeed "sends by the NAS transport procedure a MANAGE UE POLICY COMMAND REJECT with the PTI of the command"
def listsFailures := genDeed "gives in the UE policy section management result IE the UPSI, the order and the cause of each instruction that failed"
def holdsPti := genDeed "does not release the PTI of the procedure immediately"
def deemsOthersExecuted := genDeed "considers as successfully executed the instructions of the command that the reject does not name"
def putsCause111 := genDeed "gives for the instruction cause 111 in the UE policy section management result IE of a MANAGE UE POLICY COMMAND REJECT"
def diagnosesError := genDeed "diagnoses an error"
def deemsPolicyComplete := genDeed "considers the procedure complete"
def dropsRepeatedCommand := genDeed "discards the repeated MANAGE UE POLICY COMMAND"
def resendsPolicyAnswer := genDeed "retransmits the answer that it gave to the former command"
/-! ## The UE-initiated UE state indication -/

def ueIndicatesState := genCause "the UE initiates the UE state indication procedure"
def stateIndicationComes := genCause "the PCF receives a UE STATE INDICATION"
def upsiForPlmnThere := fact "with UE policy sections whose UPSI names the HPLMN or the selected PLMN"
def upsiForSnpnThere := fact "with UE policy sections whose UPSI names the MCC and MNC of the selected SNPN and is associated with its NID"
def ueVps := fact "supporting VPS URSP"
def reportsUrspEnforcement := fact "supporting the report of URSP rule enforcement"
def extendedTags := fact "supporting the extended 802.1Q C-TAG and S-TAG traffic descriptor"
def putsPlmnUpsis := genDeed "lists in the UPSI list IE the UPSIs for the HPLMN and the selected PLMN"
def putsSnpnUpsis := genDeed "lists in the UPSI list IE the UPSIs for the selected SNPN"
def saysAndsp := genDeed "says in the UE policy classmark IE whether it supports ANDSP"
def saysEpsUrsp := genDeed "says in the UE policy classmark IE whether it supports URSP provisioning in EPS"
def setsSvpsu := genDeed "sets the SVPSU bit to supported"
def setsRure := genDeed "sets the SupportRURE bit to supported"
def setsE802 := genDeed "sets the E802CSTAG bit to supported"
def putsOsIds := genDeed "includes its OS IDs in the UE OS Id IE"
def sendsStateIndication := genDeed "sends a UE STATE INDICATION by the registration procedure"
def followsStage2Policy := genDeed "operates as 23.502 and 29.525 say"
/-! ## Use of the stored policies -/

def appliesPolicy := genCause "the UE needs to apply a kind of UE policy"
def appliesVps := genCause "the UE that supports VPS URSP sorts a stored UE policy part with URSP contents"
def policyKinds : List String := ["ANDSP", "URSP", "V2XP", "ProSeP", "A2XP", "RSLPP"]
def sectionOfHplmn := fact "of a UE policy section whose UPSI names the HPLMN"
def upscInTuple := fact "with a UPSC that a tuple of the stored VPS URSP configuration names"
def vplmnEverywhere := fact "while the UE is registered over one or both accesses and the RPLMN of each of them is a VPLMN"
def tupleNamesRplmn := fact "in a tuple with an entry for VPLMNs that has the RPLMN of an access"
def tupleNamesRplmnMcc := fact "in a tuple with an entry for MCCs that has the MCC of the RPLMN of an access"
def tupleNamesAny := fact "in a tuple with an entry for any VPLMN"
def equivalentIsVplmn := fact "while an equivalent PLMN is a VPLMN"
def tupleNamesEquivalent := fact "in a tuple with an entry for VPLMNs that has the PLMN ID of this equivalent PLMN"
def tupleNamesEquivalentMcc := fact "in a tuple with an entry for MCCs that has the MCC of this equivalent PLMN"
def considersAllParts (parameter : String) : Act := { verb := "considers all UE policy parts that it stores with contents of the kind", name := parameter }
def takesAsSignalled := genDeed "considers the part as signalled URSP"
def takesAsVpsOfRplmn := genDeed "considers the part as VPS URSP of the RPLMN"
def takesAsVpsOfEquivalent := genDeed "considers the part as VPS URSP of the equivalent PLMN"
def takesAsPgUrsp := genDeed "considers the part as PG URSP"

/-- What a PCF meets of this cause, as `ueSteps` and `networkSteps` say it for the UE and for the AMF with the SMF. -/
def pcfSteps (c : Act) (p : Part := .whole) (es : List Event) : List (Nat × Step c p) := (nodesOf isPcf es).flatMap fun l => (momentsOf l).flatMap (·.steps c p)

def pcfPtiCases : List StepCase :=
  [([], [byUeRequest], [usesPtiOfPcf])]

/-- A PCF that initiates a procedure includes a valid PTI from 80H to FEH in its command message, unless the command answers a request of the UE. -/
abbrev pcfPti : Rule (Step pcfInitiates) where
  sources := [⟨"24.501", "D.1.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfPtiCases
  demands x := x.done = true
  respected := { facts := [(byUeRequest, false)], deed := usesPtiOfPcf, done := true }
  broken := { facts := [(byUeRequest, false)], deed := usesPtiOfPcf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfPti.watch : Watch pcfPti where read := fun es => onlyAbout (pcfPtiCases.flatMap (·.2.2)) (pcfSteps pcfInitiates .whole es)

def uePtiCases : List StepCase :=
  [([], [], [usesPtiOfUe])]

/-- A UE that initiates a procedure includes a valid PTI from 01H to 77H in its message. -/
abbrev uePti : Rule (Step ueInitiatesPolicy) where
  sources := [⟨"24.501", "D.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase uePtiCases
  demands x := x.done = true
  respected := { facts := [], deed := usesPtiOfUe, done := true }
  broken := { facts := [], deed := usesPtiOfUe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uePti.watch : Watch uePti where read := fun es => onlyAbout (uePtiCases.flatMap (·.2.2)) (ueSteps ueInitiatesPolicy .whole es)

def samePtiCases : List StepCase :=
  [([], [], [repeatsPti])]

/-- A response message, and a command message that results from a request message, has the PTI of the message received. -/
abbrev samePti : Rule (Step answersPolicy) where
  sources := [⟨"24.501", "D.1.2"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.inCase samePtiCases
  demands x := x.done = true
  respected := { facts := [], deed := repeatsPti, done := true }
  broken := { facts := [], deed := repeatsPti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def samePti.watch : Watch samePti where read := fun es => onlyAbout (samePtiCases.flatMap (·.2.2)) (ueSteps answersPolicy .whole es ++ pcfSteps answersPolicy .whole es)

def noOtherPtiCases : List StepCase :=
  [([], [], [putsOtherPti])]

/-- Such a message has no other PTI than that of the message received. -/
abbrev noOtherPti : Rule (Step answersPolicy) where
  sources := [⟨"24.501", "D.1.2"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.inCase noOtherPtiCases
  demands x := x.done = false
  respected := { facts := [], deed := putsOtherPti, done := false }
  broken := { facts := [], deed := putsOtherPti, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherPti.watch : Watch noOtherPti where read := fun es => onlyAbout (noOtherPtiCases.flatMap (·.2.2)) (ueSteps answersPolicy .whole es ++ pcfSteps answersPolicy .whole es)

def upsiOfHplmnCases : List StepCase :=
  [([], [codeOfImsi], [deemsHplmn])]

/-- The PLMN ID part of a UPSI refers to the HPLMN only when it is the HPLMN code derived from the IMSI, whatever the EHPLMN list says. -/
abbrev upsiOfHplmn : Rule (Step matchesHplmn) where
  sources := [⟨"24.501", "D.1.1"⟩]
  strength := .must
  actors := ["UE", "PCF"]
  applies x := x.inCase upsiOfHplmnCases
  demands x := x.done = false
  respected := { facts := [(codeOfImsi, false)], deed := deemsHplmn, done := false }
  broken := { facts := [(codeOfImsi, false)], deed := deemsHplmn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upsiOfHplmn.watch : Watch upsiOfHplmn where read := fun es => onlyAbout (upsiOfHplmnCases.flatMap (·.2.2)) (ueSteps matchesHplmn .whole es ++ pcfSteps matchesHplmn .whole es)

def pcfSendsCommandCases : List StepCase :=
  [([byProvisioningRequest], [], [copiesRequestPti]),
   ([], [byProvisioningRequest], [allocatesPolicyPti]),
   ([], [], [putsSections, sendsPolicyCommand, startsT3501])]

/-- To manage UE policies the PCF sends a MANAGE UE POLICY COMMAND via the AMF, with the PTI of the UE POLICY PROVISIONING REQUEST that triggered it or else with a PTI not in use, and with the sections to add, modify or delete, and starts T3501. -/
abbrev pcfSendsCommand : Rule (Step pcfManages) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfSendsCommandCases
  demands x := x.done = true
  respected := { facts := [(byProvisioningRequest, true)], deed := copiesRequestPti, done := true }
  broken := { facts := [(byProvisioningRequest, true)], deed := copiesRequestPti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfSendsCommand.watch : Watch pcfSendsCommand where read := fun es => onlyAbout (pcfSendsCommandCases.flatMap (·.2.2)) (pcfSteps pcfManages .whole es)

def pcfMayAddCases : List StepCase :=
  [([homePcf], [], [putsNetworkClassmark]),
   ([vpsSupported], [], [putsVpsConfiguration])]

/-- A PCF of the HPLMN or the subscribed SNPN may add the UE policy network classmark IE, and a PCF may add the VPS URSP configuration for a UE that supports VPS URSP. -/
abbrev pcfMayAdd : Rule (Step pcfManages) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.inCase pcfMayAddCases
  demands x := x.done = true
  respected := { facts := [(homePcf, true)], deed := putsNetworkClassmark, done := true }
  broken := { facts := [(homePcf, true)], deed := putsNetworkClassmark, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayAdd.watch : Watch pcfMayAdd where read := fun es => onlyAbout (pcfMayAddCases.flatMap (·.2.2)) (pcfSteps pcfManages .whole es)

def pcfAddsNotCases : List StepCase :=
  [([], [homePcf], [putsNetworkClassmark]),
   ([], [vpsSupported], [putsVpsConfiguration])]

/-- A PCF that is not of the HPLMN or the subscribed SNPN does not add the UE policy network classmark IE, and no PCF adds the VPS URSP configuration for a UE that does not support VPS URSP. -/
abbrev pcfAddsNot : Rule (Step pcfManages) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfAddsNotCases
  demands x := x.done = false
  respected := { facts := [(homePcf, false)], deed := putsNetworkClassmark, done := false }
  broken := { facts := [(homePcf, false)], deed := putsNetworkClassmark, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfAddsNot.watch : Watch pcfAddsNot where read := fun es => onlyAbout (pcfAddsNotCases.flatMap (·.2.2)) (pcfSteps pcfManages .whole es)

def ueExecutesCases : List StepCase :=
  [([], [sectionKnown, sectionEmpty], [storesSection]),
   ([sectionKnown], [sectionEmpty], [replacesSection]),
   ([sectionKnown, sectionEmpty], [], [deletesSection])]

/-- For each instruction the UE stores the section when it has none for the UPSI, replaces the one it has, and deletes it when the section of the instruction is empty. -/
abbrev ueExecutes : Rule (Step commandComes) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueExecutesCases
  demands x := x.done = true
  respected := { facts := [(sectionKnown, false), (sectionEmpty, false)], deed := storesSection, done := true }
  broken := { facts := [(sectionKnown, false), (sectionEmpty, false)], deed := storesSection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueExecutes.watch : Watch ueExecutes where read := fun es => onlyAbout (ueExecutesCases.flatMap (·.2.2)) (ueSteps commandComes .whole es)

def ueTakesHandlingCases : List StepCase :=
  [([classmarkGiven, homeWithoutEhplmn], [], [replacesHandling]),
   ([classmarkGiven, homeWithEhplmn], [], [replacesHandling]),
   ([classmarkGiven, homeSnpn], [], [replacesHandling])]

/-- When the command has the UE policy network classmark IE and the UE is at home, in the HPLMN without EHPLMN list, in an EHPLMN with such a list, or in its subscribed SNPN, it replaces its handling indication for the URSP of non-subscribed SNPNs by the one received. -/
abbrev ueTakesHandling : Rule (Step commandComes) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueTakesHandlingCases
  demands x := x.done = true
  respected := { facts := [(classmarkGiven, true), (homeWithoutEhplmn, true)], deed := replacesHandling, done := true }
  broken := { facts := [(classmarkGiven, true), (homeWithoutEhplmn, true)], deed := replacesHandling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueTakesHandling.watch : Watch ueTakesHandling where read := fun es => onlyAbout (ueTakesHandlingCases.flatMap (·.2.2)) (ueSteps commandComes .whole es)

def ueTakesVpsCases : List StepCase :=
  [([ueVps, vpsGiven, fullTuples], [], [deletesVps]),
   ([ueVps, vpsGiven, tuplesGiven], [vpsStored], [storesVps]),
   ([ueVps, vpsGiven, tuplesGiven, vpsStored, tupleStored, tupleReceived], [fullTuples, tupleWithUpsc], [deletesTuple]),
   ([ueVps, vpsGiven, tuplesGiven, vpsStored, tupleStored, tupleReceived, tupleWithUpsc], [fullTuples], [replacesTuple]),
   ([ueVps, vpsGiven, tuplesGiven, vpsStored, tupleStored], [fullTuples, tupleReceived], [keepsTuple]),
   ([ueVps, vpsGiven, tuplesGiven, vpsStored, tupleReceived], [fullTuples, tupleStored, tupleWithUpsc], [ignoresTuple]),
   ([ueVps, vpsGiven, tuplesGiven, vpsStored, tupleReceived, tupleWithUpsc], [fullTuples, tupleStored], [addsTuple])]

/-- A UE that supports VPS URSP deletes its stored VPS URSP configuration when the one received is a full list; without a stored one it stores the tuples received; with one it deletes, replaces or keeps each stored tuple, as the received one of this ID has no UPSC, has some, or is missing, and ignores or adds a received tuple of a new ID, as it has no UPSC or some. -/
abbrev ueTakesVps : Rule (Step commandComes) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueTakesVpsCases
  demands x := x.done = true
  respected := { facts := [(ueVps, true), (vpsGiven, true), (fullTuples, true)], deed := deletesVps, done := true }
  broken := { facts := [(ueVps, true), (vpsGiven, true), (fullTuples, true)], deed := deletesVps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueTakesVps.watch : Watch ueTakesVps where read := fun es => onlyAbout (ueTakesVpsCases.flatMap (·.2.2)) (ueSteps commandComes .whole es)

def nidTiedCases : List StepCase :=
  [([fromSnpn], [sectionEmpty], [tiesNid])]

/-- The UE associates the NID of the SNPN with the UPSI of a UE policy section that it received from it and stores. -/
abbrev nidTied : Rule (Step commandComes) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nidTiedCases
  demands x := x.done = true
  respected := { facts := [(fromSnpn, true), (sectionEmpty, false)], deed := tiesNid, done := true }
  broken := { facts := [(fromSnpn, true), (sectionEmpty, false)], deed := tiesNid, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nidTied.watch : Watch nidTied where read := fun es => onlyAbout (nidTiedCases.flatMap (·.2.2)) (ueSteps commandComes .whole es)

def sectionsMayStayCases : List StepCase :=
  [([registersInOtherNetwork], [], [keepsSection]),
   ([otherNetworkSection, newSectionsToStore], [], [deletesSection])]

/-- The UE may keep a UE policy section when it registers in another network, and, if it needs to before it stores new ones, may delete those for networks that are neither the registered nor its home or subscribed one. -/
abbrev sectionsMayStay : Rule (Step sectionsKept) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase sectionsMayStayCases
  demands x := x.done = true
  respected := { facts := [(registersInOtherNetwork, true)], deed := keepsSection, done := true }
  broken := { facts := [(registersInOtherNetwork, true)], deed := keepsSection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sectionsMayStay.watch : Watch sectionsMayStay where read := fun es => onlyAbout (sectionsMayStayCases.flatMap (·.2.2)) (ueSteps sectionsKept .whole es)

def ueAnswersCases : List StepCase :=
  [([allExecuted], [], [sendsPolicyComplete]),
   ([], [allExecuted], [sendsPolicyReject, listsFailures])]

/-- When all instructions were executed the UE sends a MANAGE UE POLICY COMPLETE, and otherwise a MANAGE UE POLICY COMMAND REJECT that names each instruction that failed, with the PTI of the command and by the NAS transport procedure. -/
abbrev ueAnswers : Rule (Step commandExecuted) where
  sources := [⟨"24.501", "D.2.1.3"⟩, ⟨"24.501", "D.2.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAnswersCases
  demands x := x.done = true
  respected := { facts := [(allExecuted, true)], deed := sendsPolicyComplete, done := true }
  broken := { facts := [(allExecuted, true)], deed := sendsPolicyComplete, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAnswers.watch : Watch ueAnswers where read := fun es => onlyAbout (ueAnswersCases.flatMap (·.2.2)) (ueSteps commandExecuted .whole es)

def pcfStopsOnCompleteCases : List StepCase :=
  [([], [], [stopsT3501])]

/-- On the MANAGE UE POLICY COMPLETE the PCF stops T3501. -/
abbrev pcfStopsOnComplete : Rule (Step completeComes) where
  sources := [⟨"24.501", "D.2.1.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfStopsOnCompleteCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsT3501, done := true }
  broken := { facts := [], deed := stopsT3501, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfStopsOnComplete.watch : Watch pcfStopsOnComplete where read := fun es => onlyAbout (pcfStopsOnCompleteCases.flatMap (·.2.2)) (pcfSteps completeComes .whole es)

def pcfHoldsPtiCases : List StepCase :=
  [([], [], [holdsPti])]

/-- On the MANAGE UE POLICY COMPLETE the PCF should take care that the PTI of the procedure is not released immediately. -/
abbrev pcfHoldsPti : Rule (Step completeComes) where
  sources := [⟨"24.501", "D.2.1.3"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.inCase pcfHoldsPtiCases
  demands x := x.done = true
  respected := { facts := [], deed := holdsPti, done := true }
  broken := { facts := [], deed := holdsPti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfHoldsPti.watch : Watch pcfHoldsPti where read := fun es => onlyAbout (pcfHoldsPtiCases.flatMap (·.2.2)) (pcfSteps completeComes .whole es)

def pcfStopsOnRejectCases : List StepCase :=
  [([], [], [stopsT3501, deemsOthersExecuted])]

/-- On the MANAGE UE POLICY COMMAND REJECT the PCF stops T3501 and considers the instructions that it does not name as successfully executed. -/
abbrev pcfStopsOnReject : Rule (Step commandRejectComes) where
  sources := [⟨"24.501", "D.2.1.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfStopsOnRejectCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsT3501, done := true }
  broken := { facts := [], deed := stopsT3501, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfStopsOnReject.watch : Watch pcfStopsOnReject where read := fun es => onlyAbout (pcfStopsOnRejectCases.flatMap (·.2.2)) (pcfSteps commandRejectComes .whole es)

/-- On the MANAGE UE POLICY COMMAND REJECT the PCF should take care that the PTI of the procedure is not released immediately. -/
abbrev pcfHoldsPtiOnReject : Rule (Step commandRejectComes) where
  sources := [⟨"24.501", "D.2.1.4"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.inCase pcfHoldsPtiCases
  demands x := x.done = true
  respected := { facts := [], deed := holdsPti, done := true }
  broken := { facts := [], deed := holdsPti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfHoldsPtiOnReject.watch : Watch pcfHoldsPtiOnReject where read := fun es => onlyAbout (pcfHoldsPtiCases.flatMap (·.2.2)) (pcfSteps commandRejectComes .whole es)

/-- When the AMF tells that the UE is not reachable the PCF stops T3501. -/
abbrev pcfStopsUnreachable : Rule (Step ueNotReachable) where
  sources := [⟨"24.501", "D.2.1.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfStopsOnCompleteCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsT3501, done := true }
  broken := { facts := [], deed := stopsT3501, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfStopsUnreachable.watch : Watch pcfStopsUnreachable where read := fun es => onlyAbout (pcfStopsOnCompleteCases.flatMap (·.2.2)) (pcfSteps ueNotReachable .whole es)

def pcfRepeatsCases : List StepCase :=
  [([policyExpiriesLeft], [policyFifthExpiry], [resendsPolicyCommand]),
   ([policyFifthExpiry], [], [abortsPolicy])]

/-- At each of the first four expiries of T3501 the PCF retransmits the command and starts T3501 again; at the fifth it aborts the procedure and releases the PTI. -/
abbrev pcfRepeats : Rule (Step t3501Expires) where
  sources := [⟨"24.501", "D.2.1.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfRepeatsCases
  demands x := x.done = true
  respected := { facts := [(policyExpiriesLeft, true), (policyFifthExpiry, false)], deed := resendsPolicyCommand, done := true }
  broken := { facts := [(policyExpiriesLeft, true), (policyFifthExpiry, false)], deed := resendsPolicyCommand, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfRepeats.watch : Watch pcfRepeats where read := fun es => onlyAbout (pcfRepeatsCases.flatMap (·.2.2)) (pcfSteps t3501Expires .whole es)

def pcfRepeatsNoMoreCases : List StepCase :=
  [([policyFifthExpiry], [], [resendsPolicyCommand]),
   ([policyExpiriesLeft], [policyFifthExpiry], [abortsPolicy])]

/-- At the fifth expiry of T3501 the PCF does not retransmit the command again, and it does not abort at an earlier one. -/
abbrev pcfRepeatsNoMore : Rule (Step t3501Expires) where
  sources := [⟨"24.501", "D.2.1.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfRepeatsNoMoreCases
  demands x := x.done = false
  respected := { facts := [(policyFifthExpiry, true)], deed := resendsPolicyCommand, done := false }
  broken := { facts := [(policyFifthExpiry, true)], deed := resendsPolicyCommand, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfRepeatsNoMore.watch : Watch pcfRepeatsNoMore where read := fun es => onlyAbout (pcfRepeatsNoMoreCases.flatMap (·.2.2)) (pcfSteps t3501Expires .whole es)

def badInstructionRefusedCases : List StepCase :=
  [([aboutUrsp, upsiNotHplmn], [snpnMode], [putsCause111]),
   ([aboutUrsp, snpnMode, upsiNotSelectedSnpn], [], [putsCause111]),
   ([aboutAndsp, upsiNotHplmn, upsiNotRplmn], [snpnMode], [putsCause111]),
   ([aboutAndsp, snpnMode, upsiNotSubscribedSnpn, upsiNotRsnpn], [], [putsCause111]),
   ([aboutUrsp, snpnMode, upsiOfSelectedSnpn, visitsSnpn, storedIndicationForbids], [], [putsCause111]),
   ([aboutUrsp, snpnMode, upsiOfSelectedSnpn, visitsSnpn, noStoredIndication, configuredIndicationForbids], [], [putsCause111])]

/-- The UE answers with cause 111 for an instruction with URSP for another PLMN than its HPLMN, or, in SNPN access operation mode, another than the selected SNPN, or the SNPN is not the subscribed one and the stored, or else the preconfigured, handling indication forbids it; and for one with ANDSP for a PLMN that is neither its HPLMN nor its RPLMN, or an SNPN that is neither the subscribed one nor its RSNPN. -/
abbrev badInstructionRefused : Rule (Step badInstruction) where
  sources := [⟨"24.501", "D.2.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase badInstructionRefusedCases
  demands x := x.done = true
  respected := { facts := [(aboutUrsp, true), (upsiNotHplmn, true), (snpnMode, false)], deed := putsCause111, done := true }
  broken := { facts := [(aboutUrsp, true), (upsiNotHplmn, true), (snpnMode, false)], deed := putsCause111, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def badInstructionRefused.watch : Watch badInstructionRefused where read := fun es => onlyAbout (badInstructionRefusedCases.flatMap (·.2.2)) (ueSteps badInstruction .whole es)

def lostAnswerEndsCases : List StepCase :=
  [([], [], [deemsPolicyComplete])]

/-- When its MANAGE UE POLICY COMPLETE or COMMAND REJECT was not transmitted the UE considers the procedure complete. -/
abbrev lostAnswerEnds : Rule (Step policyAnswerLost) where
  sources := [⟨"24.501", "D.2.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lostAnswerEndsCases
  demands x := x.done = true
  respected := { facts := [], deed := deemsPolicyComplete, done := true }
  broken := { facts := [], deed := deemsPolicyComplete, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostAnswerEnds.watch : Watch lostAnswerEnds where read := fun es => onlyAbout (lostAnswerEndsCases.flatMap (·.2.2)) (ueSteps policyAnswerLost .whole es)

def lostAnswerNoErrorCases : List StepCase :=
  [([], [], [diagnosesError])]

/-- When its MANAGE UE POLICY COMPLETE or COMMAND REJECT was not transmitted the UE diagnoses no error. -/
abbrev lostAnswerNoError : Rule (Step policyAnswerLost) where
  sources := [⟨"24.501", "D.2.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lostAnswerNoErrorCases
  demands x := x.done = false
  respected := { facts := [], deed := diagnosesError, done := false }
  broken := { facts := [], deed := diagnosesError, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lostAnswerNoError.watch : Watch lostAnswerNoError where read := fun es => onlyAbout (lostAnswerNoErrorCases.flatMap (·.2.2)) (ueSteps policyAnswerLost .whole es)

def repeatedCommandCases : List StepCase :=
  [([], [], [dropsRepeatedCommand, resendsPolicyAnswer])]

/-- On a command with the PTI of a former one the UE discards it and retransmits the answer that it gave to the former one. -/
abbrev repeatedCommand : Rule (Step commandRepeated) where
  sources := [⟨"24.501", "D.2.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase repeatedCommandCases
  demands x := x.done = true
  respected := { facts := [], deed := dropsRepeatedCommand, done := true }
  broken := { facts := [], deed := dropsRepeatedCommand, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatedCommand.watch : Watch repeatedCommand where read := fun es => onlyAbout (repeatedCommandCases.flatMap (·.2.2)) (ueSteps commandRepeated .whole es)

def ueTellsStateCases : List StepCase :=
  [([], [], [allocatesPolicyPti, saysAndsp, saysEpsUrsp, sendsStateIndication]),
   ([upsiForPlmnThere], [snpnMode], [putsPlmnUpsis]),
   ([snpnMode, upsiForSnpnThere], [], [putsSnpnUpsis]),
   ([ueVps], [], [setsSvpsu]),
   ([reportsUrspEnforcement], [], [setsRure]),
   ([extendedTags], [], [setsE802])]

/-- The UE sends by the registration procedure a UE STATE INDICATION with a PTI not in use, the UPSIs of its sections for the HPLMN and the selected PLMN or, in SNPN access operation mode, for the selected SNPN, and whether it supports ANDSP and URSP provisioning in EPS; it sets the bits for VPS URSP, for the report of URSP rule enforcement and for the extended tag traffic descriptor when it supports them. -/
abbrev ueTellsState : Rule (Step ueIndicatesState) where
  sources := [⟨"24.501", "D.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueTellsStateCases
  demands x := x.done = true
  respected := { facts := [], deed := allocatesPolicyPti, done := true }
  broken := { facts := [], deed := allocatesPolicyPti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueTellsState.watch : Watch ueTellsState where read := fun es => onlyAbout (ueTellsStateCases.flatMap (·.2.2)) (ueSteps ueIndicatesState .whole es)

def ueMayTellOsCases : List StepCase :=
  [([], [], [putsOsIds])]

/-- The UE may include its OS IDs in the UE STATE INDICATION. -/
abbrev ueMayTellOs : Rule (Step ueIndicatesState) where
  sources := [⟨"24.501", "D.2.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayTellOsCases
  demands x := x.done = true
  respected := { facts := [], deed := putsOsIds, done := true }
  broken := { facts := [], deed := putsOsIds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayTellOs.watch : Watch ueMayTellOs where read := fun es => onlyAbout (ueMayTellOsCases.flatMap (·.2.2)) (ueSteps ueIndicatesState .whole es)

def pcfTakesStateCases : List StepCase :=
  [([], [], [followsStage2Policy])]

/-- On a UE STATE INDICATION the PCF operates as 23.502 and 29.525 say. -/
abbrev pcfTakesState : Rule (Step stateIndicationComes) where
  sources := [⟨"24.501", "D.2.2.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfTakesStateCases
  demands x := x.done = true
  respected := { facts := [], deed := followsStage2Policy, done := true }
  broken := { facts := [], deed := followsStage2Policy, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfTakesState.watch : Watch pcfTakesState where read := fun es => onlyAbout (pcfTakesStateCases.flatMap (·.2.2)) (pcfSteps stateIndicationComes .whole es)

def policyAssembledCases : List StepCase :=
  [([], [], (policyKinds.map considersAllParts))]

/-- To apply ANDSP, URSP, V2XP, ProSeP, A2XP or RSLPP the UE considers all UE policy parts that it stores with contents of that kind. -/
abbrev policyAssembled : Rule (Step appliesPolicy) where
  sources := [⟨"24.501", "D.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase policyAssembledCases
  demands x := x.done = true
  respected := { facts := [], deed := considersAllParts "ANDSP", done := true }
  broken := { facts := [], deed := considersAllParts "ANDSP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyAssembled.watch : Watch policyAssembled where read := fun es => onlyAbout (policyAssembledCases.flatMap (·.2.2)) (ueSteps appliesPolicy .whole es)

def vpsSortedCases : List StepCase :=
  [([sectionOfHplmn, upscInTuple, vplmnEverywhere, tupleNamesRplmn], [], [takesAsVpsOfRplmn]),
   ([sectionOfHplmn, upscInTuple, vplmnEverywhere, tupleNamesRplmnMcc], [], [takesAsVpsOfRplmn]),
   ([sectionOfHplmn, upscInTuple, vplmnEverywhere, tupleNamesAny], [], [takesAsVpsOfRplmn]),
   ([sectionOfHplmn, upscInTuple, vplmnEverywhere, equivalentIsVplmn, tupleNamesEquivalent], [], [takesAsVpsOfEquivalent]),
   ([sectionOfHplmn, upscInTuple, vplmnEverywhere, equivalentIsVplmn, tupleNamesEquivalentMcc], [], [takesAsVpsOfEquivalent]),
   ([sectionOfHplmn, upscInTuple, vplmnEverywhere, equivalentIsVplmn, tupleNamesAny], [], [takesAsVpsOfEquivalent]),
   ([], [sectionOfHplmn], [takesAsPgUrsp]),
   ([], [upscInTuple], [takesAsPgUrsp]),
   ([], [], [takesAsSignalled])]

/-- A UE that supports VPS URSP considers a stored part with URSP, of a section for the HPLMN whose UPSC a tuple names, as VPS URSP of the RPLMN when it is registered in VPLMNs only and the tuple names the RPLMN of an access, its MCC or any VPLMN, and of an equivalent PLMN that is a VPLMN when the tuple names that PLMN, its MCC or any VPLMN. All other parts are PG URSP. Every part with URSP is signalled URSP. -/
abbrev vpsSorted : Rule (Step appliesVps) where
  sources := [⟨"24.501", "D.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase vpsSortedCases
  demands x := x.done = true
  respected := { facts := [(sectionOfHplmn, true), (upscInTuple, true), (vplmnEverywhere, true), (tupleNamesRplmn, true)], deed := takesAsVpsOfRplmn, done := true }
  broken := { facts := [(sectionOfHplmn, true), (upscInTuple, true), (vplmnEverywhere, true), (tupleNamesRplmn, true)], deed := takesAsVpsOfRplmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vpsSorted.watch : Watch vpsSorted where read := fun es => onlyAbout (vpsSortedCases.flatMap (·.2.2)) (ueSteps appliesVps .whole es)

end FiveG.Nas
