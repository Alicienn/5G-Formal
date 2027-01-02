import FiveG.Nas.General.Vocabulary
import FiveG.Nas.ConfigurationPairs
import FiveG.Nas.Mobility.Vocabulary
import FiveG.Nas.Registration.Vocabulary

/-! How a NAS message is made up, the causes related to the subscription, and how timers get values from other timers (24.501 8 to 10, annex A.2). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## The parts of a message -/

def composesNas := genCause "the UE or the network composes a 5GS NAS message"
def readsSecurityHeader := genCause "the UE or the network receives a 5GMM message"
def readsUnknownIei := genCause "the UE or the network meets, in the non-imperative part of a message, an IEI that it does not know there"
def is5gmm := fact "of the protocol 5GMM"
def ofSessionProtocol := fact "of the protocol 5GSM"
def isPlain := fact "sent without security protection"
def isProtected := fact "sent with security protection"
def contextAndSecurityOn := fact "under a valid 5G NAS security context, with the security functions started"
def isSmc := fact "a SECURITY MODE COMMAND"
def isSmcComplete := fact "a SECURITY MODE COMPLETE"
def repetitionSpecified := fact "whose description lets the IE come more than once"
def headerZero := fact "whose security header type is 0000"
def typeOneOrTwo := fact "an IE of type 1 or 2 by its IEI"
def typeFourOrSix := fact "an IE of type 4 or 6 by its IEI"
def inTypeSixContainer := fact "in a type 6 IE container"
def putsPlainParts := genDeed "puts in order the extended protocol discriminator, the security header type with a spare half octet, or for 5GSM the PDU session identity and the PTI, the message type and the other IEs"
def putsPtiOctet := genDeed "includes the octet of the PTI"
def putsSessionOctet := genDeed "includes the PDU session identity in the second octet"
def putsProtectedParts := genDeed "puts in order the extended protocol discriminator, the security header type with a spare half octet, the message authentication code, the sequence number and the plain message"
def putsImperativeFirst := genDeed "puts the IEs of format V, LV and LV-E before those of format T, TV, TLV and TLV-E"
def putsHalvesInOrder := genDeed "puts consecutive IEs of half an octet first in bits 1 to 4, then in bits 5 to 8, of each octet"
def repeatsIe := genDeed "includes the same IE more than once"
def putsHeaderType := genDeed "puts the security header type in bits 1 to 4 of the second octet"
def codesHeaderZero := genDeed "encodes the security header type as 0000"
def codesHeaderNew := genDeed "encodes the security header type as 0011, integrity protected with a new context"
def codesHeaderNewCiphered := genDeed "encodes the security header type as 0100, integrity protected and ciphered with a new context"
def codesHeaderReserved := genDeed "encodes the security header type with a value from 0101 to 1111"
def putsMac := genDeed "includes the message authentication code in the SECURITY PROTECTED 5GS NAS MESSAGE"
def nestsProtected := genDeed "puts a SECURITY PROTECTED 5GS NAS MESSAGE in the plain 5GS NAS message IE"
def putsWholePlain := genDeed "puts a complete plain 5GS NAS message in the plain 5GS NAS message IE"
def treatsAsPlain := genDeed "treats the message as a plain 5GS NAS message without security protection"
def takesOneOctet := genDeed "takes the IE as one octet long"
def takesLength := genDeed "takes the next octet, or the next two for type 6, as the length of the IE"
def goesToNextIe := genDeed "jumps over the unknown IE and analyses the IEs that follow"
def ptiNoMoreUsed := genCause "the procedure for which the UE allocated a PTI is completed"
def releasesPtiAfterwards := genDeed "releases the PTI"
def releasesPtiAtOnce := genDeed "releases the PTI immediately"
/-! ## Causes related to subscription options (A.2) -/

def refusesBySubscription := genCause "the network refuses a request of the UE or de-registers it, and gives a 5GMM cause"
def givesMmCause (parameter : String) : Act := { verb := "gives the 5GMM cause", name := parameter }
def causePei : List String := ["5"]
def causeServices : List String := ["7"]
def causePlmn : List String := ["11"]
def causeTa : List String := ["12"]
def causeRoaming : List String := ["13"]
def causeCells : List String := ["15"]
def causeN1 : List String := ["27"]
def causeEpc : List String := ["31"]
def causeIab : List String := ["36"]
def causeNon3gpp : List String := ["72"]
def causeTemporarySnpn : List String := ["74"]
def causePermanentSnpn : List String := ["75"]
def causeCag : List String := ["76"]
def causeWireline : List String := ["77"]
def causeUas : List String := ["79"]
def causeDisaster : List String := ["80"]
def causePositioning : List String := ["94"]
def peiNotAccepted := fact "not accepting an initial registration for emergency services that uses a PEI"
def servicesNotAllowed := fact "not allowing the UE 5GS services"
def plmnNotAllowedNow := fact "in a PLMN where the UE is not allowed to operate, by subscription or operator determined barring"
def disasterNoMore := fact "in a place where the disaster condition no longer applies"
def taNotAllowedNow := fact "in a tracking area where the UE, by subscription, is not allowed to operate"
def otherTaToFind := fact "wanting the UE to find another allowed tracking area in the same or an equivalent network"
def roamingNotHere := fact "in a tracking area where the subscription offers the UE no roaming, in a network where it offers it elsewhere"
def n1NotAllowedNow := fact "in a network that, by subscription or by policy of its operator, does not let the UE use N1 mode"
def mustGoToEpc := fact "in a PLMN where by operator policy the UE is not allowed in 5GCN and has to be redirected to EPC"
def iabNotSubscribed := fact "serving an IAB-node that is not authorized by subscription for IAB operation"
def non3gppNotAllowed := fact "asked over non-3GPP access by a UE that, by subscription, may not access 5GCN over it"
def snpnWithoutSubscription := fact "in a cell of an SNPN for which the UE has no subscription or may not use onboarding services"
def snpnPermanentlyRefused := fact "in a cell of an SNPN of globally unique identity for which the UE has no subscription, or an expired one, or may not use onboarding services"
def notInCag := fact "in a CAG cell that the allowed CAG list of the UE does not authorize, or in a non-CAG cell while the UE may use CAG cells only"
def wirelineNotAllowed := fact "asked from a wireline access area that the subscription does not allow to the 5G-RG, or to what a W-AGF acts for"
def uasNotAllowed := fact "asked for UAS services that are not allowed"
def disasterNotProvided := fact "asked for disaster roaming that the AMF does not provide to the UE for the determined PLMN"
def positioningNotAuthorized := fact "asked for user plane positioning that the subscription does not authorize"
/-! ## Timers that take their value from another (10.2, 10.3) -/

def setsUeTimer := genCause "the UE gives a value to a timer of table 10.2.1 or 10.3.1"
def setsNetworkTimer := genCause "the AMF gives a value to a timer of table 10.2.2"
def setsSmfTimer := genCause "the SMF gives a value to a timer of table 10.3.2"
def t3346Longer := fact "having given, or been given, a T3346 value greater than the non-3GPP de-registration timer"
def t3346LongerThan3512 := fact "having given a T3346 value greater than T3512"
def servesEmergency := fact "serving a UE registered for emergency services"
def gaveT3324 := fact "having put T3324 in the REGISTRATION ACCEPT"
def micoGranted := fact "having activated MICO mode for the UE"
def ownNetworkValue := fact "with a value of its own for the timer"
def timerWithNote := fact "about a timer that its table says to be calculated in NB-N1 mode"
def pagingTimer := fact "about T3513"
def ceBSupported := fact "in WB-N1 mode with a UE that supports CE mode B"
def rqTooLong := fact "given by the network more than 30 minutes for the derived QoS rule"
def addressLifetimeGiven := fact "having sent the PDU session address lifetime in the PDU SESSION MODIFICATION COMMAND"
def backOffInRelease := fact "given in a PDU SESSION RELEASE COMMAND a back-off timer value that is neither zero nor deactivated, with another cause than 39"
def setsNonDereg4 := genDeed "sets the non-3GPP de-registration timer to 4 minutes more than T3346"
def setsNonImplicit8 := genDeed "sets the non-3GPP implicit de-registration timer to 8 minutes more than T3346"
def setsNonImplicit4 := genDeed "sets the non-3GPP implicit de-registration timer to 4 minutes more than the non-3GPP de-registration timer"
def setsReachable4 := genDeed "sets the mobile reachable timer to 4 minutes more than T3512"
def setsReachableSame := genDeed "sets the mobile reachable timer to the value of T3512"
def setsReachableSum := genDeed "sets the mobile reachable timer and the implicit de-registration timer so that their sum is greater than T3346"
def setsImplicit4 := genDeed "sets the implicit de-registration timer to 4 minutes more than T3512"
def setsMonitoringSame := genDeed "sets the strictly periodic monitoring timer to the value of T3512"
def setsActiveSame := genDeed "sets the active timer to the value of T3324"
def computesByNb := genDeed "calculates the value of the timer as 4.17 says for 5GMM and 4.18 for 5GSM"
def computesPaging := genDeed "calculates T3513 with a NAS timer value that it chooses"
def takesMaximumRq := genDeed "uses 30 minutes for T3583"
def takesLifetime := genDeed "starts T3593 with the value of the PDU session address lifetime"
def restartsBackOff := genDeed "stops T3584 or T3585 and starts it with the value of the back-off timer IE"

def plainComposedCases : List StepCase :=
  [([isPlain], [], [putsPlainParts]),
   ([ofSessionProtocol, isPlain], [], [putsSessionOctet, putsPtiOctet]),
   ([isProtected], [], [putsProtectedParts])]

/-- A plain 5GS NAS message has its parts in the order of 9.1.1; a 5GSM message has the PDU session identity in its second octet and then the PTI. A security protected one has the discriminator, the header type, the message authentication code, the sequence number and the plain message. -/
abbrev plainComposed : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase plainComposedCases
  demands x := x.done = true
  respected := { facts := [(isPlain, true)], deed := putsPlainParts, done := true }
  broken := { facts := [(isPlain, true)], deed := putsPlainParts, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plainComposed.watch : Watch plainComposed where read := fun es => onlyAbout (plainComposedCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def elementsInOrderCases : List StepCase :=
  [([isPlain], [], [putsImperativeFirst, putsHalvesInOrder])]

/-- In a message the IEs of format V, LV and LV-E, the imperative part, come before those of format T, TV, TLV and TLV-E; of consecutive IEs of half an octet the first takes bits 1 to 4 and the next bits 5 to 8. -/
abbrev elementsInOrder : Rule (Step composesNas) where
  sources := [⟨"24.501", "8.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase elementsInOrderCases
  demands x := x.done = true
  respected := { facts := [(isPlain, true)], deed := putsImperativeFirst, done := true }
  broken := { facts := [(isPlain, true)], deed := putsImperativeFirst, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsInOrder.watch : Watch elementsInOrder where read := fun es => onlyAbout (elementsInOrderCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def no5gsmOctetsCases : List StepCase :=
  [([isPlain], [ofSessionProtocol], [putsSessionOctet, putsPtiOctet])]

/-- A message that is not of 5GSM has no PDU session identity in its second octet and no octet for the PTI. -/
abbrev no5gsmOctets : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase no5gsmOctetsCases
  demands x := x.done = false
  respected := { facts := [(isPlain, true), (ofSessionProtocol, false)], deed := putsSessionOctet, done := false }
  broken := { facts := [(isPlain, true), (ofSessionProtocol, false)], deed := putsSessionOctet, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def no5gsmOctets.watch : Watch no5gsmOctets where read := fun es => onlyAbout (no5gsmOctetsCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def noRepeatedIeCases : List StepCase :=
  [([], [repetitionSpecified], [repeatsIe])]

/-- An IE is present at most once in a message, unless the description of the message says otherwise. -/
abbrev noRepeatedIe : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase noRepeatedIeCases
  demands x := x.done = false
  respected := { facts := [(repetitionSpecified, false)], deed := repeatsIe, done := false }
  broken := { facts := [(repetitionSpecified, false)], deed := repeatsIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRepeatedIe.watch : Watch noRepeatedIe where read := fun es => onlyAbout (noRepeatedIeCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def headerTypeWrittenCases : List StepCase :=
  [([is5gmm], [], [putsHeaderType]),
   ([is5gmm, isPlain], [isProtected], [codesHeaderZero])]

/-- Each 5GMM message has the security header type in bits 1 to 4 of its second octet; an entity that sends one without protection sends it as a plain message with the type 0000. -/
abbrev headerTypeWritten : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase headerTypeWrittenCases
  demands x := x.done = true
  respected := { facts := [(is5gmm, true)], deed := putsHeaderType, done := true }
  broken := { facts := [(is5gmm, true)], deed := putsHeaderType, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerTypeWritten.watch : Watch headerTypeWritten where read := fun es => onlyAbout (headerTypeWrittenCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def headerTypeNotCases : List StepCase :=
  [([is5gmm], [], [codesHeaderReserved]),
   ([is5gmm], [isSmc], [codesHeaderNew]),
   ([is5gmm], [isSmcComplete], [codesHeaderNewCiphered]),
   ([is5gmm, isProtected], [isPlain], [codesHeaderZero])]

/-- No 5GMM message has a reserved security header type; only a SECURITY MODE COMMAND may have 0011, and only a SECURITY MODE COMPLETE 0100; a protected message does not have 0000. -/
abbrev headerTypeNot : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase headerTypeNotCases
  demands x := x.done = false
  respected := { facts := [(is5gmm, true)], deed := codesHeaderReserved, done := false }
  broken := { facts := [(is5gmm, true)], deed := codesHeaderReserved, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerTypeNot.watch : Watch headerTypeNot where read := fun es => onlyAbout (headerTypeNotCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def headerTypeMayCases : List StepCase :=
  [([is5gmm, isSmc], [], [codesHeaderNew]),
   ([is5gmm, isSmcComplete], [], [codesHeaderNewCiphered])]

/-- The type 0011 may be used for a SECURITY MODE COMMAND, and 0100 for a SECURITY MODE COMPLETE. -/
abbrev headerTypeMay : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.3"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase headerTypeMayCases
  demands x := x.done = true
  respected := { facts := [(is5gmm, true), (isSmc, true)], deed := codesHeaderNew, done := true }
  broken := { facts := [(is5gmm, true), (isSmc, true)], deed := codesHeaderNew, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerTypeMay.watch : Watch headerTypeMay where read := fun es => onlyAbout (headerTypeMayCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def macIncludedCases : List StepCase :=
  [([isProtected, contextAndSecurityOn], [], [putsMac])]

/-- A SECURITY PROTECTED 5GS NAS MESSAGE has the message authentication code when there is a valid 5G NAS security context and the security functions are started. -/
abbrev macIncluded : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.8"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase macIncludedCases
  demands x := x.done = true
  respected := { facts := [(isProtected, true), (contextAndSecurityOn, true)], deed := putsMac, done := true }
  broken := { facts := [(isProtected, true), (contextAndSecurityOn, true)], deed := putsMac, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macIncluded.watch : Watch macIncluded where read := fun es => onlyAbout (macIncludedCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def plainInsideCases : List StepCase :=
  [([isProtected], [], [putsWholePlain])]

/-- The plain 5GS NAS message IE of a security protected message has a complete plain message. -/
abbrev plainInside : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.9"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase plainInsideCases
  demands x := x.done = true
  respected := { facts := [(isProtected, true)], deed := putsWholePlain, done := true }
  broken := { facts := [(isProtected, true)], deed := putsWholePlain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plainInside.watch : Watch plainInside where read := fun es => onlyAbout (plainInsideCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def protectedNotInsideCases : List StepCase :=
  [([], [], [nestsProtected])]

/-- The plain 5GS NAS message IE never has a SECURITY PROTECTED 5GS NAS MESSAGE. -/
abbrev protectedNotInside : Rule (Step composesNas) where
  sources := [⟨"24.501", "9.9"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase protectedNotInsideCases
  demands x := x.done = false
  respected := { facts := [], deed := nestsProtected, done := false }
  broken := { facts := [], deed := nestsProtected, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectedNotInside.watch : Watch protectedNotInside where read := fun es => onlyAbout (protectedNotInsideCases.flatMap (·.2.2)) (ueSteps composesNas .whole es ++ networkSteps composesNas .whole es)

def zeroIsPlainCases : List StepCase :=
  [([headerZero], [], [treatsAsPlain])]

/-- The receiver treats a 5GMM message with the security header type 0000 as a plain message without protection. -/
abbrev zeroIsPlain : Rule (Step readsSecurityHeader) where
  sources := [⟨"24.501", "9.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase zeroIsPlainCases
  demands x := x.done = true
  respected := { facts := [(headerZero, true)], deed := treatsAsPlain, done := true }
  broken := { facts := [(headerZero, true)], deed := treatsAsPlain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroIsPlain.watch : Watch zeroIsPlain where read := fun es => onlyAbout (zeroIsPlainCases.flatMap (·.2.2)) (ueSteps readsSecurityHeader .whole es ++ networkSteps readsSecurityHeader .whole es)

def unknownIeJumpedCases : List StepCase :=
  [([typeOneOrTwo], [inTypeSixContainer, typeFourOrSix], [takesOneOctet]),
   ([typeFourOrSix], [inTypeSixContainer, typeOneOrTwo], [takesLength]),
   ([], [inTypeSixContainer], [goesToNextIe])]

/-- For an unknown IEI in the non-imperative part the receiver determines whether the IE is one octet long, of type 1 or 2, or has a length, in one octet for type 4 and in two for type 6, and so jumps over it. This does not apply inside a type 6 IE container. -/
abbrev unknownIeJumped : Rule (Step readsUnknownIei) where
  sources := [⟨"24.501", "9.11.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase unknownIeJumpedCases
  demands x := x.done = true
  respected := { facts := [(typeOneOrTwo, true), (inTypeSixContainer, false), (typeFourOrSix, false)], deed := takesOneOctet, done := true }
  broken := { facts := [(typeOneOrTwo, true), (inTypeSixContainer, false), (typeFourOrSix, false)], deed := takesOneOctet, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownIeJumped.watch : Watch unknownIeJumped where read := fun es => onlyAbout (unknownIeJumpedCases.flatMap (·.2.2)) (ueSteps readsUnknownIei .whole es ++ networkSteps readsUnknownIei .whole es)

def ptiReleasedCases : List StepCase :=
  [([], [], [releasesPtiAfterwards])]

/-- The PTI of a procedure is released when the procedure is completed. -/
abbrev ptiReleased : Rule (Step ptiNoMoreUsed) where
  sources := [⟨"24.501", "3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ptiReleasedCases
  demands x := x.done = true
  respected := { facts := [], deed := releasesPtiAfterwards, done := true }
  broken := { facts := [], deed := releasesPtiAfterwards, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ptiReleased.watch : Watch ptiReleased where read := fun es => onlyAbout (ptiReleasedCases.flatMap (·.2.2)) (ueSteps ptiNoMoreUsed .whole es)

def ptiNotAtOnceCases : List StepCase :=
  [([], [], [releasesPtiAtOnce])]

/-- The PTI should not be released immediately. -/
abbrev ptiNotAtOnce : Rule (Step ptiNoMoreUsed) where
  sources := [⟨"24.501", "3.1"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase ptiNotAtOnceCases
  demands x := x.done = false
  respected := { facts := [], deed := releasesPtiAtOnce, done := false }
  broken := { facts := [], deed := releasesPtiAtOnce, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ptiNotAtOnce.watch : Watch ptiNotAtOnce where read := fun es => onlyAbout (ptiNotAtOnceCases.flatMap (·.2.2)) (ueSteps ptiNoMoreUsed .whole es)

def subscriptionCausesCases : List StepCase :=
  [([peiNotAccepted], [], (causePei.map givesMmCause)),
   ([servicesNotAllowed], [], (causeServices.map givesMmCause)),
   ([plmnNotAllowedNow], [], (causePlmn.map givesMmCause)),
   ([taNotAllowedNow], [otherTaToFind], (causeTa.map givesMmCause)),
   ([taNotAllowedNow, otherTaToFind], [], (causeCells.map givesMmCause)),
   ([roamingNotHere], [], (causeRoaming.map givesMmCause)),
   ([n1NotAllowedNow], [], (causeN1.map givesMmCause)),
   ([mustGoToEpc], [], (causeEpc.map givesMmCause)),
   ([iabNotSubscribed], [], (causeIab.map givesMmCause)),
   ([non3gppNotAllowed], [], (causeNon3gpp.map givesMmCause)),
   ([snpnWithoutSubscription], [snpnPermanentlyRefused], (causeTemporarySnpn.map givesMmCause)),
   ([snpnPermanentlyRefused], [], (causePermanentSnpn.map givesMmCause)),
   ([notInCag], [], (causeCag.map givesMmCause)),
   ([wirelineNotAllowed], [], (causeWireline.map givesMmCause)),
   ([uasNotAllowed], [], (causeUas.map givesMmCause)),
   ([disasterNotProvided], [], (causeDisaster.map givesMmCause)),
   ([positioningNotAuthorized], [], (causePositioning.map givesMmCause))]

/-- The network gives the 5GMM cause that stands for the reason of its refusal: 5 for a PEI that it does not accept, 7 for 5GS services, 11 for the PLMN, 12 for the tracking area, 15 when the UE should find another tracking area, 13 for roaming in the tracking area, 27 for N1 mode, 31 for a redirection to EPC, 36 for an IAB-node, 72 for non-3GPP access, 74 or 75 for an SNPN, 76 for a CAG, 77 for a wireline access area, 79 for UAS services, 80 for disaster roaming, 94 for user plane positioning. The cases are those where one reason alone holds. -/
abbrev subscriptionCauses : Rule (Step refusesBySubscription) where
  sources := [⟨"24.501", "A.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase subscriptionCausesCases
  demands x := x.done = true
  respected := { facts := [(peiNotAccepted, true)], deed := givesMmCause "5", done := true }
  broken := { facts := [(peiNotAccepted, true)], deed := givesMmCause "5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionCauses.watch : Watch subscriptionCauses where read := fun es => onlyAbout (subscriptionCausesCases.flatMap (·.2.2)) (networkSteps refusesBySubscription .whole es)

def disasterCausesCases : List StepCase :=
  [([disasterNoMore], [], (causePlmn.map givesMmCause ++ causeRoaming.map givesMmCause))]

/-- The network may also give cause 11 or 13 when the disaster condition no longer applies where the UE is. -/
abbrev disasterCauses : Rule (Step refusesBySubscription) where
  sources := [⟨"24.501", "A.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase disasterCausesCases
  demands x := x.done = true
  respected := { facts := [(disasterNoMore, true)], deed := givesMmCause "11", done := true }
  broken := { facts := [(disasterNoMore, true)], deed := givesMmCause "11", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterCauses.watch : Watch disasterCauses where read := fun es => onlyAbout (disasterCausesCases.flatMap (·.2.2)) (networkSteps refusesBySubscription .whole es)

def ueTimersDerivedCases : List StepCase :=
  [([t3346Longer], [], [setsNonDereg4]),
   ([rqTooLong], [], [takesMaximumRq]),
   ([nbN1, timerWithNote], [], [computesByNb]),
   ([backOffInRelease], [], [restartsBackOff])]

/-- The UE makes the non-3GPP de-registration timer 4 minutes longer than a T3346 that is longer than it; uses 30 minutes for T3583 when the network gives more; calculates in NB-N1 mode, as 4.17 and 4.18 say, the timers that the tables name for it; and starts T3584 or T3585 again with the back-off timer value of a PDU SESSION RELEASE COMMAND whose value is neither zero nor deactivated and whose cause is not 39. -/
abbrev ueTimersDerived : Rule (Step setsUeTimer) where
  sources := [⟨"24.501", "10.2"⟩, ⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueTimersDerivedCases
  demands x := x.done = true
  respected := { facts := [(t3346Longer, true)], deed := setsNonDereg4, done := true }
  broken := { facts := [(t3346Longer, true)], deed := setsNonDereg4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueTimersDerived.watch : Watch ueTimersDerived where read := fun es => onlyAbout (ueTimersDerivedCases.flatMap (·.2.2)) (ueSteps setsUeTimer .whole es)

def amfTimersDerivedCases : List StepCase :=
  [([], [ownNetworkValue, servesEmergency, t3346LongerThan3512], [setsReachable4]),
   ([servesEmergency], [], [setsReachableSame]),
   ([t3346LongerThan3512], [], [setsReachableSum]),
   ([micoGranted], [ownNetworkValue, t3346LongerThan3512], [setsImplicit4]),
   ([], [ownNetworkValue, t3346Longer], [setsNonImplicit4]),
   ([t3346Longer], [], [setsNonImplicit8]),
   ([], [], [setsMonitoringSame]),
   ([gaveT3324], [servesEmergency], [setsActiveSame]),
   ([nbN1, timerWithNote], [], [computesByNb]),
   ([nbN1, pagingTimer], [], [computesPaging]),
   ([ceBSupported, pagingTimer], [], [computesPaging])]

/-- The AMF gives by default the mobile reachable timer 4 minutes more than T3512, or the value of T3512 for a UE registered for emergency services; makes its sum with the implicit de-registration timer greater than a T3346 longer than T3512; gives by default the implicit de-registration timer 4 minutes more than T3512 in MICO mode, and the non-3GPP one 4 minutes more than the non-3GPP de-registration timer, or 8 more than a T3346 that is longer than that; gives the strictly periodic monitoring timer the value of T3512, and the active timer that of the T3324 that it sent, unless the UE is registered for emergency services. In NB-N1 mode it calculates the values as 4.17 says, and T3513 with a value of its own choice, as also in WB-N1 mode for a UE that supports CE mode B. -/
abbrev amfTimersDerived : Rule (Step setsNetworkTimer) where
  sources := [⟨"24.501", "10.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfTimersDerivedCases
  demands x := x.done = true
  respected := { facts := [(ownNetworkValue, false), (servesEmergency, false), (t3346LongerThan3512, false)], deed := setsReachable4, done := true }
  broken := { facts := [(ownNetworkValue, false), (servesEmergency, false), (t3346LongerThan3512, false)], deed := setsReachable4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfTimersDerived.watch : Watch amfTimersDerived where read := fun es => onlyAbout (amfTimersDerivedCases.flatMap (·.2.2)) (networkSteps setsNetworkTimer .whole es)

def smfTimersDerivedCases : List StepCase :=
  [([addressLifetimeGiven], [], [takesLifetime]),
   ([nbN1, timerWithNote], [], [computesByNb])]

/-- The SMF starts T3593 with the PDU session address lifetime when it sent one in the PDU SESSION MODIFICATION COMMAND, and calculates its timers in NB-N1 mode as 4.18 says. -/
abbrev smfTimersDerived : Rule (Step setsSmfTimer) where
  sources := [⟨"24.501", "10.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfTimersDerivedCases
  demands x := x.done = true
  respected := { facts := [(addressLifetimeGiven, true)], deed := takesLifetime, done := true }
  broken := { facts := [(addressLifetimeGiven, true)], deed := takesLifetime, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTimersDerived.watch : Watch smfTimersDerived where read := fun es => onlyAbout (smfTimersDerivedCases.flatMap (·.2.2)) (networkSteps setsSmfTimer .whole es)

end FiveG.Nas
