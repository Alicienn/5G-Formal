import FiveG.Nas.CommonReading

/-! The NAS COUNT and the NAS sequence number (24.501 4.4.3): how the counters are made and kept, what they are at changes of system or of AMF, how the receiver estimates them, replay protection, their use in integrity protection and ciphering, and their wrap around. -/
namespace FiveG.Nas

/-! ## The counters -/

def twoCountsPerAccessCases : List StepCase :=
  [([], [], [keepsCountPairs, formsCount])]
/-- Each 5G NAS security context has, for each access type in the same PLMN, an uplink and a downlink NAS COUNT that the UE and the AMF keep each on its own, each one a NAS sequence number in its 8 least significant bits and a NAS overflow counter in its 16 most significant bits. -/
abbrev twoCountsPerAccess : Rule (Step createsContext) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase twoCountsPerAccessCases
  demands x := x.done = true
  respected := { facts := [], deed := keepsCountPairs, done := true }
  broken := { facts := [], deed := keepsCountPairs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twoCountsPerAccess.watch : Watch twoCountsPerAccess where read := fun es => ueSteps createsContext .whole es ++ networkSteps createsContext .whole es

def countOf32BitsCases : List StepCase :=
  [([], [], [padsCount])]
/-- A NAS COUNT given to a NAS ciphering or integrity algorithm is made 32 bits long by 8 zero bits at its most significant end. -/
abbrev countOf32Bits : Rule (Step feedsCount) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase countOf32BitsCases
  demands x := x.done = true
  respected := { facts := [], deed := padsCount, done := true }
  broken := { facts := [], deed := padsCount, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countOf32Bits.watch : Watch countOf32Bits where read := fun es => ueSteps feedsCount .whole es ++ networkSteps feedsCount .whole es

def ueStoredCountsCases : List StepCase :=
  [([], [], [keepsCountAs uplinkCount nextToUse, keepsCountAs downlinkCount largestChecked])]
/-- The uplink NAS COUNT that the UE stores on the USIM or in the non-volatile memory, or reads from there, is the one for its next message; the downlink one is the largest used in a message that passed the integrity check. -/
abbrev ueStoredCounts : Rule (Step storesCounts) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStoredCountsCases
  demands x := x.done = true
  respected := { facts := [], deed := keepsCountAs uplinkCount nextToUse, done := true }
  broken := { facts := [], deed := keepsCountAs uplinkCount nextToUse, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStoredCounts.watch : Watch ueStoredCounts where read := ueSteps storesCounts

def amfStoredCountsCases : List StepCase :=
  [([], [], [keepsCountAs uplinkCount largestChecked, keepsCountAs downlinkCount nextToUse])]
/-- The uplink NAS COUNT that the AMF stores is the largest used in a message that passed the integrity check; the downlink one is the one for its next message. -/
abbrev amfStoredCounts : Rule (Step storesCounts) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfStoredCountsCases
  demands x := x.done = true
  respected := { facts := [], deed := keepsCountAs uplinkCount largestChecked, done := true }
  broken := { facts := [], deed := keepsCountAs uplinkCount largestChecked, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStoredCounts.watch : Watch amfStoredCounts where read := networkSteps storesCounts

/-! ## The sender -/

def sendsSequenceNumberCases : List StepCase :=
  [([protectedMessage], [], [givesSequenceNumber, feedsStored integrityAlgorithm]),
   ([protectedMessage, toBeCiphered], [], [feedsStored cipheringAlgorithm])]
/-- In a SECURITY PROTECTED 5GS NAS MESSAGE, the sender gives the NAS sequence number of its NAS COUNT, and feeds its stored NAS COUNT, with the BEARER ID, the DIRECTION bit and the key, to the integrity protection algorithm, and, when it ciphers, with the length of the key stream too, to the ciphering algorithm. -/
abbrev sendsSequenceNumber : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.3.1"⟩, ⟨"24.501", "4.4.3.3"⟩, ⟨"24.501", "4.4.3.4"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase sendsSequenceNumberCases
  demands x := x.done = true
  respected := { facts := [(protectedMessage, true)], deed := givesSequenceNumber, done := true }
  broken := { facts := [(protectedMessage, true)], deed := givesSequenceNumber, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsSequenceNumber.watch : Watch sendsSequenceNumber where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

def countsEachSentCases : List StepCase :=
  [([], [initialMessage], [increments sequencePart]),
   ([], [rrcFailed], [increments sequencePart]),
   ([sequenceWraps], [initialMessage], [increments overflowPart]),
   ([sequenceWraps], [rrcFailed], [increments overflowPart])]
/-- After each new or retransmitted SECURITY PROTECTED 5GS NAS MESSAGE, the sender adds one to the NAS sequence number, and one to the NAS overflow counter when this gives zero; not for an initial NAS message after the lower layers told that the RRC connection could not be established. -/
abbrev countsEachSent : Rule (Step sentProtected) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase countsEachSentCases
  demands x := x.done = true
  respected := { facts := [(initialMessage, false)], deed := increments sequencePart, done := true }
  broken := { facts := [(initialMessage, false)], deed := increments sequencePart, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsEachSent.watch : Watch countsEachSent where read := fun es => ueSteps sentProtected .whole es ++ networkSteps sentProtected .whole es

def noCountAfterRrcFailureCases : List StepCase :=
  [([initialMessage, rrcFailed], [], [increments sequencePart, increments overflowPart])]
/-- The NAS COUNT does not increase for an initial NAS message whose RRC connection could not be established. -/
abbrev noCountAfterRrcFailure : Rule (Step sentProtected) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase noCountAfterRrcFailureCases
  demands x := x.done = false
  respected := { facts := [(initialMessage, true), (rrcFailed, true)], deed := increments sequencePart, done := false }
  broken := { facts := [(initialMessage, true), (rrcFailed, true)], deed := increments sequencePart, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCountAfterRrcFailure.watch : Watch noCountAfterRrcFailure where read := fun es => ueSteps sentProtected .whole es ++ networkSteps sentProtected .whole es

def integrityCoversMessageCases : List StepCase :=
  [([protectedMessage], [], [macCovers sequenceAndMessage])]
/-- The integrity protection of a SECURITY PROTECTED 5GS NAS MESSAGE covers its octets 7 to n, the Sequence number IE and the NAS message IE. -/
abbrev integrityCoversMessage : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.3.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase integrityCoversMessageCases
  demands x := x.done = true
  respected := { facts := [(protectedMessage, true)], deed := macCovers sequenceAndMessage, done := true }
  broken := { facts := [(protectedMessage, true)], deed := macCovers sequenceAndMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def integrityCoversMessage.watch : Watch integrityCoversMessage where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

def integrityCoversContainerFromS1Cases : List StepCase :=
  [([], [], [macCovers containerFromOctet7])]
/-- The integrity protection of the S1 mode to N1 mode NAS transparent container covers every octet of its value part from octet 7. -/
abbrev integrityCoversContainerFromS1 : Rule (Step preparesFromS1) where
  sources := [⟨"24.501", "4.4.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase integrityCoversContainerFromS1Cases
  demands x := x.done = true
  respected := { facts := [], deed := macCovers containerFromOctet7, done := true }
  broken := { facts := [], deed := macCovers containerFromOctet7, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def integrityCoversContainerFromS1.watch : Watch integrityCoversContainerFromS1 where read := networkSteps preparesFromS1

def integrityCoversContainerAtHandoverCases : List StepCase :=
  [([derivesNewContext], [], [macCovers containerFromOctet7])]
/-- The same for the Intra N1 mode NAS transparent container of a new context. -/
abbrev integrityCoversContainerAtHandover : Rule (Step handoverAtTarget) where
  sources := [⟨"24.501", "4.4.3.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase integrityCoversContainerAtHandoverCases
  demands x := x.done = true
  respected := { facts := [(derivesNewContext, true)], deed := macCovers containerFromOctet7, done := true }
  broken := { facts := [(derivesNewContext, true)], deed := macCovers containerFromOctet7, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def integrityCoversContainerAtHandover.watch : Watch integrityCoversContainerAtHandover where read := networkSteps handoverAtTarget

def keyStreamOfInitialCases : List StepCase :=
  [([withContainer], [], [keyStreamFor containerValue]),
   ([withSmallData], [withContainer], [keyStreamFor smallDataValue])]
/-- In the protection of an initial NAS message, the key stream is as long as the value part of the NAS message container IE, the whole plain message for REGISTRATION REQUEST, DEREGISTRATION REQUEST or SERVICE REQUEST; for CONTROL PLANE SERVICE REQUEST, as long as the value part of the CIoT small data container IE or of the NAS message container IE, the one that is ciphered. -/
abbrev keyStreamOfInitial : Rule (Step sendsInitialMessage) where
  sources := [⟨"24.501", "4.4.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keyStreamOfInitialCases
  demands x := x.done = true
  respected := { facts := [(withContainer, true)], deed := keyStreamFor containerValue, done := true }
  broken := { facts := [(withContainer, true)], deed := keyStreamFor containerValue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyStreamOfInitial.watch : Watch keyStreamOfInitial where read := ueSteps sendsInitialMessage

def keyStreamOfOthersCases : List StepCase :=
  [([toBeCiphered], [initialMessage], [keyStreamFor fromOctet8])]
/-- For a NAS message to be sent ciphered that is not an initial NAS message, the key stream is as long as the plain 5GS NAS message from octet 8 to the end. -/
abbrev keyStreamOfOthers : Rule (Step sendsNasMessage) where
  sources := [⟨"24.501", "4.4.3.4"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase keyStreamOfOthersCases
  demands x := x.done = true
  respected := { facts := [(toBeCiphered, true), (initialMessage, false)], deed := keyStreamFor fromOctet8, done := true }
  broken := { facts := [(toBeCiphered, true), (initialMessage, false)], deed := keyStreamFor fromOctet8, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyStreamOfOthers.watch : Watch keyStreamOfOthers where read := fun es => ueSteps sendsNasMessage .whole es ++ networkSteps sendsNasMessage .whole es

/-! ## The receiver -/

def replayAsInCases : List StepCase :=
  [([seenAsReplay], [], [handlesAsIn "4.4.3.2"])]
/-- A message that the receiver finds to be a replay is handled as replay protection says. -/
abbrev replayAsIn : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase replayAsInCases
  demands x := x.done = true
  respected := { facts := [(seenAsReplay, true)], deed := handlesAsIn "4.4.3.2", done := true }
  broken := { facts := [(seenAsReplay, true)], deed := handlesAsIn "4.4.3.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replayAsIn.watch : Watch replayAsIn where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

def estimatesFromSequenceCases : List StepCase :=
  [([], [seenAsReplay], [takesReceivedSequence]),
   ([cameCiphered], [seenAsReplay], [usesEstimate decipheringAlgorithm]),
   ([], [seenAsReplay, usesNullIntegrity], [usesEstimate verificationAlgorithm])]
/-- Otherwise the estimated NAS COUNT has the NAS sequence number of the message, and the receiver forms with it and an estimated overflow counter the NAS COUNT for deciphering and, without 5G-IA0, for integrity verification. -/
abbrev estimatesFromSequence : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.3.1"⟩, ⟨"24.501", "4.4.3.3"⟩, ⟨"24.501", "4.4.3.4"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase estimatesFromSequenceCases
  demands x := x.done = true
  respected := { facts := [(seenAsReplay, false)], deed := takesReceivedSequence, done := true }
  broken := { facts := [(seenAsReplay, false)], deed := takesReceivedSequence, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def estimatesFromSequence.watch : Watch estimatesFromSequence where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

def mayEstimateLowerCases : List StepCase :=
  [([surelyNew], [seenAsReplay], [estimatesLower])]
/-- A receiver that can guarantee that the message was not accepted before may choose the overflow counter that makes the estimate lower than the stored NAS COUNT. -/
abbrev mayEstimateLower : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase mayEstimateLowerCases
  demands x := x.done = true
  respected := { facts := [(surelyNew, true), (seenAsReplay, false)], deed := estimatesLower, done := true }
  broken := { facts := [(surelyNew, true), (seenAsReplay, false)], deed := estimatesLower, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayEstimateLower.watch : Watch mayEstimateLower where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

def estimatesHigherOtherwiseCases : List StepCase :=
  [([], [surelyNew, seenAsReplay], [estimatesHigher])]
/-- A receiver that cannot guarantee it chooses the overflow counter that makes the estimate higher than the stored NAS COUNT. -/
abbrev estimatesHigherOtherwise : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase estimatesHigherOtherwiseCases
  demands x := x.done = true
  respected := { facts := [(surelyNew, false), (seenAsReplay, false)], deed := estimatesHigher, done := true }
  broken := { facts := [(surelyNew, false), (seenAsReplay, false)], deed := estimatesHigher, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def estimatesHigherOtherwise.watch : Watch estimatesHigherOtherwise where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

def acceptsCountOnceCases : List StepCase :=
  [([countAccepted], [usesNullIntegrity], [acceptsCount]),
   ([failsIntegrity], [usesNullIntegrity], [acceptsCount])]
/-- Without 5G-IA0, the UE and the AMF accept a NAS COUNT value of a context once at most, and only with a message whose integrity verifies. -/
abbrev acceptsCountOnce : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.3.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase acceptsCountOnceCases
  demands x := x.done = false
  respected := { facts := [(countAccepted, true), (usesNullIntegrity, false)], deed := acceptsCount, done := false }
  broken := { facts := [(countAccepted, true), (usesNullIntegrity, false)], deed := acceptsCount, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsCountOnce.watch : Watch acceptsCountOnce where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

def updatesAfterCheckCases : List StepCase :=
  [([integrityProtected], [usesNullIntegrity, failsIntegrity], [storesEstimate])]
/-- After a successful integrity validation, without 5G-IA0, the receiver stores the estimated NAS COUNT as its own. -/
abbrev updatesAfterCheck : Rule (Step getsNasMessage) where
  sources := [⟨"24.501", "4.4.3.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase updatesAfterCheckCases
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (usesNullIntegrity, false), (failsIntegrity, false)], deed := storesEstimate, done := true }
  broken := { facts := [(integrityProtected, true), (usesNullIntegrity, false), (failsIntegrity, false)], deed := storesEstimate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesAfterCheck.watch : Watch updatesAfterCheck where read := fun es => ueSteps getsNasMessage .whole es ++ networkSteps getsNasMessage .whole es

/-! ## Changes of system and of AMF -/

def mappedCountsZeroCases : List StepCase :=
  [([changeInConnected], [], [zeroesBothCounts])]
/-- When a mapped context is derived and taken into use when a connected phone moves from S1 to N1 mode, the AMF and the UE set both its NAS COUNTs to zero. -/
abbrev mappedCountsZero : Rule (Step derivesMapped) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase mappedCountsZeroCases
  demands x := x.done = true
  respected := { facts := [(changeInConnected, true)], deed := zeroesBothCounts, done := true }
  broken := { facts := [(changeInConnected, true)], deed := zeroesBothCounts, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedCountsZero.watch : Watch mappedCountsZero where read := fun es => ueSteps derivesMapped .whole es ++ networkSteps derivesMapped .whole es

def countsAfterS1ContainerCases : List StepCase :=
  [([], [], [increments downlinkCount])]
/-- When a connected phone moves from S1 to N1 mode, the AMF adds one to the downlink NAS COUNT after creating the S1 mode to N1 mode NAS transparent container. -/
abbrev countsAfterS1Container : Rule (Step preparesFromS1) where
  sources := [⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase countsAfterS1ContainerCases
  demands x := x.done = true
  respected := { facts := [], deed := increments downlinkCount, done := true }
  broken := { facts := [], deed := increments downlinkCount, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsAfterS1Container.watch : Watch countsAfterS1Container where read := networkSteps preparesFromS1

/-! ## Wrap around -/

def authenticatesNearWrapCases : List StepCase :=
  [([], [lowCountNative], [triggersAuthentication])]
/-- With a NAS COUNT close to wrap around and no non-current native context whose NAS COUNTs are low enough, the AMF initiates a new primary authentication and key agreement procedure. -/
abbrev authenticatesNearWrap : Rule (Step countNearWrap) where
  sources := [⟨"24.501", "4.4.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase authenticatesNearWrapCases
  demands x := x.done = true
  respected := { facts := [(lowCountNative, false)], deed := triggersAuthentication, done := true }
  broken := { facts := [(lowCountNative, false)], deed := triggersAuthentication, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticatesNearWrap.watch : Watch authenticatesNearWrap where read := networkSteps countNearWrap

def activatesOrAuthenticatesNearWrapCases : List StepCase :=
  [([lowCountNative], [], [activatesLowOrAuthenticates])]
/-- With such a non-current native context, the AMF activates it or initiates a new primary authentication and key agreement procedure. -/
abbrev activatesOrAuthenticatesNearWrap : Rule (Step countNearWrap) where
  sources := [⟨"24.501", "4.4.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase activatesOrAuthenticatesNearWrapCases
  demands x := x.done = true
  respected := { facts := [(lowCountNative, true)], deed := activatesLowOrAuthenticates, done := true }
  broken := { facts := [(lowCountNative, true)], deed := activatesLowOrAuthenticates, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activatesOrAuthenticatesNearWrap.watch : Watch activatesOrAuthenticatesNearWrap where read := networkSteps countNearWrap

def releasesAtWrapCases : List StepCase :=
  [([], [usesNullIntegrity], [releasesSignalling])]
/-- If a NAS COUNT wraps around before a primary authentication brought a new KAMF, and 5G-IA0 is not in use, the node that needs to send a NAS message releases the NAS signalling connection instead of sending it. -/
abbrev releasesAtWrap : Rule (Step countWrapped) where
  sources := [⟨"24.501", "4.4.3.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase releasesAtWrapCases
  demands x := x.done = true
  respected := { facts := [(usesNullIntegrity, false)], deed := releasesSignalling, done := true }
  broken := { facts := [(usesNullIntegrity, false)], deed := releasesSignalling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAtWrap.watch : Watch releasesAtWrap where read := fun es => ueSteps countWrapped .whole es ++ networkSteps countWrapped .whole es

def doesNotSendAtWrapCases : List StepCase :=
  [([], [usesNullIntegrity], [sendsPending])]
/-- It does not send the message. -/
abbrev doesNotSendAtWrap : Rule (Step countWrapped) where
  sources := [⟨"24.501", "4.4.3.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase doesNotSendAtWrapCases
  demands x := x.done = false
  respected := { facts := [(usesNullIntegrity, false)], deed := sendsPending, done := false }
  broken := { facts := [(usesNullIntegrity, false)], deed := sendsPending, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotSendAtWrap.watch : Watch doesNotSendAtWrap where read := fun es => ueSteps countWrapped .whole es ++ networkSteps countWrapped .whole es

def deletesKsiAtWrapCases : List StepCase :=
  [([], [usesNullIntegrity], [deletes ngKsi])]
/-- Before its next uplink NAS message, the UE deletes the ngKSI of the current context. -/
abbrev deletesKsiAtWrap : Rule (Step countWrapped) where
  sources := [⟨"24.501", "4.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesKsiAtWrapCases
  demands x := x.done = true
  respected := { facts := [(usesNullIntegrity, false)], deed := deletes ngKsi, done := true }
  broken := { facts := [(usesNullIntegrity, false)], deed := deletes ngKsi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesKsiAtWrap.watch : Watch deletesKsiAtWrap where read := ueSteps countWrapped

def wrapsWithNullIntegrityCases : List StepCase :=
  [([usesNullIntegrity], [], [allowsWrap, keepsUsing currentContext])]
/-- With 5G-IA0, the UE and the AMF let the NAS COUNT wrap around and go on with the current context. -/
abbrev wrapsWithNullIntegrity : Rule (Step countWrapped) where
  sources := [⟨"24.501", "4.4.3.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase wrapsWithNullIntegrityCases
  demands x := x.done = true
  respected := { facts := [(usesNullIntegrity, true)], deed := allowsWrap, done := true }
  broken := { facts := [(usesNullIntegrity, true)], deed := allowsWrap, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrapsWithNullIntegrity.watch : Watch wrapsWithNullIntegrity where read := fun es => ueSteps countWrapped .whole es ++ networkSteps countWrapped .whole es

def amfCalmWithNullIntegrityCases : List StepCase :=
  [([usesNullIntegrity], [], [triggersAuthentication, releasesSignalling])]
/-- With 5G-IA0, the wrap around makes the AMF neither initiate a primary authentication nor release the NAS signalling connection. -/
abbrev amfCalmWithNullIntegrity : Rule (Step countWrapped) where
  sources := [⟨"24.501", "4.4.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfCalmWithNullIntegrityCases
  demands x := x.done = false
  respected := { facts := [(usesNullIntegrity, true)], deed := triggersAuthentication, done := false }
  broken := { facts := [(usesNullIntegrity, true)], deed := triggersAuthentication, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfCalmWithNullIntegrity.watch : Watch amfCalmWithNullIntegrity where read := networkSteps countWrapped

def ueCalmWithNullIntegrityCases : List StepCase :=
  [([usesNullIntegrity], [], [releasesConnectionLocally])]
/-- With 5G-IA0, the UE does not release the NAS signalling connection locally. -/
abbrev ueCalmWithNullIntegrity : Rule (Step countWrapped) where
  sources := [⟨"24.501", "4.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueCalmWithNullIntegrityCases
  demands x := x.done = false
  respected := { facts := [(usesNullIntegrity, true)], deed := releasesConnectionLocally, done := false }
  broken := { facts := [(usesNullIntegrity, true)], deed := releasesConnectionLocally, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueCalmWithNullIntegrity.watch : Watch ueCalmWithNullIntegrity where read := ueSteps countWrapped

end FiveG.Nas
