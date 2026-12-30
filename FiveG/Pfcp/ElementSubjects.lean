import FiveG.Pfcp.ElementHandling
import FiveG.Pfcp.RuleScenarios

/-! The rules of 29.244 8.1 and 8.2.1 to 8.2.282 by subject, each with a course of events in which all are at work and none is broken. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- An SMF asks a UPF to change a FAR, to forward and duplicate, with a vendor element and a gate; the UPF announces its features, with PDIU, in an update of the association. -/
def elementsWritten : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "smf" "upf" (sessionMessage .sessionModificationRequest 9 1 [group 10 [ie 108 [0, 0, 0, 1], ie 44 [0x12, 0]], ie 25 [0], ie 32770 [0, 9, 1]]),
  goes "upf" "smf" (nodeMessage .associationUpdateRequest 2 [ie 60 (nodeId 2), ie 43 [0, 2]])])

def elementCoding : Subject where
  title := "How elements are written"
  members := [⟨lengthFollowsTheTypeTable.watch⟩, ⟨vendorElementsNameTheirVendor.watch⟩, ⟨elementsFollowTheirFigure.watch⟩, ⟨spareBitsOfElementsAreZero.watch⟩,
    ⟨valuesAreAsTheTextWants.watch⟩, ⟨valuesShouldBeAsAdvised.watch⟩, ⟨valuesMayBeSo.watch⟩]
  scenario := elementsWritten
  together := Or.inr (by decide +kernel)

/-- The SMF says what its gate meant; the UPF takes a gate kept for later as closed. -/
def elementsUnderstood : List Event := course (pair "smf" "upf" .n4 1 ++ [
  goes "smf" "upf" (sessionMessage .sessionModificationRequest 9 1 [ie 25 [0]]),
  does "smf" (.meant 25 "uplink traffic may be forwarded" true),
  does "smf" (.meant 25 "downlink traffic is to be discarded" false),
  does "upf" (.takesValue 25 "UL Gate" 3 1)])

def elementMeanings : Subject where
  title := "What elements mean"
  members := [⟨elementsMeanWhatTheTextSays.watch⟩, ⟨laterValuesAreTakenAsTheTextSays.watch⟩]
  scenario := elementsUnderstood
  together := Or.inr (by decide +kernel)

/-- What both functions do with elements, as the tables of `ElementHandling.lean` want. -/
def elementsHandled : List Event := course (pair "smf" "upf" .n4 1 ++ [
  does "upf" (.treatsElement .ignoresTheOctets [.unknownOctets] true),
  does "smf" (.treatsElement .takesAsAnError [.nullLength] false),
  does "upf" (.treatsElement .assignsAnFteid [.chooseSet] true),
  does "upf" (.treatsElement .dropsTheBufferedPackets [.drobuSet] true),
  does "smf" (.treatsElement .roundsUpTheBitRate [.convertedFromBps] true),
  does "smf" (.treatsElement .asksBothGtpuFamilies [.peerGaveOneFamily] false),
  does "upf" (.treatsElement (.givesCause 70) [.unknownForwardingPolicy] true),
  does "smf" (.treatsElement .ordersAsTheTables [] true),
  does "smf" (.treatsElement .buffersInTheUp [] true),
  does "smf" (.treatsElement .buffersInTheCp [.cpBufferingWanted] true),
  does "upf" (.treatsElement .usesTheField [.fieldNotFlagged] false),
  does "upf" (.treatsElement .replicatesThePacket [.fromAnExcludedSource] false),
  does "smf" (.treatsElement .carriesAnotherIdentity [.gpsiField] false),
  does "smf" (.treatsElement .fillsTheMncWithOnes [.twoDigitMnc] true),
  does "upf" (.treatsElement .roundsUpTheBitRate [.rateInKbps] true),
  does "upf" (.treatsElement .usesAuthenticatedStamp [.intpSet] true),
  does "smf" (.treatsElement .setsUmn6rs [.uplinkFar] true),
  does "upf" (.treatsElement (.givesCause 80) [.unknownPredefinedRule] true),
  does "upf" (.treatsElement .refersToAPtpPort [.bridgeInfoAsked] true)])

def elementHandling : Subject where
  title := "What nodes do with elements"
  members := [⟨receiversReadElementsAsTold.watch⟩, ⟨upFunctionActsOnElements.watch⟩, ⟨cpFunctionWritesElements.watch⟩, ⟨causesFollowTheirReason.watch⟩,
    ⟨sendersWriteElementsAsTold.watch⟩, ⟨elementsShouldBeHandledAsAdvised.watch⟩, ⟨cpShouldWriteElementsAsAdvised.watch⟩, ⟨upShouldHandleElementsAsAdvised.watch⟩,
    ⟨elementsMayBeHandledSo.watch⟩, ⟨upMayHandleElementsSo.watch⟩, ⟨nodeAndPortNumbersMayBeSo.watch⟩]
  scenario := elementsHandled
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
