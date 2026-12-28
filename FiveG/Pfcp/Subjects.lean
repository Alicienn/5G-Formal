import FiveG.Pfcp.Seid

/-! The rules of the PFCP header that hold together, each group with one course of events. Two groups, because a receiver only shows that it ignores
a spare bit when a sender breaks the rule to set it to 0, and only sees another version when a sender breaks the rule to use version 1. -/
namespace FiveG.Pfcp

/-- One information element. -/
def element (type : UInt8) (content : List UInt8) : List UInt8 := [0, type, 0, content.length.toUInt8] ++ content
def nodeIdElement : List UInt8 := element 60 [0, 10, 0, 0, 1]
def fseidElement (seid : UInt8) : List UInt8 := element 57 [2, 0, 0, 0, 0, 0, 0, 0, seid, 10, 0, 0, 1]
def shortSeid (seid : UInt8) : Option (List UInt8) := some [0, 0, 0, 0, 0, 0, 0, seid]
def send (n : Nat) (src dst : String) (m : Message) : Event := .packet ⟨n, n, "pfcp", src, dst, m.octets, none⟩

/-- An association; a session opened with a message priority; two modifications bundled in one packet, with their responses; a report to another SMF. -/
def sendingScenario : List Event :=
  [send 1 "smf" "upf" (compose 0x20 5 none [0, 0, 1] 0 (nodeIdElement ++ element 96 [1, 2, 3, 4])),
   send 2 "upf" "smf" (compose 0x20 6 none [0, 0, 1] 0 (nodeIdElement ++ element 19 [1] ++ element 96 [1, 2, 3, 5])),
   .inside 3 3 "smf" "first octet" [1, 0, 1, 1],
   .inside 4 4 "smf" "message priority" [2],
   .inside 4 4 "smf" "session header" [1, 0, 1, 2],
   send 5 "smf" "upf" (compose 0x23 50 (shortSeid 0) [0, 0, 2] 0x20 (nodeIdElement ++ fseidElement 7)),
   send 6 "upf" "smf" (compose 0x21 51 (shortSeid 7) [0, 0, 2] 0 (nodeIdElement ++ element 19 [1] ++ fseidElement 9)),
   .packet ⟨7, 7, "pfcp", "smf", "upf", (compose 0x25 52 (shortSeid 9) [0, 0, 3] 0).octets ++ (compose 0x21 52 (shortSeid 9) [0, 0, 4] 0).octets, none⟩,
   send 8 "upf" "smf" (compose 0x21 53 (shortSeid 7) [0, 0, 3] 0 (element 19 [1])),
   send 9 "upf" "smf" (compose 0x21 53 (shortSeid 7) [0, 0, 4] 0 (element 19 [1])),
   send 10 "upf" "smf2" (compose 0x21 56 (shortSeid 0) [0, 0, 1] 0 (element 39 [1] ++ fseidElement 7))]

/-- What the sender of a PFCP message writes in the header. -/
def writingTheHeader : Subject where
  title := "Writing the PFCP header"
  members := [⟨headerLengthMultipleOf4.watch⟩, ⟨headerLayout.watch⟩, ⟨seidAsFlagged.watch⟩, ⟨firstOctetEncoding.watch⟩,
    ⟨spareBitsSentAsZero.watch⟩, ⟨nodeHeaderFields.watch⟩, ⟨nodeHeaderFlags.watch⟩, ⟨nodeSpareSentAsZero.watch⟩, ⟨sessionHeaderFields.watch⟩, ⟨sessionHeaderSFlag.watch⟩,
    ⟨sessionSpareSentAsZero.watch⟩, ⟨sessionTypeAndLengthOctets.watch⟩, ⟨sessionFirstOctet.watch⟩, ⟨sessionPriorityBits.watch⟩, ⟨sFlagUnlessNodeRelated.watch⟩, ⟨priorityEncoding.watch⟩, ⟨priorityRange.watch⟩, ⟨followOn.watch⟩,
    ⟨versionIsOne.watch⟩, ⟨messageTypeFromTable.watch⟩, ⟨messageLength.watch⟩, ⟨sequenceNumberOctets.watch⟩, ⟨seidUnambiguous.watch⟩, ⟨seidProvidedByPeer.watch⟩,
    ⟨seidZeroWhenNotAvailable.watch⟩, ⟨seidZeroInEstablishment.watch⟩, ⟨seidZeroTowardsAnotherSmf.watch⟩]
  scenario := sendingScenario
  together := Or.inr (by decide +kernel)

/-- Heartbeats with and without spare bits; requests for a session that does not exist, with and without spare bits; two messages of another version, answered with
other sequence numbers; an establishment without its rules, refused after a look-up by one node and without it by another. -/
def receivingScenario : List Event :=
  [send 1 "smf" "upf" (compose 0x20 5 none [0, 0, 1] 0 (nodeIdElement ++ element 96 [1, 2, 3, 4])),
   send 2 "upf" "smf" (compose 0x20 6 none [0, 0, 1] 0 (nodeIdElement ++ element 19 [1] ++ element 96 [1, 2, 3, 5])),
   send 3 "smf" "upf" (compose 0x20 1 none [0, 0, 2] 0),
   send 4 "upf" "smf" (compose 0x20 2 none [0, 0, 2] 0),
   send 5 "smf" "upf" (compose 0x38 1 none [0, 0, 3] 0),
   send 6 "upf" "smf" (compose 0x20 2 none [0, 0, 3] 0),
   send 7 "smf" "upf" (compose 0x21 54 (shortSeid 9) [0, 0, 4] 0),
   send 8 "upf" "smf" (compose 0x21 55 (shortSeid 0) [0, 0, 4] 0 (element 19 [65])),
   send 9 "smf" "upf" (compose 0x21 54 (shortSeid 9) [0, 0, 5] 0x0f),
   send 10 "upf" "smf" (compose 0x21 55 (shortSeid 0) [0, 0, 5] 0 (element 19 [65])),
   send 11 "smf" "upf" (compose 0x40 1 none [0, 0, 6] 0),
   send 12 "upf" "smf" (compose 0x20 11 none [7, 7, 7] 0),
   .inside 13 13 "smf" "reaction" [1],
   send 14 "smf" "upf" (compose 0x40 1 none [0, 0, 7] 0),
   send 15 "upf" "smf" (compose 0x20 11 none [8, 8, 8] 0),
   .inside 16 16 "smf" "reaction" [1],
   send 17 "smf" "upf" (compose 0x21 50 (shortSeid 0) [0, 0, 8] 0 (nodeIdElement ++ fseidElement 7)),
   send 18 "upf" "smf" (compose 0x21 51 (shortSeid 7) [0, 0, 8] 0 (element 19 [66])),
   send 19 "smf" "upf2" (compose 0x21 50 (shortSeid 0) [0, 0, 9] 0 (nodeIdElement ++ fseidElement 8)),
   send 20 "upf2" "smf" (compose 0x21 51 (shortSeid 0) [0, 0, 9] 0 (element 19 [66]))]

/-- What a node does with a header it receives, and the header and cause of its answer. -/
def readingTheHeader : Subject where
  title := "Reading the PFCP header, and answering"
  members := [⟨spareBitsIgnored.watch⟩, ⟨nodeSpareIgnored.watch⟩, ⟨sessionSpareIgnored.watch⟩, ⟨versionNotSupportedAnyNumber.watch⟩, ⟨versionNotSupportedNumberIgnored.watch⟩,
    ⟨unknownSessionAnswer.watch⟩, ⟨protocolErrorRejected.watch⟩, ⟨protocolErrorLookUp.watch⟩, ⟨protocolErrorNoLookUp.watch⟩, ⟨noLookUpCause.watch⟩]
  scenario := receivingScenario
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
