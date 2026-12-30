import FiveG.Nas.Elements.Handling
import FiveG.Nas.Story

/-! The rules of 24.501 9.11.4 by subject, each with a course of events in which all are at work and none is broken. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- A PDU SESSION ESTABLISHMENT REQUEST of a UE with N3 data transfer and standalone NR: full rate for integrity protection, IPv4, SSC mode 1, reflective QoS, 17 packet filters,
an IP header compression configuration with an additional context, a DN-specific identity, the MAC address and a port management container of a DS-TT,
a request to join a multicast MBS session by its TMGI, a PDU session pair ID, and a URSP rule enforcement report. -/
def smRequestWritten : Message := [0x2e, 5, 1, 0xc1, 0xff, 0xff, 0x91, 0xa1, 0x28, 1, 0x01, 0x55, 0x02, 0x20, 0x39, 3, 0x61, 0x40, 0x62, 0x66, 5, 0x01, 0x00, 0x0f, 0x01, 0xaa,
  0x6e, 6, 2, 0, 0, 0, 0, 1, 0x74, 0, 5, 1, 0, 0, 0, 0, 0x70, 0x00, 8, 0x05, 6, 1, 2, 3, 4, 5, 6, 0x34, 1, 6, 0x36, 2, 1, 7]
/-- A PDU SESSION MODIFICATION REQUEST where the UE asks for a new QoS rule with a bidirectional packet filter: a remote IPv4 address and one RTP entry with an SSRC and a payload type. -/
def smModificationWritten : Message := [0x2e, 5, 2, 0xc9, 0x7a, 0, 26, 1, 0, 23, 0x21, 0x30, 18, 0x10, 10, 0, 0, 1, 255, 255, 255, 255, 0x91, 1, 6, 3, 0, 0, 0, 1, 96, 10, 0x01]
/-- A PDU SESSION ESTABLISHMENT ACCEPT: IPv4 and SSC mode 1, a default QoS rule that matches all, a session AMBR, an IPv4 address, a mapped EPS bearer with an APN-AMBR, a QoS flow
with 5QI 9, control plane only, an accepted MBS join, an N3QAI with an ARP, a protocol description of RTP with one payload type,
a serving PLMN rate control, an empty ATSSS container and ECN marking for L4S for the QoS rule 1. -/
def smAcceptWritten : Message := [0x2e, 5, 1, 0xc2, 0x11, 0x00, 9, 1, 0, 6, 0x31, 0x31, 1, 1, 0xff, 0x01, 6, 6, 0, 10, 6, 0, 10,
  0x29, 5, 0x01, 10, 0, 0, 2, 0x75, 0, 8, 0x50, 0, 5, 0x51, 4, 2, 1, 1, 0x79, 0, 6, 0x01, 0x20, 0x41, 1, 1, 9, 0x18, 2, 0, 10, 0x77, 0, 0, 0xc1,
  0x71, 0, 9, 0x02, 0x00, 6, 1, 2, 3, 4, 5, 6, 0x70, 0, 6, 1, 1, 1, 14, 1, 5, 0x73, 0, 9, 0, 7, 1, 0x21, 0, 3, 1, 1, 96, 0x38, 1, 1]

/-- A UE and an SMF that write these three messages, in UL and DL NAS TRANSPORT. -/
def smElementsWritten : List Event :=
  story 1000 "UE1" (know [isUe, hasN3AndStandaloneNr] ++ [(.deed, sends .gpp (ulTransport smRequestWritten)), (.deed, sends .gpp (ulTransport smModificationWritten))] ++ ends)
  ++ story 2000 "SMF1" (know [isNetwork] ++ [(.deed, sends .gpp (dlTransport smAcceptWritten))] ++ ends)

def smElementCoding : Subject where
  title := "NAS: how 5GSM information elements are written"
  members := [⟨smElementsFollowTheirFigure.watch⟩, ⟨smElementLengthsAreInRange.watch⟩, ⟨smSpareBitsAreZero.watch⟩, ⟨smSingleValuesAsDemanded.watch⟩, ⟨smFlowValuesAsDemanded.watch⟩,
    ⟨smRuleValuesAsDemanded.watch⟩, ⟨smFilterValuesAsDemanded.watch⟩, ⟨smOtherValuesAsDemanded.watch⟩, ⟨smValuesMayBeSo.watch⟩]
  scenario := smElementsWritten
  together := Or.inr (by decide +kernel)

/-- The UE says what its 5GSM capability meant; the SMF takes an unused SSC mode 5 as SSC mode 2. -/
def smElementsUnderstood : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, sends .gpp (ulTransport [0x2e, 5, 1, 0xc1, 0xff, 0xff, 0x28, 1, 0x01])), (.deed, meansBySm "9.11.4.1" "the UE supports reflective QoS"),
    (.omission, meansBySm "9.11.4.1" "the UE supports multi-homed IPv6 PDU sessions")] ++ ends)
  ++ story 2000 "SMF1" (know [isNetwork] ++ [(.deed, takesSmValue "9.11.4.16" "SSC mode value" 5 2)] ++ ends)

def smElementMeanings : Subject where
  title := "NAS: what 5GSM information elements mean"
  members := [⟨smElementsMeanWhatTheTextSays.watch⟩, ⟨smUnusedValuesAreTakenAsTold.watch⟩]
  scenario := smElementsUnderstood
  together := Or.inr (by decide +kernel)

/-- What a UE and an SMF do with elements, as the tables of `Handling.lean` want. -/
def smElementsHandled : List Event :=
  story 1000 "UE1" (know [isUe] ++ [(.deed, treatsSmElement "ignores IPAT" "IPAE 0"), (.omission, treatsSmElement "uses the MCC and MNC of the key domain ID in another context" ""),
    (.deed, treatsSmElement "discards the parameter" "parameter identifier not supported")] ++ ends)
  ++ story 2000 "SMF1" (know [isNetwork] ++ [(.deed, treatsSmElement "considers the 5QI unsupported" "5QI not defined in this release")] ++ ends)

def smElementHandling : Subject where
  title := "NAS: what nodes do with 5GSM information elements"
  members := [⟨smUeTreatsElementsAsTold.watch⟩, ⟨smUeShouldKeepKeyDomainApart.watch⟩, ⟨smNetworkTreatsElementsAsTold.watch⟩, ⟨smNodesTreatElementsAsTold.watch⟩]
  scenario := smElementsHandled
  together := Or.inr (by decide +kernel)

end FiveG.Nas
