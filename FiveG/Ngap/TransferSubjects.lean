import FiveG.Ngap.ElementScenarios
import FiveG.Ngap.TransferRules

/-! The subject of what the elements of 38.413 9.3.2 to 9.3.6 ask for beyond their tables, with a course of events where all its rules are at work. -/
namespace FiveG.Ngap

def plmnOctets : Ie := raw "PLMN Identity" [2, 248, 89]
/-- A timer of 5 hours, and the index of the 5G-TMSI 305419896. -/
def inactiveAssistance : Ie := group "Core Network Assistance Information for RRC INACTIVE" [group "UE Identity Index Value" [bits "Index Length 10" "1001111000"],
  bits "Periodic Registration Update Timer" "00100101", list "TAI List for RRC Inactive" [[group "TAI" [plmnOctets, num "TAC" 1]]], bits "Extended UE Identity Index Value" "0101011001111000"]
def loggedMdt : Ie := group "Trace Activation" [raw "NG-RAN Trace ID" (List.replicate 8 1), bits "Interfaces to Trace" "10000000", word "Trace Depth" "minimum", num "Trace Collection Entity IP Address" 1,
  group "MDT Configuration" [group "MDT Configuration-NR" [word "MDT Activation" "Logged MDT only", group "PNI-NPN Based MDT" [list "CAG List for MDT" [[plmnOctets, num "CAG ID" 1], [plmnOctets, num "CAG ID" 2]]]]]]
def splitHandover : List Ie := [num "UL NG-U UP TNL Information" 100, word "PDU Session Type" "ipv4",
  list "Additional UL NG-U UP TNL Information" [[num "NG-U UP TNL Information" 101], [num "NG-U UP TNL Information" 102]], list "QoS Flow Setup Request List" [[num "QoS Flow Identifier" 1]]]
def splitAdmitted : List Ie := [num "DL NG-U UP TNL Information" 200, list "QoS Flow Setup Response List" [[num "QoS Flow Identifier" 1]],
  list "Additional DL UP TNL Information for HO List" [[num "Additional DL NG-U UP TNL Information" 201, list "Additional QoS Flow Setup Response List" [[num "QoS Flow Identifier" 1]]],
    [num "Additional DL NG-U UP TNL Information" 202, list "Additional QoS Flow Setup Response List" [[num "QoS Flow Identifier" 1]]]]]

/-- The UE 1 connects to gNB; the AMF gives it a timer of the periodic registration update and a logged MDT configuration, then hands it over to gNB2 with a split PDU session. -/
def codingScenario : List Event := inOrder (
  [fun n => nodeIs n "gNB" "NG-RAN node", fun n => nodeIs n "gNB2" "NG-RAN node", fun n => nodeIs n "AMF1" "AMF"] ++
  [msg "gNB" "AMF1" initialUe [num "RAN UE NGAP ID" 5, raw "NAS-PDU" [1], group "User Location Information" [group "NR user location information" [num "NR CGI" 1, group "TAI" [plmnOctets, num "TAC" 1]]],
    word "RRC Establishment Cause" "mo-Signalling"]] ++
  amf [.hasTmsi 305419896, .amount "Periodic Registration Update Timer" 18000] ++
  [toRan contextSetup.request [num "GUAMI" 3, num "Allowed NSSAI" 1, inactiveAssistance, loggedMdt]] ++
  [msg "AMF1" "gNB2" handoverRequest [num "AMF UE NGAP ID" 70, list handover.list [sessionItem 5 handover.transfer [group setupRequestTransfer splitHandover] [slice1]]]] ++
  inNode "gNB2" 1 [.answersEndpoint 5 201 101, .answersEndpoint 5 202 102] ++
  [msg "gNB2" "AMF1" handoverAcknowledge [num "AMF UE NGAP ID" 70, num "RAN UE NGAP ID" 9, list "PDU Session Resource Admitted List" [sessionItem 5 "Handover Request Acknowledge Transfer" splitAdmitted]]])

def codingSubject : Subject where
  title := "NGAP: codings and limits of the elements of the transport and NAS layers, and of the transfers"
  members := [⟨registrationTimerGivesItsTime.watch⟩, ⟨plmnDigitsAreDecimal.watch⟩, ⟨identityIndexIsTmsiRemainder.watch⟩, ⟨cagListForLoggedMdt.watch⟩, ⟨followsTheOrderOfTheUpf.watch⟩]
  scenario := codingScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
