import FiveG.Ngap.ElementCases

/-! When an IE of an element of 38.413 9.3.2 to 9.3.6 is there, when its receiver ignores it, and which values are not allowed: the conditions of presence C, and what the semantics descriptions say of presence and of use. The rules `presentOnItsCondition`, `mayBePresent`, `ignoresParts` and `leavesOutUnusedValues` of `ElementConditions.lean` read these cases with those of 9.3.1. -/
namespace FiveG.Ngap

def setupRequestTransfer : String := "PDU Session Resource Setup Request Transfer"
def modifyRequestTransfer : String := "PDU Session Resource Modify Request Transfer"
def dataForwarding : String := "QoS Flow List with Data Forwarding"
def sonConfigurationTransfer : String := "SON Configuration Transfer"
def sonRequest : List String := ["SON Information", "SON Information Request"]
/-- The SON Information asks for the Xn TNL Configuration Info. -/
def asksXnTnl : Given := .valueAt sonRequest ["Xn TNL Configuration Info"]
def overSessionTunnel : Given := .so "the QoS flow is to be forwarded over the PDU session forwarding tunnel"
def overDrbTunnel : Given := .so "the QoS flow is to be forwarded over a DRB forwarding tunnel"
def nonGbrSetUp : Given := .so "at least one Non-GBR QoS flow of the PDU session is being set up"
def inHandoverRequest : Given := .inMessages [handoverRequest]
/-- The two places where the UE RLF Report Container has only the LTE report in this version. -/
def lteOnly : Given := .either (.inIe "Inter-system Failure Indication") (.inIe "Inter-system Mobility Failure for Voice Fallback")

def transferPresenceCases : List PresenceCase := [
  -- 9.3.2.13
  ⟨dataForwarding, [dataForwarding], "Data Forwarding Accepted", overSessionTunnel, .whenever⟩, ⟨dataForwarding, [dataForwarding], "Data Forwarding Accepted", .either overSessionTunnel overDrbTunnel, .onlyIf⟩,
  -- 9.3.3.6, 9.3.3.38, 9.3.3.39, 9.3.3.40, 9.3.3.53
  ⟨sonConfigurationTransfer, [], "Xn TNL Configuration Info", asksXnTnl, .exactly⟩,
  ⟨"HO Report", [], "Re-establishment Cell CGI", .value "Handover Report Type" ["HO to wrong cell"], .exactly⟩, ⟨"HO Report", [], "Target Cell in E-UTRAN", .value "Handover Report Type" ["Inter-system ping-pong"], .exactly⟩,
  ⟨"UE RLF Report Container", [], "NR", .not lteOnly, .onlyIf⟩,
  ⟨"NR NTN TAI Information", [], "UE Location Derived TAC in NR NTN", .so "a TAC derived from the actual location of the UE is available", .onlyIf⟩,
  -- 9.3.4.1, 9.3.4.3
  ⟨setupRequestTransfer, [], "PDU Session Aggregate Maximum Bit Rate", nonGbrSetUp, .whenever⟩,
  ⟨modifyRequestTransfer, [], "UL NG-U UP TNL Modify List", .so "an existing NG-U tunnel of the PDU session is modified", .onlyIf⟩]

/-- The clauses of these cases. -/
def transferPresenceClauses : List String := ["9.3.2.13", "9.3.3.6", "9.3.3.38", "9.3.3.39", "9.3.3.40", "9.3.3.53", "9.3.4.1", "9.3.4.3"]

/-- What the text allows in some case: a Data Forwarding Accepted for a QoS flow forwarded over a DRB forwarding tunnel; a Data Forwarding Not Possible and a Direct Forwarding Path Availability in a HANDOVER REQUEST; the CN Packet Delay Budgets of a GBR QoS flow after a path switch. -/
def transferPermittedParts : List PresenceCase := [
  ⟨dataForwarding, [dataForwarding], "Data Forwarding Accepted", overDrbTunnel, .whenever⟩,
  ⟨setupRequestTransfer, [], "Data Forwarding Not Possible", inHandoverRequest, .whenever⟩, ⟨setupRequestTransfer, [], "Direct Forwarding Path Availability", inHandoverRequest, .whenever⟩,
  ⟨"Path Switch Request Acknowledge Transfer", ["QoS Flow Parameters List"], "CN Packet Delay Budget Downlink", .gbr, .whenever⟩, ⟨"Path Switch Request Acknowledge Transfer", ["QoS Flow Parameters List"], "CN Packet Delay Budget Uplink", .gbr, .whenever⟩]

def transferPermittedClauses : List String := ["9.3.2.13", "9.3.4.1", "9.3.4.9"]

def transferIgnoredCases : List IgnoredCase := [
  -- 9.3.3.6
  ⟨sonConfigurationTransfer, ["Target RAN Node ID SON"], "NR CGI", .within ["SON Information", "SON Information Reply"]⟩, ⟨sonConfigurationTransfer, [], "Requested TNL Information", .both (.within sonRequest) (.not asksXnTnl)⟩,
  -- 9.3.3.39, 9.3.3.59
  ⟨"HO Report", [], "Mobility Information", .always⟩,
  ⟨"Inter-system Resource Status Request", ["Event based reporting"], "Number of Measurement Reporting Levels", .value "Number of Measurement Reporting Levels" ["0"]⟩,
  -- 9.3.4.1, 9.3.4.3, 9.3.4.9
  ⟨setupRequestTransfer, [], "PDU Session Aggregate Maximum Bit Rate", .not nonGbrSetUp⟩, ⟨setupRequestTransfer, [], "Data Forwarding Not Possible", .not inHandoverRequest⟩,
  ⟨setupRequestTransfer, [], "Network Instance", .beside "Common Network Instance"⟩, ⟨modifyRequestTransfer, [], "Network Instance", .beside "Common Network Instance"⟩,
  ⟨"Path Switch Request Acknowledge Transfer", ["QoS Flow Parameters List"], "CN Packet Delay Budget Downlink", .not .gbr⟩, ⟨"Path Switch Request Acknowledge Transfer", ["QoS Flow Parameters List"], "CN Packet Delay Budget Uplink", .not .gbr⟩]

def transferIgnoredClauses : List String := ["9.3.3.6", "9.3.3.39", "9.3.3.59", "9.3.4.1", "9.3.4.3", "9.3.4.9"]

/-- The two values of a Location Area Code that are not allowed: 0000 and FFFE. -/
def transferUnusedValues : List PartValue := [⟨"LAI", ["LAI"], "LAC", .octets [0, 0]⟩, ⟨"LAI", ["LAI"], "LAC", .octets [255, 254]⟩]

end FiveG.Ngap
