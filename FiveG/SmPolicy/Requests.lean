import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.CommonData.Readings
import FiveG.SmPolicy.Shared

/-! What the SMF gives in a request on session policies, beyond the tables of the attributes: identities, locations, trace data, charging identities, prefixes (29.512 5.6.2.3, 5.6.2.15, 5.6.2.19, 5.6.2.23, 5.6.2.26). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-- `gpsi` is either an MSISDN or an external identifier, each with its prefix. -/
abbrev gpsiIsExternalIdOrMsisdn : Rule (CommonValue "gpsi is external id or msisdn") where
  sources := [⟨"29.512", "5.6.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyContextData" && x.value.has "gpsi"
  demands x := (after "msisdn-" (x.text "gpsi")).isSome || (after "extid-" (x.text "gpsi")).isSome
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"gpsi\":\"msisdn-491701234567\"}" }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"gpsi\":\"imsi-262010000000001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpsiIsExternalIdOrMsisdn.watch : Watch gpsiIsExternalIdOrMsisdn where read := valuesInMessages policyBook "gpsi is external id or msisdn"

/-- What an SMF does not do with these attributes: one identity for two overlapping IPv4 address domains; in one deployment, a DNN with the Operator Identifier at one time and without it at another, which would spoil the comparison of DNNs. -/
def requestLimits : List CommonDuty := [
  ⟨"gives the same ipDomain for two address domains", [["the address domains overlap"]]⟩, ⟨"writes a DNN now with and now without the Operator Identifier", [["it is in one deployment"]]⟩]

/-- The SMF gives overlapping IPv4 address domains different values of `ipDomain`. In one deployment, a DNN is always written in the same way: always in full, or always with the Network Identifier only (`requestLimits`). -/
abbrev domainsAndDnnsStayDistinct : Rule (PolicyDeed "domains and dnns stay distinct") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue requestLimits
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "gives the same ipDomain for two address domains", told := [("the address domains overlap", true)], done := false }
  broken := { nfType := "SMF", deed := "writes a DNN now with and now without the Operator Identifier", told := [("it is in one deployment", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def domainsAndDnnsStayDistinct.watch : Watch domainsAndDnnsStayDistinct where read := policyDeeds "domains and dnns stay distinct"

/-- What the SMF may choose by itself. -/
def requestFreedoms : List CommonDuty := [
  ⟨"gives supi a value of its own choice", [["the session is an emergency session", "the SMF has no SUPI"], ["the session is an emergency session", "the SUPI is not authenticated"]]⟩,
  ⟨"gives ipDomain a value of its own choice", [[]]⟩, ⟨"gives the Operator Identifier in the DNN", [["its local configuration asks for the Operator Identifier"]]⟩]

/-- The SMF may choose the value of `ipDomain` by itself, and that of `supi` for an emergency session whose SUPI it does not have or that is not authenticated. By its local configuration, it may give the Operator Identifier in the DNN (`requestFreedoms`). -/
abbrev smfMayChooseTheseValues : Rule (PolicyDeed "smf may choose these values") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue requestFreedoms
  demands x := x.done
  respected := { nfType := "SMF", deed := "gives supi a value of its own choice", told := [("the session is an emergency session", true), ("the SMF has no SUPI", true)], done := true }
  broken := { nfType := "SMF", deed := "gives the Operator Identifier in the DNN", told := [("its local configuration asks for the Operator Identifier", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayChooseTheseValues.watch : Watch smfMayChooseTheseValues where read := policyDeeds "smf may choose these values"

/-- What the PCF does not do with the DNN. -/
def dnnLimits : List CommonDuty := [
  ⟨"changes the DNN that the SMF gave before it uses it", [[]]⟩]

/-- The PCF uses the DNN just as the SMF gave it, for instance when it asks the UDR: it does not change it first. -/
abbrev pcfUsesTheDnnAsReceived : Rule (PolicyDeed "pcf uses the dnn as received") where
  sources := [⟨"29.512", "5.6.2.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue dnnLimits
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "changes the DNN that the SMF gave before it uses it", done := false }
  broken := { nfType := "PCF", deed := "changes the DNN that the SMF gave before it uses it", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfUsesTheDnnAsReceived.watch : Watch pcfUsesTheDnnAsReceived where read := policyDeeds "pcf uses the dnn as received"

/-- The locations in 3GPP access of a UserLocation. -/
def locations3gpp : List String := ["eutraLocation", "nrLocation", "utraLocation", "geraLocation"]
/-- The types with `userLocationInfo`. -/
def typesWithLocation : List String := ["SmPolicyContextData", "SmPolicyUpdateContextData", "SmPolicyDeleteData", "UeCampingRep"]
def has3gppLocation (j : Json) : Bool := (j.values "userLocationInfo").any (hasOneOf · locations3gpp)
def hasOtherLocation (j : Json) : Bool := (j.values "userLocationInfo").any (·.has "n3gaLocation")

/-- An SMF that knows where the UE is in 3GPP access and in non-3GPP access may give both in `userLocationInfo`. -/
abbrev bothLocationsMayBeGiven : Rule (CommonValue "both locations may be given") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.15"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.26"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := typesWithLocation.contains x.type && x.holds ["the SMF knows the location of the UE in both accesses"]
  demands x := has3gppLocation x.value && hasOtherLocation x.value
  respected := { type := "SmPolicyDeleteData", value := readJson "{\"userLocationInfo\":{\"nrLocation\":{},\"n3gaLocation\":{}}}", told := [("the SMF knows the location of the UE in both accesses", true)] }
  broken := { type := "SmPolicyDeleteData", value := readJson "{\"userLocationInfo\":{\"nrLocation\":{}}}", told := [("the SMF knows the location of the UE in both accesses", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothLocationsMayBeGiven.watch : Watch bothLocationsMayBeGiven where read := valuesInMessages policyBook "both locations may be given"

/-- `userLocationInfoTime` is only there when `userLocationInfo` has the location of the UE in 3GPP access, whose age it tells. -/
abbrev locationTimeIsOf3gppAccess : Rule (CommonValue "location time is of 3 gpp access") where
  sources := [⟨"29.512", "5.6.2.15"⟩, ⟨"29.512", "5.6.2.19"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SmPolicyDeleteData", "SmPolicyUpdateContextData"].contains x.type && x.value.has "userLocationInfoTime"
  demands x := has3gppLocation x.value
  respected := { type := "SmPolicyDeleteData", value := readJson "{\"userLocationInfo\":{\"nrLocation\":{}},\"userLocationInfoTime\":\"2027-01-01T10:00:00Z\"}" }
  broken := { type := "SmPolicyDeleteData", value := readJson "{\"userLocationInfo\":{\"n3gaLocation\":{}},\"userLocationInfoTime\":\"2027-01-01T10:00:00Z\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationTimeIsOf3gppAccess.watch : Watch locationTimeIsOf3gppAccess where read := valuesInMessages policyBook "location time is of 3 gpp access"

/-- What becomes of the trace, with whether `traceReq` is then null. -/
def traceChanges : List (String × Bool) := [("the trace is activated", false), ("the trace is modified", false), ("the trace is deactivated", true)]

/-- To deactivate a trace, `traceReq` is null; to activate or modify one, it has the trace data. For a modification these are complete: they replace all the former ones. -/
abbrev traceRequestFitsTheChange : Rule (CommonValue "trace request fits the change") where
  sources := [⟨"29.512", "5.6.2.19"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && traceChanges.any fun (c, _) => x.holds [c]
  demands x := traceChanges.all fun (c, n) => !x.holds [c] || (x.value.values "traceReq").any fun v => (v matches .null) == n && (c != "the trace is modified" || !x.told.contains ("it replaces all the former trace data", false))
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"traceReq\":null}", told := [("the trace is deactivated", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"traceReq\":{\"traceRef\":\"26201-0A0B0C\"}}", told := [("the trace is deactivated", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def traceRequestFitsTheChange.watch : Watch traceRequestFitsTheChange where read := valuesInMessages policyBook "trace request fits the change"

/-- Each entry of `repPraInfos`, with which the SMF reports a change of presence, has `presenceState` and no `additionalPraId`. -/
abbrev reportedAreasHaveTheirState : Rule (CommonValue "reported areas have their state") where
  sources := [⟨"29.512", "5.6.2.19"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && x.value.has "repPraInfos"
  demands x := (x.value.values "repPraInfos").all fun m => (membersOf m).all fun k => hasAlong [k, "presenceState"] m && !hasAlong [k, "additionalPraId"] m
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPraInfos\":{\"p1\":{\"praId\":\"p1\",\"presenceState\":\"IN_AREA\"}}}" }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPraInfos\":{\"p1\":{\"praId\":\"p1\"}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportedAreasHaveTheirState.watch : Watch reportedAreasHaveTheirState where read := valuesInMessages policyBook "reported areas have their state"

/-- `uePolFailReport` is not expected in the request that creates a policy association: nothing was delivered to the UE yet. -/
abbrev failureReportIsNotForACreation : Rule (CommonValue "failure report is not for a creation") where
  sources := [⟨"29.512", "5.6.2.3"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.type == "SmPolicyContextData" && x.holds [inCreation]
  demands x := x.value.has "uePolFailReport" == false
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"uePolFailReport\":\"CN_ERROR\"}", told := [(inCreation, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureReportIsNotForACreation.watch : Watch failureReportIsNotForACreation where read := valuesInMessages policyBook "failure report is not for a creation"

/-- Outside the interworking with EPS, an access network charging identity belongs to the whole session: `sessionChScope` is true. False, which an absent attribute also says, is only for the interworking with EPS. -/
abbrev sessionChargingIdNeedsNoEps : Rule (CommonValue "session charging id needs no eps") where
  sources := [⟨"29.512", "5.6.2.23"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "AccNetChId" && x.told.contains (withEpc, false)
  demands x := x.text "sessionChScope" == "true"
  respected := { type := "AccNetChId", value := readJson "{\"accNetChaIdValue\":7,\"sessionChScope\":true}", told := [(withEpc, false)] }
  broken := { type := "AccNetChId", value := readJson "{\"accNetChaIdValue\":7}", told := [(withEpc, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionChargingIdNeedsNoEps.watch : Watch sessionChargingIdNeedsNoEps where read := valuesInMessages policyBook "session charging id needs no eps"

/-- The attributes for further IPv6 prefixes, allocated and released, by the feature that brings them. -/
def furtherPrefixes : List (String × List String) := [("MultiIpv6AddrPrefix", ["addIpv6AddrPrefixes", "addRelIpv6AddrPrefixes"]), ("UnlimitedMultiIpv6Prefix", ["multiIpv6Prefixes", "multiRelIpv6Prefixes"])]

/-- With WWC, a residential gateway may have several IPv6 prefixes shorter than /64, or several full addresses with a prefix of /128. The SMF may report the additional ones with the attributes of MultiIpv6AddrPrefix or of UnlimitedMultiIpv6Prefix, whichever is in use (`furtherPrefixes`). -/
abbrev furtherPrefixesMayBeReported : Rule (CommonValue "further prefixes may be reported") where
  sources := [⟨"29.512", "5.6.2.19"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && x.holds ["the RG has an additional IPv6 prefix, or lost one", feature "WWC"] && furtherPrefixes.any fun (f, _) => x.holds [feature f]
  demands x := furtherPrefixes.any fun (f, l) => x.holds [feature f] && hasOneOf x.value l
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"addIpv6AddrPrefixes\":\"2001:db8:0:2::/63\"}", told := [("the RG has an additional IPv6 prefix, or lost one", true), (feature "WWC", true), (feature "MultiIpv6AddrPrefix", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("the RG has an additional IPv6 prefix, or lost one", true), (feature "WWC", true), (feature "MultiIpv6AddrPrefix", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def furtherPrefixesMayBeReported.watch : Watch furtherPrefixesMayBeReported where read := valuesInMessages policyBook "further prefixes may be reported"

/-- The identity of the TSC user plane node may be the unique MAC address of the TSN bridge, for a TSN network of IEEE, or another unique identity that the 5GS assigned, as for a DetNet router. -/
abbrev bridgeIdMayBeAnyIdentity : Rule (CommonValue "bridge id may be any identity") where
  sources := [⟨"29.512", "5.6.2.41"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "TsnBridgeInfo" && x.value.has "bridgeId" && !(x.knows "where bridgeId comes from").isEmpty
  demands x := (x.knows "where bridgeId comes from").any ["the MAC address of the TSN bridge", "an identity that the 5GS assigned"].contains
  respected := { type := "TsnBridgeInfo", value := readJson "{\"bridgeId\":7}", known := [("where bridgeId comes from", "an identity that the 5GS assigned")] }
  broken := { type := "TsnBridgeInfo", value := readJson "{\"bridgeId\":7}", known := [("where bridgeId comes from", "the number of the port")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bridgeIdMayBeAnyIdentity.watch : Watch bridgeIdMayBeAnyIdentity where read := valuesInMessages policyBook "bridge id may be any identity"

end FiveG.SmPolicy
