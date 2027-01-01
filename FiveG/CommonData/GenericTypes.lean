import FiveG.CommonData.Forms

/-! The structured data types for generic usage (29.571 5.2.4) and for identification (5.3.4): their attributes, when each is there, and what they ask of each other. -/
namespace FiveG.CommonData
open FiveG.Sbi

def tokenRefused : String := "the NRF rejected a request of the SCP for an access token"
def genericTypes : List CommonType := [
  ⟨"ProblemDetails", "5.2.4.1", [free "type" (.such isUriReference) "the kind of problem, as a URI", free "title" words "summary of the kind of problem", free "status" (.whole none none) "HTTP status code of the response",
    free "detail" words "explanation of this occurrence", free "instance" (.such isUriReference) "this occurrence, as a URI",
    { name := "cause", form := words, says := "application error", wanted := [[isAvailable "application error"]] },
    offer "invalidParams" (many "InvalidParam") "what is invalid or missing in the request" [["the request is rejected for invalid or missing parameters"]],
    cond "supportedFeatures" (one "SupportedFeatures") "features of the producer" [["the request is rejected for a query parameter that is not supported", "a feature is defined for the service"]],
    { name := "accessTokenError", form := one "AccessTokenErr", says := "error received from the NRF", wanted := [[tokenRefused]] },
    offer "accessTokenRequest" (one "AccessTokenReq") "request that the SCP sent to the NRF" [[tokenRefused]], offer "nrfId" (one "Fqdn") "name of the NRF that refused" [[tokenRefused]],
    offer "supportedApiVersions" (.listFrom 1 none words) "major versions that producers of the service support" [["the SCP found no producer of the major version asked for", "it knows major versions that producers of the service support"]],
    offer "noProfileMatchInfo" (one "NoProfileMatchInfo") "why no profile matched" [["a discovery by the SCP returned no profile"]]], []⟩,
  ⟨"Link", "5.2.4.2", [need "href" (one "Uri") "URI of the resource"], []⟩,
  ⟨"PatchItem", "5.2.4.3", [need "op" (one "PatchOperation") "operation", need "path" (.such isPointer) "place in the resource", loose "from" (.such isPointer) "place from which the element is moved or copied", loose "value" .anyJson "new value"],
    [.calls "op" ["move", "copy"] ["from"], .calls "op" ["add", "replace", "test"] ["value"]]⟩,
  ⟨"SelfLink", "5.2.4.5", [need "self" (one "Link") "link to the resource"], []⟩,
  ⟨"InvalidParam", "5.2.4.6", [need "param" words "which parameter", free "reason" words "reason for a human reader"], []⟩,
  ⟨"ChangeItem", "5.2.4.8", [need "op" (one "ChangeType") "operation", need "path" (.such isPointer) "place in the resource", loose "from" (.such isPointer) "place from which the element was moved",
    free "origValue" .anyJson "value before the change", loose "newValue" .anyJson "value after the change"],
    [.calls "op" ["MOVE"] ["from"], .calls "op" ["ADD", "REPLACE"] ["newValue"], .shuts "op" ["ADD"] ["origValue"]]⟩,
  ⟨"NotifyItem", "5.2.4.9", [need "resourceId" (one "Uri") "URI of the resource that changed", need "changes" (many "ChangeItem") "changes of the resource"], []⟩,
  ⟨"ComplexQuery", "5.2.4.10", [loose "cnfUnits" (many "CnfUnit") "units joined by AND", loose "dnfUnits" (many "DnfUnit") "units joined by OR"], [.oneOnly ["cnfUnits", "dnfUnits"]]⟩,
  ⟨"Cnf", "5.2.4.11", [need "cnfUnits" (many "CnfUnit") "units joined by AND"], []⟩, ⟨"Dnf", "5.2.4.12", [need "dnfUnits" (many "DnfUnit") "units joined by OR"], []⟩,
  ⟨"CnfUnit", "5.2.4.13", [need "cnfUnit" (many "Atom") "atoms joined by OR"], []⟩, ⟨"DnfUnit", "5.2.4.14", [need "dnfUnit" (many "Atom") "atoms joined by AND"], []⟩,
  ⟨"Atom", "5.2.4.15", [need "attr" words "name of the query parameter", need "value" .anyJson "value of the query parameter", free "negative" .flagValue "whether the condition is negated"], []⟩,
  ⟨"PatchResult", "5.2.4.17", [need "report" (many "ReportItem") "modifications that failed"], []⟩,
  ⟨"ReportItem", "5.2.4.18", [need "path" (.such isPointer) "place to modify", free "reason" words "reason for a human reader"], []⟩,
  ⟨"HalTemplate", "5.2.4.19", [free "title" words "name of the template", need "method" (one "HttpMethod") "method for the link", free "contentType" words "media type of the request", free "properties" (many "Property") "properties for the body of the request"], []⟩,
  ⟨"Property", "5.2.4.20", [need "name" words "name of the property", free "required" .flagValue "whether the property is required", free "regex" words "regular expression for the value", free "value" words "value of the property"], []⟩,
  ⟨"RedirectResponse", "5.2.4.21", [cond "cause" words "cause of the redirection" [["an SCP redirects to another SCP"], ["a SEPP redirects to another SEPP, not over N32"]], free "targetScp" (.such apiRoot.accepts) "API root of the SCP to go to",
    free "targetSepp" (.such apiRoot.accepts) "API root of the SEPP to go to"], []⟩,
  ⟨"TunnelAddress", "5.2.4.22", [loose "ipv4Addr" (one "Ipv4Addr") "IPv4 address", loose "ipv6Addr" (one "Ipv6Addr") "IPv6 address", loose "Ipv6Addr" (one "Ipv6Addr") "IPv6 address, with the name of the table", need "portNumber" (one "Uinteger") "UDP port"],
    [.someOf ["ipv4Addr", "ipv6Addr", "Ipv6Addr"]]⟩,
  ⟨"FqdnPatternMatchingRule", "5.2.4.23", [
    { name := "regex", form := words, says := "pattern as a regular expression", barred := [("string matching conditions can describe the pattern", true)] },
    cond "stringMatchingRule" (one "StringMatchingRule") "pattern as string matching conditions" [["string matching conditions can describe the pattern"]]], [.oneOnly ["regex", "stringMatchingRule"]]⟩,
  ⟨"StringMatchingRule", "5.2.4.24", [need "stringMatchingConditions" (many "StringMatchingCondition") "conditions joined by AND"], []⟩,
  ⟨"StringMatchingCondition", "5.2.4.25", [loose "matchingString" words "string to match with", need "matchingOperator" (one "MatchingOperator") "how to match"],
    [.calls "matchingOperator" ["FULL_MATCH", "STARTS_WITH", "NOT_START_WITH", "ENDS_WITH", "NOT_END_WITH", "CONTAINS", "NOT_CONTAIN"] ["matchingString"]]⟩,
  ⟨"Ipv4AddressRange", "5.2.4.26", [need "start" (one "Ipv4Addr") "first address", need "end" (one "Ipv4Addr") "last address"], []⟩,
  ⟨"Ipv6AddressRange", "5.2.4.27", [need "start" (one "Ipv6Addr") "first address", need "end" (one "Ipv6Addr") "last address"], []⟩,
  ⟨"Ipv6PrefixRange", "5.2.4.28", [need "start" (one "Ipv6Prefix") "first one", need "end" (one "Ipv6Prefix") "last one"], []⟩,
  ⟨"NfSignallingInfo", "5.2.4.29", [need "nfInstanceId" (one "NfInstanceId") "the NF instance", free "nfSigInfoPerWndw" (many "NfSignallingInfoPerTimeWindow") "signalling in each time window", free "nfHeartbeatInfo" (one "NfHeartbeatInfo") "heartbeat of the NF",
    free "unexpStatusInd" .flagValue "whether the NF departs from normal operation"], []⟩,
  ⟨"NfSignallingInfoPerTimeWindow", "5.2.4.30", [need "tw" (one "TimeWindow") "time window of the signalling", need "nfSigInfoPerService" (many "NfSignallingInfoPerService") "signalling of each service instance"], []⟩,
  ⟨"NfSignallingInfoPerService", "5.2.4.31", [need "nfServiceInstanceId" words "the service instance", need "serviceName" (one "ServiceName") "name of its service", free "avgProcTime" (one "Float") "mean time in milliseconds from a request to its response",
    free "numOfReq" (one "Uinteger") "requests received", free "numOfReqUnresp" (one "Uinteger") "requests left without response", free "numOfReqReject" (one "Uinteger") "requests rejected",
    free "numOfRedMessages" (one "Uinteger") "messages received more than once", free "numOfPosteriorReq" (one "Uinteger") "requests that an earlier request caused"], []⟩,
  ⟨"NfHeartbeatInfo", "5.2.4.32", [free "numOfRetrans" (one "Uinteger") "retransmissions", free "hbIntvl" (one "Uinteger") "milliseconds between heartbeats"], []⟩]

def identityTypes : List CommonType := [
  ⟨"Guami", "5.3.4.1", [need "plmnId" (one "PlmnIdNid") "the network", need "amfId" (one "AmfId") "the AMF"], []⟩,
  ⟨"NetworkId", "5.3.4.2", [loose "mcc" (one "Mcc") "country", loose "mnc" (one "Mnc") "network"], [.someOf ["mcc", "mnc"]]⟩]

end FiveG.CommonData
