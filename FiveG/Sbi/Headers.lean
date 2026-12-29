import FiveG.Sbi.Abnf

/-! The headers of the service based interfaces (29.500 5.2.2 and 5.2.3): their names, and the grammar of the value of each custom header, as its clause writes it.
The names are in lower case, as HTTP/2 sends them. The white space that the grammars allow around the value is not part of it. -/
namespace FiveG.Sbi

/-! ## Names (29.500 5.2.2.2, 5.2.3.2.1, 5.2.3.3.1) -/

/-- Table 5.2.2.2-1. -/
def standardRequestHeaders : List String :=
  ["accept", "accept-encoding", "content-length", "content-type", "content-encoding", "user-agent", "cache-control", "if-modified-since", "if-none-match", "if-match", "via", "authorization"]
/-- Table 5.2.2.2-2. -/
def standardResponseHeaders : List String :=
  ["content-length", "content-type", "location", "retry-after", "content-encoding", "cache-control", "age", "last-modified", "etag", "via", "allow", "www-authenticate", "accept-encoding", "server"]
/-- Table 5.2.3.2.1-1. The last one is the beginning of the names of the discovery headers. -/
def mandatoryCustomHeaders : List String :=
  ["3gpp-sbi-message-priority", "3gpp-sbi-callback", "3gpp-sbi-target-apiroot", "3gpp-sbi-scp-apiroot", "3gpp-sbi-routing-binding", "3gpp-sbi-binding", "3gpp-sbi-producer-id", "3gpp-sbi-oci", "3gpp-sbi-lci",
   "3gpp-sbi-client-credentials", "3gpp-sbi-source-nf-client-credentials", "3gpp-sbi-nrf-uri", "3gpp-sbi-target-nf-id", "3gpp-sbi-max-forward-hops", "3gpp-sbi-originating-network-id", "3gpp-sbi-access-scope",
   "3gpp-sbi-access-token", "3gpp-sbi-target-nf-group-id", "3gpp-sbi-nrf-uri-callback", "3gpp-sbi-nf-peer-info", "3gpp-sbi-discovery-"]
/-- Table 5.2.3.3-1. -/
def optionalCustomHeaders : List String :=
  ["3gpp-sbi-sender-timestamp", "3gpp-sbi-max-rsp-time", "3gpp-sbi-correlation-info", "3gpp-sbi-alternate-chf-id", "3gpp-sbi-request-info", "3gpp-sbi-notif-accepted-encoding", "3gpp-sbi-consumer-info",
   "3gpp-sbi-response-info", "3gpp-sbi-selection-info", "3gpp-sbi-interplmn-purpose", "3gpp-sbi-retry-info", "3gpp-sbi-other-access-scopes", "3gpp-sbi-binding-indication-notify-restricted"]

def isDiscovery (name : String) : Bool := startsWith name "3gpp-sbi-discovery-"
def isCustom (name : String) : Bool := startsWith name "3gpp-sbi-"

/-! ## Grammars (29.500 5.2.3.2.2 to 5.2.3.3.15) -/

/-- `; name=token` for one of these names. -/
def parametersNamed (names : Abnf) : Abnf := names ++ "=" ++ token
def bindingLevel : Abnf := "nf-instance" / "nf-set" / "nfservice-instance" / "nfservice-set"
def routingParameter : Abnf := parametersNamed ("nfinst" / "nfset" / "nfservinst" / "nfserviceset" / "servname" / "backupamfinst" / "backupnf")
def bindingParameter : Abnf := routingParameter / parametersNamed "scope"
def groupParameter : Abnf := parametersNamed ("oldgroupid" / "groupid" / "uribase" / "oldnfinst" / "oldservset" / "oldservinst" / "guami")
def callbackUriPrefix : Abnf := "callback-uri-prefix=" ++ quoted pathAbsolute
def quotedDate : Abnf := quoted dateTime
/-- A URI that no quotes surround: a comma or a semicolon ends it. -/
def bareUri : Abnf := some1 fun c => (isPchar c || "/?#[]".toList.contains c) && c != ',' && c != ';'
/-- `; a` with the white space allowed after the semicolon. -/
def andThen (a : Abnf) : Abnf := ";" ++ ows ++ a
def andMaybe (a : Abnf) : Abnf := .opt (andThen a)

def routingBinding : Abnf := "bl=" ++ bindingLevel ++ andThen routingParameter ++ .star (andThen routingParameter) ++ andMaybe callbackUriPrefix
def bindingIndications : Abnf := listOf ("bl=" ++ bindingLevel ++ andThen bindingParameter ++ .star (andThen bindingParameter) ++ andMaybe ("recoverytime=" ++ ows ++ quotedDate) ++ andMaybe ("nr=" ++ bareUri)
  ++ andMaybe ("group=" ++ ("true" / "false")) ++ .star (andThen groupParameter) ++ andMaybe "no-redundancy=true" ++ andMaybe callbackUriPrefix)

def producerId : Abnf := "nfinst=" ++ uuid ++ .opt (ows ++ andThen ("nfservinst=" ++ token)) ++ .opt (ows ++ andThen ("nfset=" ++ token)) ++ .opt (ows ++ andThen ("nfserviceset=" ++ token))

/-- `; name: value` in load and overload control information, where white space has to follow the semicolon. -/
def nextItem (a : Abnf) : Abnf := ";" ++ rws ++ a
/-- `a & b & c`. -/
def joined (a : Abnf) : Abnf := a ++ .star (rws ++ "&" ++ rws ++ a)
def timestampItem : Abnf := "Timestamp:" ++ rws ++ quotedDate
def serviceInstanceScope : Abnf := "NF-Service-Instance:" ++ rws ++ token ++ .opt (nextItem ("NF-Inst:" ++ rws ++ uuid))
def slicesAndDnns : Abnf := nextItem ("S-NSSAI:" ++ rws ++ joined token) ++ nextItem ("DNN:" ++ rws ++ joined token)
def nfScope : Abnf := ("NF-Instance:" ++ rws ++ uuid) / ("NF-Set:" ++ rws ++ token) / serviceInstanceScope / ("NF-Service-Set:" ++ rws ++ token)
def proxyScope : Abnf := ("SCP-FQDN:" ++ rws ++ fqdn) / ("SEPP-FQDN:" ++ rws ++ fqdn)
def ofService : Abnf := .opt (nextItem ("Service-Name:" ++ rws ++ token))
def consumerScope : Abnf := ("NF-Instance:" ++ rws ++ uuid ++ ofService) / ("NF-Set:" ++ rws ++ token ++ ofService) / serviceInstanceScope / ("NF-Service-Set:" ++ rws ++ token) / ("Callback-Uri:" ++ rws ++ joined (quoted uri))
def overloadInfo : Abnf := listOf (timestampItem ++ nextItem ("Period-of-Validity:" ++ rws ++ digits ++ "s") ++ nextItem ("Overload-Reduction-Metric:" ++ rws ++ upTo100 ++ "%")
  ++ nextItem ((nfScope ++ .opt slicesAndDnns) / consumerScope / proxyScope) ++ .opt (nextItem ("Extend-Registration-Timer:" ++ rws ++ ("true" / "false"))))
def loadInfo : Abnf := listOf (timestampItem ++ nextItem ("Load-Metric:" ++ rws ++ upTo100 ++ "%")
  ++ nextItem ((nfScope ++ .opt (slicesAndDnns ++ nextItem ("Relative-Capacity:" ++ rws ++ ("100" / .run 1 (some 2) Char.isDigit) ++ "%"))) / proxyScope))

/-- `*( OWS ";" OWS a )` after a first `a`. -/
def severalOf (a : Abnf) : Abnf := a ++ .star (ows ++ andThen a)
def nrfService : Abnf := "nnrf-disc" / "nnrf-nfm"
def nrfUris : Abnf := severalOf ((("nnrf-disc" / "nnrf-nfm" / "nnrf-oauth2") ++ ":" ++ rws ++ quoted uri) / ("oauth2-requested-services:" ++ rws ++ joined nrfService) / (token ++ ":" ++ rws ++ (quoted uri / joined nrfService)))
def nrfUrisForCallback : Abnf := severalOf (token ++ ":" ++ rws ++ quoted uri)

def networkId : Abnf := exactly 3 Char.isDigit ++ "-" ++ .run 2 (some 3) Char.isDigit ++ .opt ("-" ++ exactly 11 isHex)
  ++ andMaybe ("src:" ++ rws ++ ("SCP" / "SEPP") ++ "-" ++ .run 4 none fun c => isLetter c || c.isDigit || c == '-' || c == '.')
/-- `NQCHAR` of RFC 6749 Appendix A: visible ASCII without the quotation mark and the backslash. -/
def isNqchar (c : Char) : Bool := '!' ≤ c && c ≤ '~' && c != '\x22' && c != '\\'
def scopes : Abnf := some1 isNqchar ++ .star (" " ++ some1 isNqchar)
/-- `credentials` of RFC 9110 11.4. -/
def credentials : Abnf :=
  let argument := token ++ ows ++ "=" ++ ows ++ (token / quoted (.star (.run 1 none (fun c => c != '\x22' && c != '\\') / ("\\" ++ .run 1 (some 1) fun _ => true))))
  token ++ .opt (some1 (· == ' ') ++ ((some1 (fun c => isLetter c || c.isDigit || "-._~+/".toList.contains c) ++ .run 0 none (· == '=')) / .opt (listOf argument)))

def peerTypes : Abnf := "srcinst" / "srcservinst" / "srcscp" / "srcsepp" / "dstinst" / "dstservinst" / "dstscp" / "dstsepp" / "dstfqdn" / "srcfqdn"
def peerInfo : Abnf := let one := parametersNamed peerTypes; one ++ .star (andThen one)

def senderTimestamp : Abnf := dayName ++ ", " ++ date1 ++ " " ++ timeOfDay ++ "." ++ exactly 3 Char.isDigit ++ " GMT"
/-- `ctype "-" cvalue`. The extension token allows every `ctype` that the clause names. -/
def correlationInfo : Abnf := let one := some1 (fun c => isTchar c && c != '-') ++ "-" ++ some1 (fun c => isTchar c || c == '@'); one ++ .star (andThen one)
/-- `#( codings [ weight ] )` of RFC 9110 12.5.3. -/
def acceptedCodings : Abnf := .opt (listOf (token ++ .opt (ows ++ andThen ("q=" ++ (("0" ++ .opt ("." ++ .run 0 (some 3) Char.isDigit)) / ("1" ++ .opt ("." ++ .run 0 (some 3) (· == '0'))))))))
def consumerInfo : Abnf :=
  let major := exactly 1 (fun c => c.isDigit && c != '0') ++ .run 0 none Char.isDigit
  listOf ("service=" ++ some1 (fun c => isLetter c || c.isDigit || c == '-' || c == '_') ++ andThen ("apiversion=(" ++ ows ++ .opt (major ++ .star (rws ++ major) ++ ows) ++ ")")
    ++ andMaybe ("supportedfeatures=" ++ .run 0 none isHex) ++ andMaybe ("acceptencoding=" ++ quoted acceptedCodings) ++ andMaybe callbackUriPrefix
    ++ .opt (andThen ("intraPlmnCallbackRoot=" ++ quoted apiRoot) ++ andThen ("interPlmnCallbackRoot=" ++ quoted apiRoot)) ++ andMaybe "intermediate-nf=true")
def responseInfo : Abnf := let one := token ++ "=" ++ ows ++ token; one ++ .star (andThen one)
def selectionInfo : Abnf :=
  let criterion := parametersNamed ("not-select-nfservinst" / "not-select-nfserviceset" / "not-select-nfinst" / "not-select-nfset")
  listOf (("reselection=" ++ ("true" / "false") ++ .star (andThen criterion)) / (criterion ++ .star (andThen criterion)))
def requestInfo : Abnf := let one := callbackUriPrefix / (token ++ "=" ++ ows ++ token); one ++ .star (andThen one)
def notifyRestricted : Abnf := "true" ++ ows ++ andMaybe ("callback-root=" ++ quoted apiRoot) ++ andMaybe callbackUriPrefix

/-- The grammar of the value of each custom header. The discovery headers have none (5.2.3.2.7). -/
def customHeaderGrammars : List (String × Abnf) := [
  ("3gpp-sbi-message-priority", exactly 1 Char.isDigit / (exactly 1 (fun c => c == '1' || c == '2') ++ exactly 1 Char.isDigit) / ("3" ++ exactly 1 fun c => c == '0' || c == '1')),
  ("3gpp-sbi-callback", some1 (fun c => isLetter c || c.isDigit || c == '-' || c == '_') ++ andMaybe ("apiversion=" ++ .run 0 none Char.isDigit)),
  ("3gpp-sbi-target-apiroot", apiRoot),
  ("3gpp-sbi-routing-binding", routingBinding),
  ("3gpp-sbi-binding", bindingIndications),
  ("3gpp-sbi-producer-id", producerId),
  ("3gpp-sbi-oci", overloadInfo),
  ("3gpp-sbi-lci", loadInfo),
  ("3gpp-sbi-client-credentials", jwt),
  ("3gpp-sbi-nrf-uri", nrfUris),
  ("3gpp-sbi-target-nf-id", "nfinst=" ++ uuid ++ andMaybe ("nfservinst=" ++ token)),
  ("3gpp-sbi-max-forward-hops", (exactly 1 Char.isDigit / (exactly 1 (fun c => c.isDigit && c != '0') ++ exactly 1 Char.isDigit)) ++ andThen "nodetype=scp"),
  ("3gpp-sbi-originating-network-id", networkId),
  ("3gpp-sbi-access-scope", scopes),
  ("3gpp-sbi-access-token", credentials),
  ("3gpp-sbi-target-nf-group-id", "nfgid=" ++ quoted token),
  ("3gpp-sbi-nrf-uri-callback", nrfUrisForCallback),
  ("3gpp-sbi-nf-peer-info", peerInfo),
  ("3gpp-sbi-source-nf-client-credentials", jwt),
  ("3gpp-sbi-scp-apiroot", apiRoot),
  ("3gpp-sbi-sender-timestamp", senderTimestamp),
  ("3gpp-sbi-max-rsp-time", .run 1 (some 5) Char.isDigit),
  ("3gpp-sbi-correlation-info", correlationInfo),
  ("3gpp-sbi-alternate-chf-id", "nfinst=" ++ uuid ++ andThen ("primary" / "secondary")),
  ("3gpp-sbi-notif-accepted-encoding", acceptedCodings),
  ("3gpp-sbi-consumer-info", consumerInfo),
  ("3gpp-sbi-response-info", responseInfo),
  ("3gpp-sbi-selection-info", selectionInfo),
  ("3gpp-sbi-interplmn-purpose", token ++ ":" ++ ows ++ token),
  ("3gpp-sbi-request-info", requestInfo),
  ("3gpp-sbi-retry-info", "no-retries"),
  ("3gpp-sbi-other-access-scopes", scopes),
  ("3gpp-sbi-binding-indication-notify-restricted", notifyRestricted)]
def grammarOf (name : String) : Option Abnf := (customHeaderGrammars.find? (·.1 == name)).map (·.2)

/-- The parameters of each custom header whose value is a `token` or is made of `tchar`. The empty name is the value of a header without parameters. -/
def tokenParameters : List (String × List String) := [
  ("3gpp-sbi-routing-binding", ["nfinst", "nfset", "nfservinst", "nfserviceset", "servname", "backupamfinst", "backupnf"]),
  ("3gpp-sbi-binding", ["nfinst", "nfset", "nfservinst", "nfserviceset", "servname", "scope", "backupamfinst", "backupnf", "oldgroupid", "groupid", "uribase", "oldnfinst", "oldservset", "oldservinst", "guami"]),
  ("3gpp-sbi-producer-id", ["nfservinst", "nfset", "nfserviceset"]),
  ("3gpp-sbi-oci", ["nf-set", "nf-service-instance", "nf-service-set", "service-name", "s-nssai", "dnn"]),
  ("3gpp-sbi-lci", ["nf-set", "nf-service-instance", "nf-service-set", "s-nssai", "dnn"]),
  ("3gpp-sbi-target-nf-id", ["nfservinst"]),
  ("3gpp-sbi-target-nf-group-id", ["nfgid"]),
  ("3gpp-sbi-nf-peer-info", ["srcinst", "srcservinst", "srcscp", "srcsepp", "dstinst", "dstservinst", "dstscp", "dstsepp", "dstfqdn", "srcfqdn"]),
  ("3gpp-sbi-correlation-info", [""]),
  ("3gpp-sbi-response-info", ["request-retransmitted", "nfinst", "nfset", "nfservinst", "nfserviceset", "context-transferred", "no-retry"]),
  ("3gpp-sbi-selection-info", ["not-select-nfservinst", "not-select-nfserviceset", "not-select-nfinst", "not-select-nfset"]),
  ("3gpp-sbi-interplmn-purpose", ["roaming", "inter_plmn_mobility", "sms_interconnect", "roaming_test", "inter_plmn_mobility_test", "sms_interconnect_test", "snpn_interconnect", "snpn_interconnect_test", "disaster_roaming",
    "disaster_roaming_test", "data_analytics_exchange", "data_analytics_exchange_test", "indirect_network_sharing", "subscription_based_routing"]),
  ("3gpp-sbi-request-info", ["retrans", "redirect", "reason", "idempotency-key", "receivedrejectioncause", "nfinst", "nfservinst", "redirection-cause"])]

/-! ## Discovery headers (29.500 5.2.3.2.7, 29.510 Table 6.2.3.2.3.1-1 and A.3) -/

/-- How a discovery parameter is written. `json`: any JSON value, `jsonArray`: a JSON array that is not empty, both for the parameters defined with a `content` block. `list`: values separated by commas. The others are simple types.
From: 29.510 6.2.3.2.3.1, 29.500 5.2.3.2.7 -/
inductive DiscoveryForm where
  | json
  | jsonArray
  | list
  | flag
  | number
  | nfType
  | instance_
  | domain
  | features
  | text
deriving DecidableEq

def discoveryParameters : List (DiscoveryForm × List String) := [
  (.json, ["ipv4-index", "ipv6-index", "tai", "guami", "pgw-ip", "pfd-data", "chf-supported-plmn", "ext-preferred-locality", "complex-query", "atsss-capability", "client-type", "lmf-id", "an-node-type", "rat-
    type", "preferred-tai", "target-snpn", "af-ee-data", "w-agf-info", "tngf-info", "twif-info", "upf-select-epdg-info", "preferred-api-versions", "remote-plmn-id", "remote-snpn-id", "preferred-vendor-
    specific-features", "preferred-vendor-specific-nf-features", "nsacf-capability", "upf-n6-ip", "v2x-capability", "prose-capability", "preferred-analytics-delays", "preferred-features", "remote-plmn-id-
    roaming", "pru-tai", "af-data", "a2x-capability", "support-serving-plmn", "2g3g-location-area", "aiot-device-id", "mac-addr"]),
  (.jsonArray, ["target-plmn-list", "requester-plmn-list", "snssais", "additional-snssais", "requester-snssais", "plmn-specific-snssai-list", "requester-plmn-specific-snssai-list", "requester-snpn-list", "ml-
    analytics-info-list", "mbs-session-id-list", "tai-list", "exclude-nfservinst-list", "lom-tai-list"]),
  (.list, ["preferred-collocated-nf-types", "service-names", "target-nf-instance-id-list", "nsi-list", "group-id-list", "dnai-list", "pdu-session-types", "event-id-list", "nwdaf-event-list", "upf-event-list",
    "required-features", "preferred-nf-instances", "serving-scope", "scp-domain-list", "preferences-precedence", "exclude-nfinst-list", "exclude-nfserviceset-list", "exclude-nfset-list", "n32-purposes",
    "media-capability-list", "dns-sec-protoc", "vendor-ids", "operator-config-capabilities", "preferred-operator-config-capabilities", "upf-packet-inspection-func", "preferred-upf-packet-inspection-func",
    "vfl-caps", "pra-id-list", "aiot-area-ids"]),
  (.flag, ["pgw-ind", "preferred-pgw-ind", "upf-iwk-eps-ind", "upf-ue-ip-addr-ind", "v2x-support-ind", "redundant-gtpu", "redundant-transport", "ipups", "sxa-ind", "data-forwarding", "preferred-full-plmn",
    "vsmf-support-ind", "ismf-support-ind", "prose-support-ind", "analytics-aggregation-ind", "analytics-metadata-prov-ind", "nf-tai-list-ind", "support-onboarding-capability", "uas-nf-functionality-ind",
    "multi-mem-af-sess-qos-ind", "member-ue-sel-assist-ind", "target-nw-resolution", "high-latency-com", "complete-profile", "pru-support-ind", "ml-accuracy-checking-ind", "analytics-accuracy-checking-
    ind", "a2x-support-ind", "ml-model-storage-ind", "data-storage-ind", "data-subscription-relocation-support-ind", "roaming-exchange-ind", "ranging-sl-pos-support-ind", "preferred-up-positioning-ind",
    "complete-search-result", "ursp-delivery-eps-support-ind", "ind-com-with-del-disc", "ind-com-wo-del-disc", "aiml-positioning-ind", "any-ue-ind"]),
  (.number, ["limit", "max-payload-size", "max-payload-size-ext", "home-pub-key-id"]),
  (.nfType, ["target-nf-type", "requester-nf-type", "serving-nf-type"]),
  (.instance_, ["requester-nf-instance-id", "target-nf-instance-id"]),
  (.domain, ["requester-nf-instance-fqdn", "target-nf-fqdn", "pgw", "address-domain", "target-hni"]),
  (.features, ["supported-features", "requester-features"]),
  (.text, ["hnrf-uri", "dnn", "smf-serving-area", "mbsmf-serving-area", "amf-region-id", "amf-set-id", "supi", "ue-ipv4-address", "ip-domain", "ue-ipv6-prefix", "gpsi", "external-group-identity", "internal-
    group-identity", "data-set", "routing-indicator", "preferred-locality", "access-type", "target-nf-set-id", "target-nf-service-set-id", "nef-id", "notification-type", "n1-msg-class", "n2-info-class",
    "preferred-serving-scope", "imsi", "ims-private-identity", "ims-public-identity", "msisdn", "ipv4-addr", "ipv6-prefix", "served-nf-set-id", "realm-id", "storage-id", "nrf-disc-uri", "required-pfcp-
    features", "serving-nf-set-id", "area-session-id", "gmlc-number", "shared-data-id", "nsac-sai", "ims-domain-name"])]

/-- The enumeration NFType. -/
def nfTypes : List String := ["NRF", "UDM", "AMF", "SMF", "AUSF", "NEF", "PCF", "SMSF", "NSSF", "UDR", "LMF", "GMLC", "5G_EIR", "SEPP", "UPF", "N3IWF", "AF", "UDSF", "BSF", "CHF", "NWDAF", "PCSCF", "CBCF", "UCMF", "HSS", "SOR_AF",
  "SPAF", "MME", "SCSAS", "SCEF", "SCP", "NSSAAF", "ICSCF", "SCSCF", "DRA", "IMS_AS", "AANF", "5G_DDNMF", "NSACF", "MFAF", "EASDF", "DCCF", "MB_SMF", "TSCTSF", "ADRF", "GBA_BSF", "CEF", "MB_UPF",
  "NSWOF", "PKMF", "MNPF", "SMS_GMSC", "SMS_IWMSC", "MBSF", "MBSTF", "PANF", "IP_SM_GW", "SMS_ROUTER", "DCSF", "MRF", "MRFP", "MF", "SLPKMF", "RH", "EIF", "AIOTF", "ADM"]
def isNfType (s : String) : Bool := nfTypes.any (sameText s)

/-- The value is written as a parameter of this form is. -/
def DiscoveryForm.accepts (f : DiscoveryForm) (value : String) : Bool := match f with
  | .json => (Json.read (ascii value)).isSome
  | .jsonArray => match Json.read (ascii value) with | some (.array l) => !l.isEmpty | _ => false
  | .list => (Http.pieces ',' value.toList []).all fun p => !(Http.trim p.toList).isEmpty
  | .flag => value == "true" || value == "false"
  | .number => (decimalNumber value.toList).isSome
  | .nfType => isNfType value
  | .instance_ => uuid.accepts value
  | .domain => fqdn.accepts value
  | .features => value.toList.all isHex
  | .text => value != ""

def discoveryForm (parameter : String) : Option DiscoveryForm := (discoveryParameters.find? fun (_, l) => l.contains parameter).map (·.1)

end FiveG.Sbi
