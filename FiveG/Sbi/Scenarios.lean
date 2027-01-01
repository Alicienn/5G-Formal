import FiveG.Sbi.Encoding

/-! One course of events for each subject of 29.500 5.2, where all its rules are at work. -/
namespace FiveG.Sbi
open FiveG.Gtpu (say story)

/-! ## Nodes and usual headers -/

def itsAmf : SbiAct := .configured { anAmf with detectsDuplicates := true }
def itsUdm : SbiAct := .configured { aUdm with detectsDuplicates := true }
/-- What an NF puts in every request, and in every response. -/
def usual (n : SbiNode) (peers : String) : List (String × String) := [("user-agent", n.nfType), ("3gpp-sbi-nf-peer-info", "srcinst=" ++ n.instanceId ++ peers)]
def usualBack (n : SbiNode) (peers : String) : List (String × String) := [("3gpp-sbi-nf-peer-info", "srcinst=" ++ n.instanceId ++ peers)]
def toScp : String := "; dstscp=SCP-scp1.example.com"
def viaScp : String × String := ("via", "2.0 SCP-scp1.example.com")
def aPatch (headers : List (String × String) := []) : Http.Request := { aGet (("content-type", "application/merge-patch+json") :: headers) with method := "PATCH", body := ascii "{}" }

/-! ## Headers -/

/-- An AMF subscribes at a UDM through an SCP that selects it, and is notified; it is refused once; it reads through a proxy that has the answer in its cache; an SCP asks an NRF; a SEPP sends a request on. -/
def headerScenario : List Event :=
  let amfInfo : List (String × String) := [("authorization", "Bearer abc"), ("3gpp-sbi-message-priority", "5"), ("3gpp-sbi-target-apiroot", "https://udm1.example.com"), ("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-discovery-requester-nf-type", "AMF"),
    ("3gpp-sbi-max-rsp-time", "10000"), ("3gpp-sbi-sender-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT"), ("3gpp-sbi-correlation-info", "imsi-345012123123123; extid-a%2Fb@example.com"), ("3gpp-sbi-binding", "bl=nf-instance; nfinst=" ++ instanceA)]
  let amfFacts : List SbiFact := [.communication .delegated, .selectionAtScp, .known "access token" "abc", .known "message priority" "5", .known "target apiRoot" "https://udm1.example.com", .known "milliseconds that the client waits" "10000",
    .known "time of generation" "Sun, 04 Aug 2019 08:49:37.845 GMT", .known "bound NF instance" instanceA, .factor "target-nf-type" "UDM", .createsSubscription, .givesCallback "https://amf1.example.com/notify/7"]
  let notification : List (String × String) := [("3gpp-sbi-callback", "Nudm_SDM_Notification; apiversion=2")]
  [say 1 0 "AMF" itsAmf, say 2 0 "SCP" (SbiAct.configured anScp), say 3 0 "UDM" itsUdm, say 4 0 "SEPP" (SbiAct.configured aSepp), say 5 0 "Proxy" (SbiAct.configured aProxy),
   asks 11 11 "AMF" "SCP" 1 (aPost (("3gpp-sbi-request-info", "idempotency-key=k1") :: usual anAmf toScp ++ amfInfo)) amfFacts,
   asks 12 12 "SCP" "UDM" 2 (aPost (("3gpp-sbi-request-info", "idempotency-key=k1") :: viaScp :: usual anAmf ("; srcscp=SCP-scp1.example.com; dstinst=" ++ instanceB) ++ [("authorization", "Bearer abc"), ("3gpp-sbi-message-priority", "5")])) [.selected, .known "message priority" "5"] (some 1),
   answers 13 13 "UDM" "SCP" 2 (aResponse 201 (usualBack aUdm toScp ++ [("location", "https://udm1.example.com/s/1"), ("cache-control", "no-store")]) "{}") [],
   answers 14 14 "SCP" "AMF" 1 (aResponse 201 (viaScp :: usualBack aUdm "; srcscp=SCP-scp1.example.com" ++ [("location", "https://udm1.example.com/s/1")]) "{}") [.selected] (some 2),
   asks 21 21 "UDM" "SCP" 3 (aPost (("3gpp-sbi-request-info", "idempotency-key=k2") :: usual aUdm toScp ++ notification)) [.communication .indirect, .selectionAtScp, .callback "Nudm_SDM_Notification" 2, .eventNotification, .forSubscription 1],
   asks 22 22 "SCP" "AMF" 4 (aPost (("3gpp-sbi-request-info", "idempotency-key=k2") :: viaScp :: usual aUdm "; srcscp=SCP-scp1.example.com" ++ notification)) [] (some 3),
   answers 23 23 "AMF" "SCP" 4 (aResponse 404 (usualBack anAmf toScp ++ [("server", "AMF-" ++ instanceA)])),
   answers 24 24 "SCP" "UDM" 3 (aResponse 404 (viaScp :: usualBack anAmf "; srcscp=SCP-scp1.example.com" ++ [("server", "AMF-" ++ instanceA)])) [] (some 4),
   asks 31 31 "UDM" "AMF" 5 (aPost (("3gpp-sbi-request-info", "idempotency-key=k3") :: usual aUdm "" ++ notification)) [.communication .direct, .callback "Nudm_SDM_Notification" 2, .eventNotification],
   answers 32 32 "AMF" "UDM" 5 (aResponse 204 (usualBack anAmf "")),
   asks 41 41 "AMF" "Proxy" 6 (aGet (usual anAmf "" ++ [("if-none-match", "\"1\"")])),
   asks 42 42 "Proxy" "UDM" 7 (aGet (("via", "2.0 proxy.example.com") :: usual anAmf "")) [] (some 6),
   answers 43 43 "UDM" "Proxy" 7 (aResponse 401 (usualBack aUdm "" ++ [("server", "UDM-" ++ instanceB), ("www-authenticate", "Bearer")])),
   answers 44 44 "Proxy" "AMF" 6 (aResponse 200 (("via", "2.0 proxy.example.com") :: ("age", "7") :: usualBack aUdm "") "{}") [.fromCache] (some 7),
   asks 51 51 "SCP" "NRF" 8 (aGet [("user-agent", "SCP-1"), ("3gpp-sbi-nf-peer-info", "srcscp=SCP-scp1.example.com")]),
   asks 61 61 "AMF" "SEPP" 9 (aGet (usual anAmf "; dstsepp=SEPP-sepp1.example.com" ++ [("3gpp-sbi-originating-network-id", "123-45"), ("3gpp-sbi-interplmn-purpose", "ROAMING: usecaseA")])) [.known "target network" "999-01", .known "purpose between PLMNs" "ROAMING"],
   asks 62 62 "SEPP" "SEPP 2" 10 (aGet (("via", "2.0 SEPP-sepp1.example.com") :: usual anAmf "; srcsepp=SEPP-sepp1.example.com" ++ [("3gpp-sbi-originating-network-id", "123-45"), ("3gpp-sbi-interplmn-purpose", "ROAMING: usecaseA")])) [.known "source network" "123-45"] (some 9),
   say 71 71 "3GPP" (SbiAct.configured {}), say 72 72 "3GPP" (SbiAct.defines "Sbi-Oci-Header" "3gpp-Sbi-Oci")]

/-! ## Bindings -/

/-- An AMF gives a Binding Indication with its callback URI; a UDM answers with one that is exclusive; later indications replace it for several contexts; the notifications of a restricted subscription have none. -/
def bindingScenario : List Event :=
  let given := "bl=nf-set; nfset=set1.amfset; scope=callback; scope=other-service; servname=namf-comm; servname=namf-evts; nr=https://amf1.example.com/notify/7; callback-uri-prefix=\"/notify\""
  let group := "bl=nf-instance; nfinst=" ++ instanceB ++ "; nfset=set1.udmset; group=true; oldgroupid=g1; groupid=" ++ instanceA ++ "; uribase=https%3A%2F%2Fudm1.example.com%2Fs; uribase=https%3A%2F%2Fudm1.example.com%2Ft"
  let exclusive := "bl=nfservice-instance; nfservinst=xyz; nfserviceset=setxyz; backupnf=" ++ instanceA ++ "; no-redundancy=true"
  let backup := "bl=nf-instance; nfinst=" ++ instanceA ++ "; backupamfinst=" ++ instanceB
  let peers := "; dstinst="
  let nrf := "nnrf-disc: \"https://nrf1.example.com/nnrf-disc/v1\""
  let restricted := [("3gpp-sbi-binding-indication-notify-restricted", "true;callback-uri-prefix=\"/notify\""), ("3gpp-sbi-nrf-uri-callback", nrf)]
  [say 1 0 "AMF" itsAmf, say 2 0 "UDM" itsUdm, say 3 0 "SCP" (SbiAct.configured { anScp with judged := false }),
   say 4 1 "AMF" (SbiAct.allocatesGroup "g1"), say 5 2 "UDM" (SbiAct.allocatesGroup instanceA),
   asks 11 11 "AMF" "UDM" 1 (aPost (("3gpp-sbi-request-info", "idempotency-key=k1") :: ("3gpp-sbi-binding", given) :: usual anAmf (peers ++ instanceB) ++ restricted)) [.communication .direct, .createsSubscription, .intermediate, .givesCallback "https://amf1.example.com/notify/7", .givesCallback "https://amf1.example.com/other",
     .known "correlation ID" "7", .known "bound NF set" "set1.amfset"],
   say 12 12 "AMF" (SbiAct.callbackPrefix 1 true), say 13 13 "UDM" (SbiAct.understands 1 "bound service" ["namf-comm", "namf-evts"]),
   answers 14 14 "UDM" "AMF" 1 (aResponse 201 (("3gpp-sbi-binding", exclusive) :: usualBack aUdm (peers ++ instanceA)) "{}") [.receiverKnowsNoRedundancy true, .known "bound NF service set" "setxyz"],
   say 15 15 "AMF" (SbiAct.reselects 1 instanceA [] true),
   asks 21 21 "AMF" "UDM" 2 (aGet (("3gpp-sbi-binding", "bl=nf-instance; nfinst=" ++ instanceA) :: usual anAmf (peers ++ instanceB))) [.exclusive],
   answers 22 22 "UDM" "AMF" 2 (aResponse 200 (("3gpp-sbi-binding", group) :: usualBack aUdm (peers ++ instanceA)) "{}") [.updatesSeveral],
   say 23 23 "AMF" (SbiAct.rebinds 2 { uri := "https://udm1.example.com/s/1" } true),
   say 24 24 "UDM" (SbiAct.understands 2 "binding scope" ["callback"]),
   asks 31 31 "UDM" "SCP" 3 (aPost (("3gpp-sbi-request-info", "idempotency-key=k2; callback-uri-prefix=\"/notify\"") :: ("3gpp-sbi-routing-binding", backup ++ "; servname=namf-comm") :: ("3gpp-sbi-callback", "Nudm_SDM_Notification") :: ("3gpp-sbi-nrf-uri", nrf) :: usual aUdm toScp))
     [.communication .delegated, .selectionAtScp, .callback "Nudm_SDM_Notification" 1, .forSubscription 1, .updatedBinding]]

/-! ## Load, overload, networks and peers -/

/-- An SMF tells its load and that it is overloaded; an AMF asks an NRF by its FQDN; requests go through an SCP and a SEPP that does not know their network for certain; another SEPP refuses a request. -/
def loadScenario : List Event :=
  let smf : SbiNode := { nfType := "SMF", instanceId := instanceB, fqdn := "smf1.example.com", network := "123-45" }
  let nrf : SbiNode := { nfType := "NRF", instanceId := instanceB, fqdn := "nrf1.example.com", network := "123-45" }
  let sepp2 : SbiNode := { kind := .sepp, fqdn := "sepp2.example.org", network := "999-01", represents := ["999-01"] }
  let slice := "%7B%22sst%22%3A%201%2C%20%22sd%22%3A%20%22A08923%22%7D"
  let oci := "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Period-of-Validity: 75s; Overload-Reduction-Metric: 50%; NF-Service-Instance: xyz; NF-Inst: " ++ instanceB ++ "; S-NSSAI: " ++ slice ++ "; DNN: internet; Extend-Registration-Timer: true"
  let lci := "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Load-Metric: 25%; NF-Instance: " ++ instanceB ++ "; S-NSSAI: " ++ slice ++ "; DNN: internet; Relative-Capacity: 50%"
  let peers := "; srcservinst=abc; dstinst=" ++ instanceB
  [say 1 0 "AMF" itsAmf, say 2 0 "SMF" (SbiAct.configured smf), say 3 0 "NRF" (SbiAct.configured nrf), say 4 0 "SCP" (SbiAct.configured anScp), say 5 0 "SEPP" (SbiAct.configured aSepp), say 6 0 "SEPP 2" (SbiAct.configured sepp2),
   asks 11 11 "AMF" "SMF" 1 (aGet (usual anAmf peers)) [.communication .direct, .known "destination NF instance" instanceB],
   answers 12 1000 "SMF" "AMF" 1 (aResponse 200 (("3gpp-sbi-oci", oci) :: ("3gpp-sbi-lci", lci) :: usualBack smf "") "{}") [.overloaded, .known "overload reduction" "50%"],
   say 13 75001000 "AMF" (SbiAct.does 1 .enforcesOverload true), say 14 75001000 "AMF" (SbiAct.does 1 .ignoresTimerExtension true),
   asks 21 80000000 "AMF" "SMF" 2 (aGet (usual anAmf peers)) [.communication .direct],
   answers 22 80000001 "SMF" "AMF" 2 (aResponse 200 (("3gpp-sbi-lci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Load-Metric: 25%; NF-Service-Instance: xyz; NF-Inst: " ++ instanceB) :: usualBack smf "") "{}"),
   asks 25 80000002 "AMF" "Old SMF" 3 (aGet (usual anAmf "")), answers 26 80000003 "Old SMF" "AMF" 3 (aResponse 200 [("3gpp-sbi-lci", "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Load-Metric: 25%; NF-Service-Instance: xyz")] "{}"),
   say 27 80000004 "AMF" (SbiAct.assumesInstance 3 instanceB instanceB),
   asks 31 80000011 "AMF" "NRF" 4 (aGet (usual anAmf "; dstfqdn=nrf1.example.com")) [.communication .direct, .known "destination FQDN" "nrf1.example.com"],
   answers 32 80000012 "NRF" "AMF" 4 (aResponse 200 (usualBack nrf "; srcfqdn=nrf1.example.com") "{}"),
   asks 41 80000021 "AMF" "SCP" 5 (aGet (usual anAmf toScp)) [.communication .indirect],
   asks 42 80000022 "SCP" "SEPP" 6 (aGet (viaScp :: usual anAmf "; srcscp=SCP-scp1.example.com; dstsepp=SEPP-sepp1.example.com")) [] (some 5),
   asks 43 80000023 "SEPP" "SEPP 2" 7 (aGet (("via", "2.0 SCP-scp1.example.com, 2.0 SEPP-sepp1.example.com") :: ("3gpp-sbi-originating-network-id", "888-01; src: SEPP-sepp1.example.com") :: usual anAmf "; srcsepp=SEPP-sepp1.example.com; dstsepp=SEPP-sepp2.example.org"))
     [.known "source network" "888-01", .networkFromConfiguration] (some 6),
   say 44 80000024 "SEPP 2" (SbiAct.does 7 .verifiesNetwork true),
   answers 45 80000025 "SEPP 2" "SEPP" 7 (aResponse 403 [("server", "SEPP-sepp2.example.org"), ("3gpp-sbi-nf-peer-info", "srcsepp=SEPP-sepp2.example.org; dstsepp=SEPP-sepp1.example.com")] "{\"cause\":\"ORIGINATING_NETWORK_ID_MISMATCH\"}") [.known "network of the sending SEPP" "123-45"]]

/-! ## Information for the SCP and the server -/

/-- An AMF gives an SCP all that it needs to select another UDM than the failed one, and to authorize the request; the SCP fails and says what it tried; a SEPP looks at the purpose of a request. -/
def informationScenario : List Event :=
  let headers := usual anAmf toScp ++ [
    ("3gpp-sbi-client-credentials", anAssertion), ("3gpp-sbi-access-scope", "nudm-uecm nudm-uecm:amf-registration:write"), ("3gpp-sbi-other-access-scopes", "nudm-sdm nudm-sdm:am-data:read"),
    ("3gpp-sbi-nrf-uri", "nnrf-disc: \"https://nrf1.example.com/nnrf-disc/v1\"; nnrf-oauth2: \"https://nrf1.example.com/oauth2\"; oauth2-requested-services: nnrf-disc"),
    ("3gpp-sbi-nrf-uri-callback", "nnrf-disc: \"https://nrf1.example.com/nnrf-disc/v1\"; nnrf-nfm: \"https://nrf1.example.com/nnrf-nfm/v1\""),
    ("3gpp-sbi-consumer-info", "service=nudm-sdm; apiversion=(1 2); supportedfeatures=1"),
    ("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-discovery-requester-nf-type", "AMF"), ("3gpp-sbi-routing-binding", "bl=nf-set; nfset=set1.udmset"),
    ("3gpp-sbi-selection-info", "reselection=true; not-select-nfservinst=xyz; not-select-nfinst=" ++ instanceB ++ ", reselection=true; not-select-nfset=set2.udmset"),
    ("3gpp-sbi-request-info", "retrans=true; redirect=true; reason=temporary-rejection-cause; receivedrejectioncause=INSUFFICIENT_RESOURCES; nfinst=" ++ instanceB ++ "; idempotency-key=" ++ instanceB)]
  let facts : List SbiFact := [.communication .delegated, .selectionAtScp, .factor "target-nf-type" "UDM", .excludes "nfservinst" "xyz", .excludes "nfset" "set2.udmset", .known "issue of the assertion" "1700000000", .known "expiration of the assertion" "1700000600",
    .known "audience of the assertion" "UDM", .known "audience of the assertion" "NRF", .known "service of the request" "nudm-uecm", .known "scope of the resource" "nudm-uecm:amf-registration:write", .known "retransmission" "true", .known "redirected to an alternative NF" "true",
    .known "reason to send again" "temporary-rejection-cause"]
  [say 1 0 "AMF" itsAmf, say 2 0 "SCP" (SbiAct.configured anScp), say 3 0 "UDM" itsUdm, say 4 0 "SEPP" (SbiAct.configured aSepp),
   asks 11 11 "AMF" "SCP" 1 (aPost headers) facts,
   say 12 12 "SCP" (SbiAct.requestsToken 1 "https://nrf1.example.com/oauth2"),
   say 13 13 "SCP" (SbiAct.selects 1 ⟨{ nfInstance := instanceB, serviceInstance := "abc" }, true, ["3gpp-sbi-selection-info", "3gpp-sbi-routing-binding", "3gpp-sbi-discovery-target-nf-type", "3gpp-sbi-discovery-requester-nf-type"], true⟩),
   answers 14 14 "SCP" "AMF" 1 (aResponse 504 [("server", "SCP-scp1.example.com"), ("3gpp-sbi-nf-peer-info", "srcscp=SCP-scp1.example.com"), ("3gpp-sbi-response-info", "request-retransmitted=true; nfinst=" ++ instanceB)] "{\"cause\":\"TARGET_NF_NOT_REACHABLE\"}") [.known "SCP tried other servers" "true"],
   asks 21 21 "AMF" "UDM" 2 (aPost (usual anAmf "" ++ [("3gpp-sbi-request-info", "idempotency-key=k2")])),
   say 22 22 "UDM" (SbiAct.does 2 .usesRequestInfo true),
   asks 31 31 "AMF" "SEPP" 3 (aGet (usual anAmf "; dstsepp=SEPP-sepp1.example.com" ++ [("3gpp-sbi-originating-network-id", "123-45"), ("3gpp-sbi-interplmn-purpose", "ROAMING: usecaseA")])) [.known "target network" "999-01"],
   say 32 32 "SEPP" (SbiAct.does 3 .evaluatesPurpose true)]

/-! ## Status codes -/

/-- A UDM and an AMF say what they support; the UDM rejects requests of the AMF for one reason after the other, and an SCP and a SEPP do too; the AMF handles what it receives. -/
def statusScenario : List Event :=
  let use (code : Nat) (method : String) : StatusUse := { code := code, method := method }
  let ask (n e : Nat) (method server peers : String) (facts : List SbiFact := []) : Event := asks n n "AMF" server e
    { (if method == "GET" then aGet (usual anAmf peers) else aPost (("3gpp-sbi-request-info", "idempotency-key=k" ++ toString e) :: usual anAmf peers)) with method := method } (.known "target instance" ("instance " ++ toString e) :: facts)
  let refuse (n e status : Nat) (cause more : String) (headers : List (String × String) := []) (facts : List SbiFact := []) : Event :=
    answers n n "UDM" "AMF" e (aResponse status (headers ++ ("server", "UDM-" ++ instanceB) :: usualBack aUdm "") (if cause == "" then "" else "{\"cause\":\"" ++ cause ++ "\"" ++ more ++ "}")) facts
  let relay (n e status : Nat) (node peers cause : String) (headers : List (String × String) := []) (facts : List SbiFact := []) : Event :=
    answers n n node "AMF" e (aResponse status (headers ++ [("server", peers), ("3gpp-sbi-nf-peer-info", (if node == "SCP" then "srcscp=" else "srcsepp=") ++ peers)]) (if cause == "" then "" else "{\"cause\":\"" ++ cause ++ "\"}")) facts
  let scpName := "SCP-scp1.example.com"
  [say 1 0 "AMF" itsAmf, say 2 0 "UDM" itsUdm, say 3 0 "SCP" (SbiAct.configured anScp), say 4 0 "SEPP" (SbiAct.configured aSepp)]
  ++ story 10 "UDM" ([.processesHeader "3gpp-sbi-oci" true, .processesHeader "3gpp-sbi-retry-info" true, .cacheDirective "no-store", .processesStatus (use 404 "GET"), .processesDetails (use 404 "GET"), .generatesStatus (use 404 "GET"), .sendsNewOptional].map (SbiAct.can · true))
  ++ story 20 "SCP" ([.forwardsStatus 409, .generatesStatus (use 504 "GET")].map (SbiAct.can · true))
  ++ [ask 31 1 "PATCH" "UDM" "", say 32 32 "UDM" (SbiAct.finds 1 (.unsupportedPatch ["application/json-patch+json"])), refuse 33 1 415 "" "" [("accept-patch", "application/json-patch+json")],
   ask 34 2 "POST" "UDM" "", say 35 35 "UDM" (SbiAct.finds 2 .notCompliant), say 36 36 "UDM" (SbiAct.finds 2 (.failure "MANDATORY_IE_MISSING" ["/a"])), refuse 37 2 400 "MANDATORY_IE_MISSING" ",\"invalidParams\":[{\"param\":\"/a\"}]",
   ask 38 3 "PUT" "UDM" "", say 39 39 "UDM" (SbiAct.finds 3 (.unsupportedQuery ["x"] false)), refuse 40 3 400 "INVALID_QUERY_PARAM" ",\"invalidParams\":[{\"param\":\"query: x\"}],\"supportedFeatures\":\"1F\"" [] [.known "supported features" "1F"],
   ask 41 4 "GET" "UDM" "", say 42 42 "UDM" (SbiAct.finds 4 .wrongFixedPath), refuse 43 4 404 "" "",
   ask 44 5 "PATCH" "UDM" "", say 45 45 "UDM" (SbiAct.finds 5 (.patchHasUnknown false)), say 46 46 "UDM" (SbiAct.finds 5 (.bothPatchDocuments "application/json-patch+json")), say 47 47 "UDM" (SbiAct.finds 5 .unknownElements),
   say 48 48 "UDM" (SbiAct.does 5 .modifiesKnown true), say 49 49 "UDM" (SbiAct.does 5 .skipsUnknown true), say 50 50 "UDM" (SbiAct.does 5 .ignoresPatch true), say 51 51 "UDM" (SbiAct.does 5 .processesRest true), say 52 52 "UDM" (SbiAct.does 5 .discardsUnknown true),
   answers 53 53 "UDM" "AMF" 5 (aResponse 200 (usualBack aUdm "") "{\"report\":[]}"),
   say 54 54 "AMF" (SbiAct.finds 5 .notCompliant), say 55 55 "AMF" (SbiAct.does 5 .stopsWithError true),
   ask 61 6 "POST" "SCP" toScp, say 62 62 "SCP" (SbiAct.finds 6 .tooLarge), relay 63 6 413 "SCP" scpName "",
   ask 64 7 "POST" "SCP" toScp, say 65 65 "SCP" (SbiAct.finds 7 .loop), relay 66 7 400 "SCP" scpName "MSG_LOOP_DETECTED",
   ask 67 8 "POST" "SCP" toScp, say 68 68 "SCP" (SbiAct.finds 8 .excessiveTraffic), relay 69 8 429 "SCP" scpName "NF_CONGESTION_RISK",
   ask 70 9 "POST" "SEPP" "; dstsepp=SEPP-sepp1.example.com", relay 71 9 307 "SEPP" "SEPP-sepp1.example.com" "SEPP_REDIRECTION" [("location", "https://sepp2.example.com")] [.redirectsTo .sepp],
   ask 72 10 "POST" "SCP" toScp, relay 73 10 503 "SCP" scpName "NF_CONGESTION" [("retry-after", "10")],
   ask 81 11 "GET" "Other UDM" "" [.known "content needed" "true"], answers 82 82 "Other UDM" "AMF" 11 (aResponse 206 [] "{}"), say 83 83 "AMF" (SbiAct.treatsAs 11 200 false),
   ask 84 12 "GET" "Other UDM" "", answers 85 85 "Other UDM" "AMF" 12 (aResponse 418), say 86 86 "AMF" (SbiAct.treatsAs 12 400 false),
   ask 87 13 "GET" "Other UDM" "" [.known "content needed" "true"], answers 88 88 "Other UDM" "AMF" 13 (aResponse 200 [] "{}"), say 89 89 "AMF" (SbiAct.does 13 .parsesContent true),
   asks 91 91 "UDM" "AMF" 14 (aPost (("3gpp-sbi-request-info", "idempotency-key=n1") :: ("3gpp-sbi-callback", "Nudm_SDM_Notification") :: usual aUdm "")) [.communication .direct, .callback "Nudm_SDM_Notification" 1],
   answers 92 92 "AMF" "UDM" 14 (aResponse 500 (("server", "AMF-" ++ instanceA) :: usualBack anAmf "") "{\"cause\":\"NF_FAILOVER\"}"),
   say 93 93 "UDM" (SbiAct.identifiesPeer 14 "amf1.example.com"), say 94 94 "UDM" (SbiAct.does 14 .selectsAlternative true),
   asks 95 95 "UDM" "Other AMF" 15 { aPost (("3gpp-sbi-request-info", "idempotency-key=n1") :: ("3gpp-sbi-callback", "Nudm_SDM_Notification") :: usual aUdm "") with headers := ("host", "amf2.example.com") :: ("content-type", "application/json") :: ("3gpp-sbi-request-info", "idempotency-key=n1") :: ("3gpp-sbi-callback", "Nudm_SDM_Notification") :: usual aUdm "" }
     [.communication .direct, .callback "Nudm_SDM_Notification" 1, .retryOf 14, .toAlternative]]

/-! ## Connections and retries -/

/-- An AMF and a UDM open, test and close connections; the AMF retries a request that was not processed, at an alternative server, with the same key; the UDM recognizes it. -/
def connectionScenario : List Event :=
  let peer := "udm1.example.com:443"
  let post := { aPost with headers := ("host", "udm1.example.com") :: ("content-type", "application/json") :: usual anAmf "" ++ [("3gpp-sbi-request-info", "idempotency-key=k1"), ("if-match", "\"1\"")] }
  [say 1 0 "AMF" itsAmf, say 2 0 "UDM" itsUdm, say 3 0 "SCP" (SbiAct.configured anScp)]
  ++ story 11 "AMF" ([.can (.connectionsToPeer 2) true, .can .serverPush true, .connects 1 peer "2", .connects 2 peer "2", .streamsExhausted 1, .connects 3 peer "2", .pushDisabled 3, .sendsPing 3, .receivesPing 2, .acknowledgesPing 2, .shutsDownGracefully 1 0, .closes 1 0, .limitsRetries (some 3), .serversOverloaded true, .ranks 0 5] : List SbiAct)
  ++ story 31 "UDM" ([.connects 1 "amf1.example.com:443" "2", .pushes 1, .connectionFails 1 true] : List SbiAct)
  ++ [say 41 60000018 "AMF" (SbiAct.sendsPing 3),
   asks 51 60000051 "AMF" "UDM" 1 post [.communication .direct], say 52 60000052 "AMF" (SbiAct.notProcessed 1),
   answers 53 60000053 "UDM" "AMF" 1 (aResponse 503 (usualBack aUdm "" ++ [("server", "UDM-" ++ instanceB), ("3gpp-sbi-response-info", "no-retry=false; context-transferred=true")]) "{\"cause\":\"NF_CONGESTION\"}"),
   asks 54 60000054 "AMF" "UDM 2" 2 post [.communication .direct, .retryOf 1, .toAlternative, .firstServerOverloaded true], say 55 60000055 "AMF" (SbiAct.does 2 .reconcilesState true),
   asks 61 60000061 "AMF" "UDM" 3 (aGet (usual anAmf "")) [.communication .direct, .sameContextAs 1], asks 62 60000062 "AMF" "UDM" 4 (aGet (usual anAmf "")) [.communication .direct, .retryOf 3],
   say 63 60000063 "UDM" (SbiAct.finds 1 .duplicate), say 64 60000064 "UDM" (SbiAct.does 1 .answersFromState true),
   asks 71 60000071 "AMF" "SCP" 5 (aPost (usual anAmf toScp ++ [("3gpp-sbi-request-info", "idempotency-key=k5"), ("3gpp-sbi-retry-info", "no-retries")])) [.communication .indirect],
   asks 72 60000072 "SCP" "UDM" 6 (aPost (viaScp :: usual anAmf "; srcscp=SCP-scp1.example.com" ++ [("3gpp-sbi-request-info", "idempotency-key=k5")])) [] (some 5),
   say 81 60000081 "AMF" SbiAct.settled]

/-! ## Encoding -/

/-- An AMF writes a path segment and a form body, and a UDM reads the URI. -/
def encodingScenario : List Event :=
  [say 1 0 "AMF" itsAmf, say 2 0 "UDM" itsUdm, say 3 1 "AMF" (SbiAct.writes .component ["a/b c-d"] "a%2Fb+c%2Dd"), say 4 2 "AMF" (SbiAct.writes .arrayInQuery ["a,b", "c"] "a%2Cb,c"), say 5 3 "AMF" (SbiAct.writes .formBody ["a/b c(d"] "a%2Fb+c%28d"),
   say 6 4 "UDM" (SbiAct.readsUri "a%2Fb+c%2Dd" "a/b c-d")]

end FiveG.Sbi
