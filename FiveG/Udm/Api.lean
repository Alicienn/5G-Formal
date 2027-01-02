import FiveG.Udm.Service
import FiveG.Nssf.Api
import FiveG.Amf.Api
import FiveG.CommonData.Readings

/-! What all the messages of Nudm_SubscriberDataManagement have in common: operations with their methods and URIs, bodies, success, and redirections (29.503 6.1.1, 6.1.3, 6.1.4, 6.1.5, 6.1.10). -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

open FiveG.Nrf (textAt afterSegment)

/-! ## Operations, methods and URIs -/

/-- What a node wants, and the operation that serves it.
From: 29.503 6.1.3, 29.503 6.1.5.1 -/
def sdmPurposes : List (String × SdmOp) := [
  ("data that several UEs share have to be fetched", .getSharedDataSet), ("one piece of shared data has to be fetched by its identifier alone", .getSharedData),
  ("changes of shared data have to be notified from now on", .subscribeShared), ("changes of shared data are not to be notified any more", .unsubscribeShared),
  ("the subscription to changes of shared data has to be changed", .modifyShared),
  ("an external group identifier has to be turned into an internal one or the reverse, or the UEs of a group have to be learnt", .getGroupIds),
  ("the identifiers of several UEs have to be translated at once", .getMultipleIds), ("several sets of the data of a UE have to be fetched at once", .getDataSets),
  ("the subscribed slices of a UE have to be fetched", .getNssai), ("the AMF that serves a UE has to be learnt", .getContextInAmf),
  ("the access and mobility data of a UE have to be fetched", .getAmData), ("the HPLMN has to update the steering of roaming of a UE", .updateSor),
  ("the UE acknowledged the steering of roaming", .ackSor), ("the UE acknowledged the update of its parameters", .ackUpu), ("the UE acknowledged the update of its closed access groups", .ackCag),
  ("the UE acknowledged the update of its subscribed slices", .ackSnssais), ("the restriction of enhanced coverage of a UE has to be fetched", .getEcrData),
  ("the SMF selection data of a UE have to be fetched", .getSmfSelection), ("the SMFs that serve a UE have to be learnt", .getContextInSmf),
  ("the SMSFs that serve a UE have to be learnt", .getContextInSmsf), ("the session management data of a UE have to be fetched", .getSmData),
  ("the SMS subscription data of a UE have to be fetched", .getSmsData), ("the SMS management data of a UE have to be fetched", .getSmsManagement),
  ("the LCS privacy data of a UE have to be fetched", .getLcsPrivacy), ("the LCS subscription data of a UE have to be fetched", .getLcsSubscription),
  ("the LCS data of a UE for requests that it originates have to be fetched", .getLcsMo), ("the types of LCS broadcast assistance data of a UE have to be fetched", .getLcsBca),
  ("the ProSe data of a UE have to be fetched", .getProse), ("the V2X data of a UE have to be fetched", .getV2x), ("the A2X data of a UE have to be fetched", .getA2x),
  ("the 5MBS data of a UE have to be fetched", .getMbs), ("the user consent of a UE has to be fetched", .getUserConsent), ("the time synchronization data of a UE have to be fetched", .getTimeSync),
  ("the ranging and sidelink positioning data of a UE have to be fetched", .getRanging), ("the privacy data of a UE for ranging and sidelink positioning have to be fetched", .getRangingPrivacy),
  ("a SUPI has to be turned into a GPSI, or a GPSI into a SUPI", .translateId), ("the trace configuration of a UE has to be fetched", .getTraceData),
  ("changes of the data of a UE have to be notified from now on", .subscribe), ("changes of the data of a UE are not to be notified any more", .unsubscribe),
  ("the subscription to changes of the data of a UE has to be changed", .modifySubscription), ("a consumer has to learn a change of the data that it monitors", .notifyChange),
  ("a consumer has to learn of a possible loss of data in the UDR", .notifyRestoration)]
example : sdmPurposes.map (·.2) = SdmOp.all := by decide +kernel
def sdmPurposesOf {a : String} (x : AmfSent a) : List (String × SdmOp) := sdmPurposes.filter fun (c, _) => x.is c

/-- A request of the service is for the operation that serves what the node wants (`sdmPurposes`): one to read each resource of a UE, several of them at once, shared data, or the identifiers of a UE or a group; the update of the steering of roaming; the four acknowledgements of the UE; the creation, the change and the end of a subscription, to the data of a UE or to shared data; and the two notifications of the UDM. -/
abbrev sdmOperationsServeTheirPurpose : Rule (AmfSent "sdm operations serve their purpose") where
  sources := [⟨"29.503", "6.1.3.1"⟩, ⟨"29.503", "6.1.3.2.1"⟩, ⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩,
    ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.1"⟩, ⟨"29.503", "6.1.3.5.4.2.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.1"⟩,
    ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.7.1"⟩, ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩,
    ⟨"29.503", "6.1.3.10.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.1"⟩,
    ⟨"29.503", "6.1.3.13.3.1"⟩, ⟨"29.503", "6.1.3.14.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩,
    ⟨"29.503", "6.1.3.17.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.1"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.1"⟩,
    ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.1"⟩, ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.1"⟩,
    ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.34.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.1"⟩,
    ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.1"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && (opIn x).isSome && !(sdmPurposesOf x).isEmpty
  demands x := (sdmPurposesOf x).any fun (_, o) => isAbout x [o]
  respected := { sent := sdmAsk .getNssai, told := [("the subscribed slices of a UE have to be fetched", true)] }
  broken := { sent := sdmAsk .getAmData, told := [("the subscribed slices of a UE have to be fetched", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmOperationsServeTheirPurpose.watch : Watch sdmOperationsServeTheirPurpose where read := amfMessages "sdm operations serve their purpose"

/-- Where a consumer gave the URI of a request that comes back to it: the operation that comes back, those of the exchange before, and the attribute of its request.
From: 29.503 6.1.5.2, 29.503 6.1.5.3 -/
def sdmGivenUris : List (SdmOp × List SdmOp × String) := [(.notifyChange, [.subscribe, .subscribeShared, .modifySubscription, .modifyShared], "callbackReference"), (.notifyRestoration, [.subscribe], "dataRestorationCallbackUri")]
/-- The operation of the exchange on which this one rests. -/
def sdmOpBefore {a : String} (x : AmfSent a) : Option SdmOp := x.follows.bind fun t => (sdmService.opOf t.request []).bind SdmOp.ofName
/-- The URIs that the receiver gave for this operation in the exchange before, and a default URI of its NF profile. -/
def sdmUrisGivenFor {a : String} (x : AmfSent a) (o : SdmOp) : List String := x.known "default notification URI of the consumer in the NRF" ++
  sdmGivenUris.flatMap fun (n, b, k) => if n == o && (sdmOpBefore x).any b.contains then (x.follows.bind fun t => textAt (Nrf.rootJson t.request.headers t.request.body) k).toList else []
/-- The request has the method of its operation and the path of its resource. Towards a URI that was given, it has the path of this URI, when it is known. -/
def fitsSdmOp {a : String} (x : AmfSent a) (o : SdmOp) : Bool := x.request.method == o.row.method && if o.isCallback then
  (sdmUrisGivenFor x o).isEmpty || (sdmUrisGivenFor x o).any fun u => (Http.Uri.read u).any fun v => v.path == x.request.path else sdmService.hasPath o.row x.request.path

/-- A request of the service has the method and the URI of its operation (`sdmRows`): GET to read, POST to subscribe and to update the steering of roaming, PUT to acknowledge, PATCH and DELETE on one subscription, behind `nudm-sdm` and the version. A notification is a POST: one of a change of data on `callbackReference`, as the subscription gave it, and one of a data restoration on `dataRestorationCallbackUri` of the subscription, or on the default URI that the UDM found in the NRF. -/
abbrev sdmOperationsHaveTheirMethodAndUri : Rule (AmfSent "sdm operations have their method and uri") where
  sources := [⟨"29.503", "6.1.1"⟩, ⟨"29.503", "6.1.3.1"⟩, ⟨"29.503", "6.1.3.2.2"⟩, ⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.2"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.2"⟩,
    ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.2"⟩,
    ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.7.2"⟩, ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.2"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.2"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩,
    ⟨"29.503", "6.1.3.10.2"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.2"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.2"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.2"⟩,
    ⟨"29.503", "6.1.3.13.3.1"⟩, ⟨"29.503", "6.1.3.14.2"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.2"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.2"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩,
    ⟨"29.503", "6.1.3.17.2"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.2"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.2"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.2"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.2"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.2"⟩,
    ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.2"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.2"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.2"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.2"⟩, ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.2"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.2"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.2"⟩,
    ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.2"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.2"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.2"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.34.2"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.2"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.2"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.2"⟩,
    ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.2"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && (x.intent.bind SdmOp.ofName).isSome
  demands x := (x.intent.bind SdmOp.ofName).any (fitsSdmOp x)
  respected := { sent := sdmAsk .notifyChange "{\"notifyItems\":[{\"resourceId\":\"imsi-123450000000001/am-data\",\"changes\":[{\"op\":\"REMOVE\",\"path\":\"/rfspIndex\"}]}]}", intent := some "notify a data change", follows := some (sdmTurn .subscribe "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" []) }
  broken := { sent := sdmAsk .notifyChange "{\"notifyItems\":[{\"resourceId\":\"imsi-123450000000001/am-data\",\"changes\":[{\"op\":\"REMOVE\",\"path\":\"/rfspIndex\"}]}]}", intent := some "notify a data change", follows := some (sdmTurn .subscribe "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/8\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmOperationsHaveTheirMethodAndUri.watch : Watch sdmOperationsHaveTheirMethodAndUri where read := amfMessages "sdm operations have their method and uri"

/-- A request to the service is for a method or a custom operation that the tables give for its resource (`sdmRows`). `update-sor` on the access and mobility data is the only custom operation, and there is none without a resource. OPTIONS is left aside, since 29.500 has a use for it that is common to all services. -/
abbrev sdmResourcesHaveOnlyTheirOperations : Rule (AmfSent "sdm resources have only their operations") where
  sources := [⟨"29.503", "6.1.3.1"⟩, ⟨"29.503", "6.1.3.2.3"⟩, ⟨"29.503", "6.1.3.3.3"⟩, ⟨"29.503", "6.1.3.4.3"⟩, ⟨"29.503", "6.1.3.5.3"⟩, ⟨"29.503", "6.1.3.5.4.1"⟩, ⟨"29.503", "6.1.3.6.3"⟩,
    ⟨"29.503", "6.1.3.7.3"⟩, ⟨"29.503", "6.1.3.8.3"⟩, ⟨"29.503", "6.1.3.9.3"⟩, ⟨"29.503", "6.1.3.10.3"⟩, ⟨"29.503", "6.1.3.11.3"⟩, ⟨"29.503", "6.1.3.12.3"⟩, ⟨"29.503", "6.1.3.13.3"⟩,
    ⟨"29.503", "6.1.3.14.3"⟩, ⟨"29.503", "6.1.3.15.3"⟩, ⟨"29.503", "6.1.3.16.3"⟩, ⟨"29.503", "6.1.3.17.3"⟩, ⟨"29.503", "6.1.3.18.3"⟩, ⟨"29.503", "6.1.3.19.3"⟩, ⟨"29.503", "6.1.3.20.3"⟩,
    ⟨"29.503", "6.1.3.21.3"⟩, ⟨"29.503", "6.1.3.22.3"⟩, ⟨"29.503", "6.1.3.23.3"⟩, ⟨"29.503", "6.1.3.24.3"⟩, ⟨"29.503", "6.1.3.25.3"⟩, ⟨"29.503", "6.1.3.26.3"⟩, ⟨"29.503", "6.1.3.27.3"⟩,
    ⟨"29.503", "6.1.3.28.3"⟩, ⟨"29.503", "6.1.3.29.3"⟩, ⟨"29.503", "6.1.3.30.3"⟩, ⟨"29.503", "6.1.3.31.3"⟩, ⟨"29.503", "6.1.3.32.3"⟩, ⟨"29.503", "6.1.3.33.3"⟩, ⟨"29.503", "6.1.3.35.3"⟩,
    ⟨"29.503", "6.1.3.36.3"⟩, ⟨"29.503", "6.1.3.37.3"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3"⟩, ⟨"29.503", "6.1.4"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && (afterSegment sdmService.api x.request.path).isSome && x.request.method != "OPTIONS"
  demands x := (sdmService.opOf x.request []).isSome
  respected := { sent := sdmAsk .getNssai }
  broken := { sent := { sdmAsk .getNssai with request := { (sdmAsk .getNssai).request with method := "DELETE" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmResourcesHaveOnlyTheirOperations.watch : Watch sdmResourcesHaveOnlyTheirOperations where read := amfMessages "sdm resources have only their operations"

/-- In the URI of a request to this service, the name `nudm-sdm` is followed by the version `v2`. -/
abbrev sdmApiHasItsVersion : Rule (AmfSent "sdm api has its version") where
  sources := [⟨"29.503", "6.1.1"⟩, ⟨"29.503", "6.1.3.2.2"⟩, ⟨"29.503", "6.1.3.3.2"⟩, ⟨"29.503", "6.1.3.4.2"⟩, ⟨"29.503", "6.1.3.5.2"⟩, ⟨"29.503", "6.1.3.6.2"⟩, ⟨"29.503", "6.1.3.7.2"⟩, ⟨"29.503", "6.1.3.8.2"⟩,
    ⟨"29.503", "6.1.3.9.2"⟩, ⟨"29.503", "6.1.3.10.2"⟩, ⟨"29.503", "6.1.3.11.2"⟩, ⟨"29.503", "6.1.3.12.2"⟩, ⟨"29.503", "6.1.3.13.2"⟩, ⟨"29.503", "6.1.3.14.2"⟩, ⟨"29.503", "6.1.3.15.2"⟩,
    ⟨"29.503", "6.1.3.16.2"⟩, ⟨"29.503", "6.1.3.17.2"⟩, ⟨"29.503", "6.1.3.18.2"⟩, ⟨"29.503", "6.1.3.19.2"⟩, ⟨"29.503", "6.1.3.20.2"⟩, ⟨"29.503", "6.1.3.21.2"⟩, ⟨"29.503", "6.1.3.22.2"⟩,
    ⟨"29.503", "6.1.3.23.2"⟩, ⟨"29.503", "6.1.3.24.2"⟩, ⟨"29.503", "6.1.3.25.2"⟩, ⟨"29.503", "6.1.3.26.2"⟩, ⟨"29.503", "6.1.3.27.2"⟩, ⟨"29.503", "6.1.3.28.2"⟩, ⟨"29.503", "6.1.3.29.2"⟩,
    ⟨"29.503", "6.1.3.30.2"⟩, ⟨"29.503", "6.1.3.31.2"⟩, ⟨"29.503", "6.1.3.32.2"⟩, ⟨"29.503", "6.1.3.33.2"⟩, ⟨"29.503", "6.1.3.34.2"⟩, ⟨"29.503", "6.1.3.36.2"⟩, ⟨"29.503", "6.1.3.37.2"⟩,
    ⟨"29.503", "6.1.3.38.2"⟩, ⟨"29.503", "6.1.3.39.2"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && (afterSegment sdmService.api x.request.path).isSome
  demands x := (afterSegment sdmService.api x.request.path).any fun r => r.head? == some "v2"
  respected := { sent := sdmAsk .getNssai }
  broken := { sent := { sdmAsk .getNssai with request := { (sdmAsk .getNssai).request with path := ["nudm-sdm", "v1", "imsi-123450000000001", "nssai"] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmApiHasItsVersion.watch : Watch sdmApiHasItsVersion where read := amfMessages "sdm api has its version"

/-- The requests to update the steering of roaming, to acknowledge, to end a subscription and to subscribe to shared data, and the two notifications, have no query parameters. -/
abbrev someSdmRequestsHaveNoQuery : Rule (AmfSent "some sdm requests have no query") where
  sources := [⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩,
    ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := asksFor x [.updateSor, .ackSor, .ackUpu, .ackCag, .ackSnssais, .unsubscribe, .subscribeShared, .unsubscribeShared, .notifyChange, .notifyRestoration] && x.byNf
  demands x := x.request.query.isNone
  respected := { sent := sdmAsk .unsubscribe }
  broken := { sent := sdmAsk .unsubscribe (query := some "all=true") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someSdmRequestsHaveNoQuery.watch : Watch someSdmRequestsHaveNoQuery where read := amfMessages "some sdm requests have no query"

/-- The type of the identity in the path of each resource that has one: a SUPI, a SUPI or a GPSI, or the identifier of shared data.
From: 29.503 6.1.3 -/
def sdmIdentities : List (String × List SdmOp) := [
  ("Supi", [.getNssai, .getAmData, .updateSor, .getSmfSelection, .getContextInSmf, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .ackSor,
    .getTraceData, .getContextInSmsf, .ackUpu, .ackSnssais, .ackCag, .getLcsMo, .getEcrData, .getContextInAmf, .getV2x, .getLcsBca, .getProse, .getMbs, .getUserConsent, .getTimeSync, .getLcsSubscription, .getRanging, .getA2x]),
  ("VarUeId", [.getLcsPrivacy, .getRangingPrivacy, .translateId, .subscribe, .unsubscribe, .modifySubscription]), ("SharedDataId", [.getSharedData])]
/-- The identity in the path: what stands behind the version, or behind `shared-data`. -/
def sdmIdentityIn (path : List String) : Option String := (afterSegment sdmService.api path).bind fun r => match r.drop 1 with | "shared-data" :: i :: _ => some i | i :: _ => some i | [] => none

/-- The URI of a resource names the UE by an identity of the type that the resource has (`sdmIdentities`): a SUPI for nearly all of them, a SUPI or a GPSI for the privacy data, the translation of an identifier and the subscriptions. One piece of shared data is named by its SharedDataId. -/
abbrev sdmPathsNameTheUeByItsType : Rule (AmfSent "sdm paths name the ue by its type") where
  sources := [⟨"29.503", "6.1.3.2.2"⟩, ⟨"29.503", "6.1.3.3.2"⟩, ⟨"29.503", "6.1.3.4.2"⟩, ⟨"29.503", "6.1.3.5.2"⟩, ⟨"29.503", "6.1.3.6.2"⟩, ⟨"29.503", "6.1.3.7.2"⟩, ⟨"29.503", "6.1.3.8.2"⟩,
    ⟨"29.503", "6.1.3.9.2"⟩, ⟨"29.503", "6.1.3.10.2"⟩, ⟨"29.503", "6.1.3.11.2"⟩, ⟨"29.503", "6.1.3.12.2"⟩, ⟨"29.503", "6.1.3.13.2"⟩, ⟨"29.503", "6.1.3.14.2"⟩, ⟨"29.503", "6.1.3.18.2"⟩,
    ⟨"29.503", "6.1.3.19.2"⟩, ⟨"29.503", "6.1.3.21.2"⟩, ⟨"29.503", "6.1.3.22.2"⟩, ⟨"29.503", "6.1.3.23.2"⟩, ⟨"29.503", "6.1.3.24.2"⟩, ⟨"29.503", "6.1.3.25.2"⟩, ⟨"29.503", "6.1.3.26.2"⟩,
    ⟨"29.503", "6.1.3.27.2"⟩, ⟨"29.503", "6.1.3.28.2"⟩, ⟨"29.503", "6.1.3.29.2"⟩, ⟨"29.503", "6.1.3.30.2"⟩, ⟨"29.503", "6.1.3.31.2"⟩, ⟨"29.503", "6.1.3.32.2"⟩, ⟨"29.503", "6.1.3.34.2"⟩,
    ⟨"29.503", "6.1.3.36.2"⟩, ⟨"29.503", "6.1.3.37.2"⟩, ⟨"29.503", "6.1.3.38.2"⟩, ⟨"29.503", "6.1.3.39.2"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && sdmIdentities.any fun (_, l) => isAbout x l
  demands x := sdmIdentities.any fun (t, l) => isAbout x l && (sdmIdentityIn x.request.path).any fun i => let v := Json.string (percentDecode i); if t == "SharedDataId" then isSharedDataId (percentDecode i) else outline.fitsType t v
  respected := { sent := sdmAsk .getNssai }
  broken := { sent := sdmAsk .getNssai (i := "msisdn-33612345678") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmPathsNameTheUeByItsType.watch : Watch sdmPathsNameTheUeByItsType where read := amfMessages "sdm paths name the ue by its type"

/-- The privacy data, for LCS or for ranging and sidelink positioning, are read with a SUPI in the URI by a GMLC only; another consumer names the UE by its GPSI. -/
abbrev privacyDataAreReadByGpsiUnlessByAGmlc : Rule (AmfSent "privacy data are read by gpsi unless by a gmlc") where
  sources := [⟨"29.503", "6.1.3.23.2"⟩, ⟨"29.503", "6.1.3.39.2"⟩]
  strength := .must
  actors := ["GMLC", "NEF"]
  applies x := asksFor x [.getLcsPrivacy, .getRangingPrivacy] && x.byNf && x.sent.sender.nfType != "GMLC" && x.sent.sender.nfType != ""
  demands x := (sdmIdentityIn x.request.path).all fun i => !outline.fitsType "Supi" (.string (percentDecode i))
  respected := { sent := { sdmAsk .getLcsPrivacy (i := "msisdn-33612345678") with sender := { nfType := "NEF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14d03", fqdn := "nef1.example.com", network := "123-45" } } }
  broken := { sent := { sdmAsk .getLcsPrivacy with sender := { nfType := "NEF", instanceId := "7c1b2c3d-2222-4bc1-b9da-47c9c5d14d03", fqdn := "nef1.example.com", network := "123-45" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def privacyDataAreReadByGpsiUnlessByAGmlc.watch : Watch privacyDataAreReadByGpsiUnlessByAGmlc where read := amfMessages "privacy data are read by gpsi unless by a gmlc"

/-- A request to change or to end a subscription has the path that the UDM gave in the Location header when it created the subscription, with its `subscriptionId`. The authority and what stands before the name of the API may be others. -/
abbrev subscriptionIsAddressedAtItsUri : Rule (AmfSent "subscription is addressed at its uri") where
  sources := [⟨"29.503", "6.1.3.4.2"⟩, ⟨"29.503", "6.1.3.17.2"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC"]
  applies x := asksFor x [.unsubscribe, .modifySubscription, .unsubscribeShared, .modifyShared] && x.byNf && (sdmOpBefore x).any [SdmOp.subscribe, SdmOp.subscribeShared].contains && ((FiveG.Amf.placeBefore x).bind (afterSegment sdmService.api)).isSome
  demands x := (FiveG.Amf.placeBefore x).bind (afterSegment sdmService.api) == afterSegment sdmService.api x.request.path
  respected := { sent := sdmAsk .unsubscribe, follows := some (sdmTurn .subscribe "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" [("location", "https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/sdm-subscriptions/imsi-123450000000001")]) }
  broken := { sent := sdmAsk .unsubscribe, follows := some (sdmTurn .subscribe "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" [("location", "https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/sdm-subscriptions/imsi-123450000000002")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIsAddressedAtItsUri.watch : Watch subscriptionIsAddressedAtItsUri where read := amfMessages "subscription is addressed at its uri"

/-- The resources that are collections, 29.501 C.2, and those that are documents, 29.501 C.1. The restriction of enhanced coverage has no archetype in the table.
From: 29.503 6.1.3.1 -/
def sdmCollections : List String := ["SdmSubscriptions", "SharedData", "SharedDataSubscriptions"]
def sdmDocuments : List String := [
  "Supi", "Nssai", "UeContextInAmfData", "AccessAndMobilitySubscriptionData", "SorAck", "UpuAck", "CagAck", "SmfSelectionSubscriptionData", "UeContextInSmfData", "SessionManagementSubscriptionData",
  "SMSSubscriptionData", "SMSManagementSubscriptionData", "LcsPrivacySubscriptionData", "LcsSubscriptionData", "LcsMobileOriginatedSubscriptionData", "LcsBroadcastAssistanceSubscriptionData",
  "ProseSubscriptionData", "V2xSubscriptionData", "MbsSubscriptionData", "UcSubscriptionData", "IdTranslationResult", "UeContextInSmsfData", "TraceData", "IndividualSharedData", "GroupIdentifiers",
  "SnssaisAck", "MultipleIdentifiers", "TimeSyncSubscriptionData", "RangingSlPosSubscriptionData", "A2xSubscriptionData", "RangingSlPrivacySubscriptionData", "Individual subscription",
  "Shared Data Individual subscription"]

/-- Each resource of the service is built as its archetype of 29.501 says: the subscriptions, the shared data and the subscriptions to these as collections (`sdmCollections`), every other one as a document (`sdmDocuments`). `about`: the resource; `known`: the archetype that the UDM gives it. -/
abbrev sdmResourcesFollowTheirArchetype : Rule (AmfDeed "sdm resources follow their archetype") where
  sources := [⟨"29.503", "6.1.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.nfType == "UDM" && x.deed == "builds a resource by an archetype of 29.501" && x.done && (sdmCollections ++ sdmDocuments).contains x.about && !(x.knows "archetype").isEmpty
  demands x := (x.knows "archetype").all fun t => t == if sdmCollections.contains x.about then "collection" else "document"
  respected := { nfType := "UDM", deed := "builds a resource by an archetype of 29.501", about := "SharedData", known := [("archetype", "collection")], done := true }
  broken := { nfType := "UDM", deed := "builds a resource by an archetype of 29.501", about := "SharedData", known := [("archetype", "document")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmResourcesFollowTheirArchetype.watch : Watch sdmResourcesFollowTheirArchetype where read := amfDeeds "sdm resources follow their archetype"

/-! ## Bodies and success -/

/-- The forms that the table of its operation has for the body of a request or of a success. -/
def sdmBodyOf {a : String} (x : AmfSent a) : List CommonForm := if x.status < 300 then ((opIn x).map fun o => sdmService.formsOf o.name x.status).getD [] else []
/-- The body is of a data type that the table of its operation has for it (`sdmBodies`). -/
def hasSdmBody {a : String} (x : AmfSent a) : Bool := !x.sent.body.isEmpty && (sdmBodyOf x).any (outline.fitsIn 24 · x.json)

/-- A request or a success of the service that has to have a body has one of the data type that the table of its operation gives (`sdmBodies`). -/
abbrev sdmMessagesHaveTheirBody : Rule (AmfSent "sdm messages have their body") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.7.3.1"⟩,
    ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩,
    ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩,
    ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩, ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩,
    ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩,
    ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.byNf && !(sdmBodyOf x).isEmpty
  demands x := hasSdmBody x
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" }
  broken := { sent := sdmAnswer .getNssai 200 "[]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmMessagesHaveTheirBody.watch : Watch sdmMessagesHaveTheirBody where read := amfMessages "sdm messages have their body"

/-- There is no body in an answer 204 of this service. -/
abbrev sdmAnswers204HaveNoBody : Rule (AmfSent "sdm answers204 have no body") where
  sources := [⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩,
    ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.byNf && (opIn x).isSome && x.status == 204
  demands x := x.sent.body.isEmpty
  respected := { sent := sdmAnswer .unsubscribe 204 }
  broken := { sent := sdmAnswer .unsubscribe 204 "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmAnswers204HaveNoBody.watch : Watch sdmAnswers204HaveNoBody where read := amfMessages "sdm answers204 have no body"

/-- The status codes of a success. -/
def SdmOp.successCodes : SdmOp → List Nat
  | .subscribe | .subscribeShared => [201] | .modifySubscription | .modifyShared => [200, 204]
  | .ackSor | .ackUpu | .ackCag | .ackSnssais | .unsubscribe | .unsubscribeShared | .notifyChange | .notifyRestoration => [204] | _ => [200]

/-- A request that succeeds is answered with a code of its operation (`successCodes`): 200 when something is read or the steering of roaming is updated, 201 when a subscription is created, 204 for an acknowledgement, for the end of a subscription and for a notification, and 200 or 204 for a change of a subscription. -/
abbrev sdmSuccessHasItsCode : Rule (AmfSent "sdm success has its code") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && (x.succeeds || x.is "the request is fulfilled")
  demands x := (opIn x).any fun o => o.successCodes.contains x.status
  respected := { sent := sdmAnswer .ackSor 204 }
  broken := { sent := sdmAnswer .ackSor 200 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmSuccessHasItsCode.watch : Watch sdmSuccessHasItsCode where read := amfMessages "sdm success has its code"

def othersThanAsked : String := "the UDM set other values than those that the request asked for"
def someDiscarded : String := "some of the changes are discarded and all others are accepted as they were asked for"
def allAccepted : String := "all changes are accepted as they were asked for"
def patches : List SdmOp := [.modifySubscription, .modifyShared]
/-- The body represents a subscription, by its mandatory attributes; it is a report on a PATCH, by its own. -/
def returnsASubscription {a : String} (x : AmfSent a) : Bool := ["nfInstanceId", "callbackReference", "monitoredResourceUris"].all x.json.has
def returnsAPatchReport {a : String} (x : AmfSent a) : Bool := x.json.has "report"
/-- The answer has to return the subscription: the UDM set other values, or only a part was accepted and the consumer does not support PatchReport. -/
def subscriptionIsDue {a : String} (x : AmfSent a) : Bool := x.is othersThanAsked || (x.is someDiscarded && x.isNot (feature "PatchReport"))

/-- When a PATCH of a subscription succeeds only in part, the answer is 200 with the SdmSubscription as it now is, in two cases: the UDM set other values than those asked for, or it discarded some of the changes and the consumer does not support PatchReport. -/
abbrev patchThatIsNotFollowedReturnsTheSubscription : Rule (AmfSent "patch that is not followed returns the subscription") where
  sources := [⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x patches && x.byNf && subscriptionIsDue x
  demands x := x.status == 200 && returnsASubscription x
  respected := { sent := sdmAnswer .modifySubscription 200 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}", told := [(someDiscarded, true), (feature "PatchReport", false)] }
  broken := { sent := sdmAnswer .modifySubscription 200 "{\"report\":[{\"path\":\"/expires\"}]}", told := [(someDiscarded, true), (feature "PatchReport", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def patchThatIsNotFollowedReturnsTheSubscription.watch : Watch patchThatIsNotFollowedReturnsTheSubscription where read := amfMessages "patch that is not followed returns the subscription"

/-- When the UDM discards some of the changes of a PATCH and accepts the others, a successful answer is 200 and returns either the SdmSubscription or a PatchResult, and not both. -/
abbrev patchOfAPartReturnsSomething : Rule (AmfSent "patch of a part returns something") where
  sources := [⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x patches && x.byNf && x.is someDiscarded
  demands x := x.status == 200 && returnsASubscription x != returnsAPatchReport x
  respected := { sent := sdmAnswer .modifySubscription 200 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}", told := [(someDiscarded, true)] }
  broken := { sent := sdmAnswer .modifySubscription 204, told := [(someDiscarded, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def patchOfAPartReturnsSomething.watch : Watch patchOfAPartReturnsSomething where read := amfMessages "patch of a part returns something"

/-- A PATCH of a subscription is not answered with a PatchResult when the consumer does not support PatchReport, when nothing was discarded, or when the UDM set other values than those asked for. -/
abbrev patchReportIsForThoseWhoKnowIt : Rule (AmfSent "patch report is for those who know it") where
  sources := [⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x patches && x.byNf && (x.isNot (feature "PatchReport") || x.is allAccepted || x.is othersThanAsked)
  demands x := returnsAPatchReport x == false
  respected := { sent := sdmAnswer .modifySubscription 204, told := [(allAccepted, true)] }
  broken := { sent := sdmAnswer .modifySubscription 200 "{\"report\":[{\"path\":\"/expires\"}]}", told := [(allAccepted, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def patchReportIsForThoseWhoKnowIt.watch : Watch patchReportIsForThoseWhoKnowIt where read := amfMessages "patch report is for those who know it"

/-- When the consumer told in the query that it supports PatchReport, and some changes are discarded while all others are fully accepted, the UDM may return a PatchResult with 200 instead of the whole SdmSubscription. -/
abbrev patchReportMayReplaceTheSubscription : Rule (AmfSent "patch report may replace the subscription") where
  sources := [⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := grants x patches && x.byNf && x.is (feature "PatchReport") && x.is someDiscarded && !x.is othersThanAsked
  demands x := x.status == 200 && returnsAPatchReport x && !returnsASubscription x
  respected := { sent := sdmAnswer .modifySubscription 200 "{\"report\":[{\"path\":\"/expires\"}]}", told := [(someDiscarded, true), (feature "PatchReport", true)] }
  broken := { sent := sdmAnswer .modifySubscription 200 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}", told := [(someDiscarded, true), (feature "PatchReport", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def patchReportMayReplaceTheSubscription.watch : Watch patchReportMayReplaceTheSubscription where read := amfMessages "patch report may replace the subscription"

/-- A PATCH whose changes are all accepted as they were asked for is answered with 204: 200 is for a success in part. -/
abbrev fullPatchHasNoContent : Rule (AmfSent "full patch has no content") where
  sources := [⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x patches && x.byNf && x.is allAccepted
  demands x := x.status == 204
  respected := { sent := sdmAnswer .modifySubscription 204, told := [(allAccepted, true)] }
  broken := { sent := sdmAnswer .modifySubscription 200 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}", told := [(allAccepted, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullPatchHasNoContent.watch : Watch fullPatchHasNoContent where read := amfMessages "full patch has no content"

/-- The values that the UDM accepted, as it knows them: each monitored resource with success, and when the subscription ends. -/
def acceptedResource : String := "monitored resource that the UDM subscribed with success"
def confirmedExpiry : String := "time at which the subscription ends"
def returnsAcceptedValues {a : String} (x : AmfSent a) : Bool :=
  (x.known acceptedResource).isEmpty || (let l := (x.json.values "monitoredResourceUris").flatMap textsIn; l.all (x.known acceptedResource).contains && (x.known acceptedResource).all l.contains)

/-- The SdmSubscription in an answer has the values that the UDM accepted: in the list of monitored resources those that it subscribed with success and no other one, and as `expires` the time that it confirmed. This is for the creation of a subscription to the data of a UE, and for a PATCH that succeeded in part. `known`: these resources, and this time. -/
abbrev subscriptionIsReturnedAsAccepted : Rule (AmfSent "subscription is returned as accepted") where
  sources := [⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.subscribe, .modifySubscription, .modifyShared] && x.byNf && returnsASubscription x && !(x.known acceptedResource ++ x.known confirmedExpiry).isEmpty
  demands x := returnsAcceptedValues x && ((x.known confirmedExpiry).isEmpty || (x.known confirmedExpiry).any fun t => textAt x.json "expires" == some t)
  respected := { sent := sdmAnswer .subscribe 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" (headers := [("location", "https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/sdm-subscriptions/imsi-123450000000001")]) (facts := [.known "monitored resource that the UDM subscribed with success" "imsi-123450000000001/am-data"]) }
  broken := { sent := sdmAnswer .subscribe 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" (headers := [("location", "https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/sdm-subscriptions/imsi-123450000000001")]) (facts := [.known "monitored resource that the UDM subscribed with success" "imsi-123450000000001/sm-data"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIsReturnedAsAccepted.watch : Watch subscriptionIsReturnedAsAccepted where read := amfMessages "subscription is returned as accepted"

/-- The answer 201 to the creation of a subscription has a Location header with the URI of the new resource: behind `nudm-sdm/v2`, the identity of the UE, `sdm-subscriptions` and the `subscriptionId`, or `shared-data-subscriptions` and the `subscriptionId`. -/
abbrev createdSubscriptionIsAtItsUri : Rule (AmfSent "created subscription is at its uri") where
  sources := [⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.2"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := answersTo x [.subscribe, .subscribeShared] && x.byNf && x.status == 201
  demands x := ((x.header "location").bind Http.Uri.read).any fun u => match afterSegment sdmService.api u.path with | some ["v2", i, "sdm-subscriptions", s] => isAbout x [.subscribe] && i != "" && s != "" | some ["v2", "shared-data-subscriptions", s] => isAbout x [.subscribeShared] && s != "" | _ => false
  respected := { sent := sdmAnswer .subscribe 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" (headers := [("location", "https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/sdm-subscriptions/imsi-123450000000001")]) }
  broken := { sent := sdmAnswer .subscribe 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" (headers := [("location", "https://udm1.example.com/nudm-sdm/v2/shared-data-subscriptions/7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createdSubscriptionIsAtItsUri.watch : Watch createdSubscriptionIsAtItsUri where read := amfMessages "created subscription is at its uri"

/-- The host in the Location header of the answer is one of these names. -/
def locationIsAt {a : String} (x : AmfSent a) (names : List String) : Bool := (x.header "location").any fun l => names.any fun n => sameText (String.ofList ((authorityInUri l).toList.takeWhile (· != ':'))) n
def statelessUdm : String := "stateless UDMs are deployed"

/-- Where stateless UDMs are deployed, the UDM may put the FQDN of its UDM group as the host in the URI of a new subscription to the data of a UE. `known`: this FQDN. -/
abbrev statelessUdmMayNameItsGroup : Rule (AmfSent "stateless udm may name its group") where
  sources := [⟨"29.503", "6.1.3.3.3.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := answersTo x [.subscribe] && x.byNf && x.status == 201 && x.is statelessUdm && !(x.known "FQDN of the UDM group").isEmpty
  demands x := locationIsAt x (x.known "FQDN of the UDM group")
  respected := { sent := sdmAnswer .subscribe 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" (headers := [("location", "https://udm-group7.example.com/nudm-sdm/v2/imsi-123450000000001/sdm-subscriptions/imsi-123450000000001")]) (facts := [.known "FQDN of the UDM group" "udm-group7.example.com"]), told := [(statelessUdm, true)] }
  broken := { sent := sdmAnswer .subscribe 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" (headers := [("location", "https://udm1.example.com/nudm-sdm/v2/imsi-123450000000001/sdm-subscriptions/imsi-123450000000001")]) (facts := [.known "FQDN of the UDM group" "udm-group7.example.com"]), told := [(statelessUdm, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statelessUdmMayNameItsGroup.watch : Watch statelessUdmMayNameItsGroup where read := amfMessages "stateless udm may name its group"

/-- Where stateless UDMs are deployed, the host in the URI of a new subscription to shared data is the FQDN of the UDM set of this UDM. `known`: this FQDN. -/
abbrev statelessUdmNamesItsSet : Rule (AmfSent "stateless udm names its set") where
  sources := [⟨"29.503", "6.1.3.16.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := answersTo x [.subscribeShared] && x.byNf && x.status == 201 && x.is statelessUdm && !(x.known "FQDN of the UDM set").isEmpty
  demands x := locationIsAt x (x.known "FQDN of the UDM set")
  respected := { sent := sdmAnswer .subscribeShared 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" (headers := [("location", "https://udm-set7.example.com/nudm-sdm/v2/shared-data-subscriptions/7")]) (facts := [.known "FQDN of the UDM set" "udm-set7.example.com"]), told := [(statelessUdm, true)] }
  broken := { sent := sdmAnswer .subscribeShared 201 "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}" (headers := [("location", "https://udm1.example.com/nudm-sdm/v2/shared-data-subscriptions/7")]) (facts := [.known "FQDN of the UDM set" "udm-set7.example.com"]), told := [(statelessUdm, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statelessUdmNamesItsSet.watch : Watch statelessUdmNamesItsSet where read := amfMessages "stateless udm names its set"

/-- Where the UDM gets the URI for the notification of a data restoration. -/
def restorationUriSources : List UdmDuty := [⟨[], "gives a URI for the notification of a data restoration when it creates a subscription", [[]]⟩, ⟨["UDM"], "queries the NRF for a default URI to notify a data restoration", [[]]⟩]

/-- The URI for the notification of a data restoration may be given by the consumer when it creates a subscription, or be found by the UDM, which asks the NRF for a default notification URI (`restorationUriSources`). -/
abbrev restorationUriMayComeFromTwoPlaces : Rule (AmfDeed "restoration uri may come from two places") where
  sources := [⟨"29.503", "6.1.5.3"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := dueIn restorationUriSources x
  demands x := x.done
  respected := { nfType := "UDM", deed := "queries the NRF for a default URI to notify a data restoration", done := true }
  broken := { nfType := "UDM", deed := "queries the NRF for a default URI to notify a data restoration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restorationUriMayComeFromTwoPlaces.watch : Watch restorationUriMayComeFromTwoPlaces where read := amfDeeds "restoration uri may come from two places"

/-! ## Redirections -/

/-- An NF sends its client elsewhere. -/
def sendsSdmElsewhere {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.byNf && (opIn x).isSome && (x.status == 307 || x.status == 308)
/-- The Location header gives another URI than the one of the request; for a request to a resource of the UDM, one of the same resource. -/
def leadsSdmElsewhere {a : String} (x : AmfSent a) : Bool := (x.header "location").any fun l => (Http.Uri.read l).any fun u =>
  !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && (opIn x).any fun o => o.isCallback || (sdmService.hasPath o.row u.path && afterSegment sdmService.api u.path == afterSegment sdmService.api x.request.path)

/-- A request to the UDM may be sent to another service instance of the UDM, and a notification to another endpoint of its consumer, with an answer 307 or 308. -/
abbrev sdmRequestsMayBeRedirected : Rule (AmfSent "sdm requests may be redirected") where
  sources := [⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩, ⟨"29.503", "6.1.10"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && x.is FiveG.Amf.anotherInstance
  demands x := x.status == 307 || x.status == 308
  respected := { sent := sdmAnswer .getNssai 307 (headers := [("location", "https://udm9.example.com/nudm-sdm/v2/imsi-123450000000001/nssai")]), told := [(FiveG.Amf.anotherInstance, true)] }
  broken := { sent := sdmAnswer .getNssai 500, told := [(FiveG.Amf.anotherInstance, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmRequestsMayBeRedirected.watch : Watch sdmRequestsMayBeRedirected where read := amfMessages "sdm requests may be redirected"

/-- An answer 307 or 308 of an NF has a Location header: to a notification, with the callback URI of the consumer to which it is to go; to a request for a resource of the UDM, with the URI of this resource at another instance. Only when an SCP leads to the same target over another one does 29.500 6.10.9.1 apply instead. -/
abbrev sdmRedirectionGivesAnotherUri : Rule (AmfSent "sdm redirection gives another uri") where
  sources := [⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩, ⟨"29.503", "6.1.10"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := sendsSdmElsewhere x
  demands x := leadsSdmElsewhere x
  respected := { sent := sdmAnswer .notifyChange 307 (headers := [("location", "https://amf9.example.com/cb/9")]) }
  broken := { sent := sdmAnswer .notifyChange 307 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmRedirectionGivesAnotherUri.watch : Watch sdmRedirectionGivesAnotherUri where read := amfMessages "sdm redirection gives another uri"

/-- An answer 307 or 308 to a notification may have the header 3gpp-Sbi-Target-Nf-Id. -/
abbrev newCallbackTargetMayBeNamed : Rule (AmfSent "new callback target may be named") where
  sources := [⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := sendsSdmElsewhere x && isAbout x [.notifyChange, .notifyRestoration]
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := sdmAnswer .notifyChange 307 (headers := [("location", "https://amf9.example.com/cb/9"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14d09")]) }
  broken := { sent := sdmAnswer .notifyChange 307 (headers := [("location", "https://amf9.example.com/cb/9")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newCallbackTargetMayBeNamed.watch : Watch newCallbackTargetMayBeNamed where read := amfMessages "new callback target may be named"

/-- A UDM that sends a request with 307 or 308 to a different UDM gives the identity of this UDM in the header 3gpp-Sbi-Target-Nf-Id, as 29.500 6.10.9.1 says. -/
abbrev newUdmIsNamed : Rule (AmfSent "new udm is named") where
  sources := [⟨"29.503", "6.1.10"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := sendsSdmElsewhere x && x.byNf && x.sent.sender.nfType == "UDM" && x.is "the new target is a different UDM"
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := sdmAnswer .getNssai 307 (headers := [("location", "https://udm9.example.com/nudm-sdm/v2/imsi-123450000000001/nssai"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14d09")]), told := [("the new target is a different UDM", true)] }
  broken := { sent := sdmAnswer .getNssai 307 (headers := [("location", "https://udm9.example.com/nudm-sdm/v2/imsi-123450000000001/nssai")]), told := [("the new target is a different UDM", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newUdmIsNamed.watch : Watch newUdmIsNamed where read := amfMessages "new udm is named"

/-- The header 3gpp-Sbi-Target-Nf-Id of an answer 307 or 308 gives the identity of the instance, NF or service, to which the request is sent. `known`: this identity, as the header writes it. -/
abbrev newSdmTargetIsTrue : Rule (AmfSent "new sdm target is true") where
  sources := [⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩, ⟨"29.503", "6.1.10"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := sendsSdmElsewhere x && (x.header "3gpp-sbi-target-nf-id").isSome && !(x.known "identity of the new target").isEmpty
  demands x := (x.known "identity of the new target").any fun i => x.header "3gpp-sbi-target-nf-id" == some i
  respected := { sent := sdmAnswer .getNssai 307 (headers := [("location", "https://udm9.example.com/nudm-sdm/v2/imsi-123450000000001/nssai"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14d09")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14d09"]) }
  broken := { sent := sdmAnswer .getNssai 307 (headers := [("location", "https://udm9.example.com/nudm-sdm/v2/imsi-123450000000001/nssai"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14d08")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14d09"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSdmTargetIsTrue.watch : Watch newSdmTargetIsTrue where read := amfMessages "new sdm target is true"

/-- An answer 307 or 308 to a notification may have a RedirectResponse as its body. -/
abbrev sdmRedirectionMayHaveABody : Rule (AmfSent "sdm redirection may have a body") where
  sources := [⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := sendsSdmElsewhere x && isAbout x [.notifyChange, .notifyRestoration]
  demands x := !x.sent.body.isEmpty && outline.fitsType "RedirectResponse" x.json
  respected := { sent := sdmAnswer .notifyChange 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://amf9.example.com/cb/9"), ("content-type", "application/json")]) }
  broken := { sent := sdmAnswer .notifyChange 307 (headers := [("location", "https://amf9.example.com/cb/9")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmRedirectionMayHaveABody.watch : Watch sdmRedirectionMayHaveABody where read := amfMessages "sdm redirection may have a body"

/-- The body of an answer 307 or 308 to a notification, if there is one, is a RedirectResponse. -/
abbrev bodyOfAnSdmRedirectionHasItsType : Rule (AmfSent "body of an sdm redirection has its type") where
  sources := [⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := sendsSdmElsewhere x && isAbout x [.notifyChange, .notifyRestoration] && !x.sent.body.isEmpty
  demands x := outline.fitsType "RedirectResponse" x.json
  respected := { sent := sdmAnswer .notifyChange 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://amf9.example.com/cb/9"), ("content-type", "application/json")]) }
  broken := { sent := sdmAnswer .notifyChange 307 "{\"cause\":5}" (headers := [("location", "https://amf9.example.com/cb/9"), ("content-type", "application/json")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyOfAnSdmRedirectionHasItsType.watch : Watch bodyOfAnSdmRedirectionHasItsType where read := amfMessages "body of an sdm redirection has its type"

/-- An SCP that chooses another UDM instance for a request gives the NF instance identity of this UDM in the header 3gpp-Sbi-Producer-Id, as 29.500 6.10.3.4 says. -/
abbrev scpNamesTheReselectedUdm : Rule (AmfDeed "scp names the reselected udm") where
  sources := [⟨"29.503", "6.1.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind == .scp && x.deed == "gives the identity of the UDM instance that it reselected in 3gpp-Sbi-Producer-Id"
  demands x := x.done
  respected := { kind := .scp, deed := "gives the identity of the UDM instance that it reselected in 3gpp-Sbi-Producer-Id", done := true }
  broken := { kind := .scp, deed := "gives the identity of the UDM instance that it reselected in 3gpp-Sbi-Producer-Id", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpNamesTheReselectedUdm.watch : Watch scpNamesTheReselectedUdm where read := amfDeeds "scp names the reselected udm"

/-! ## The subjects -/

def sdmOperationsSubject : Subject where
  title := "5G UDM subscriber data: operations, methods and URIs"
  members := [⟨sdmOperationsServeTheirPurpose.watch⟩, ⟨sdmOperationsHaveTheirMethodAndUri.watch⟩, ⟨sdmResourcesHaveOnlyTheirOperations.watch⟩, ⟨sdmApiHasItsVersion.watch⟩, ⟨someSdmRequestsHaveNoQuery.watch⟩,
    ⟨sdmPathsNameTheUeByItsType.watch⟩, ⟨privacyDataAreReadByGpsiUnlessByAGmlc.watch⟩, ⟨subscriptionIsAddressedAtItsUri.watch⟩, ⟨sdmResourcesFollowTheirArchetype.watch⟩]
  scenario := courseOfAmfMessage 1 sdmOperationsServeTheirPurpose.respected ++ courseOfAmfMessage 2 sdmOperationsHaveTheirMethodAndUri.respected ++
    courseOfAmfMessage 3 sdmResourcesHaveOnlyTheirOperations.respected ++ courseOfAmfMessage 4 sdmApiHasItsVersion.respected ++ courseOfAmfMessage 5 someSdmRequestsHaveNoQuery.respected ++
    courseOfAmfMessage 6 sdmPathsNameTheUeByItsType.respected ++ courseOfAmfMessage 7 privacyDataAreReadByGpsiUnlessByAGmlc.respected ++
    courseOfAmfMessage 8 subscriptionIsAddressedAtItsUri.respected ++ courseOfAmfDeed 9 sdmResourcesFollowTheirArchetype.respected
  together := Or.inr (by decide +kernel)

def sdmSuccessSubject : Subject where
  title := "5G UDM subscriber data: bodies and success"
  members := [⟨sdmMessagesHaveTheirBody.watch⟩, ⟨sdmAnswers204HaveNoBody.watch⟩, ⟨sdmSuccessHasItsCode.watch⟩, ⟨patchThatIsNotFollowedReturnsTheSubscription.watch⟩, ⟨patchOfAPartReturnsSomething.watch⟩,
    ⟨patchReportIsForThoseWhoKnowIt.watch⟩, ⟨patchReportMayReplaceTheSubscription.watch⟩, ⟨fullPatchHasNoContent.watch⟩, ⟨subscriptionIsReturnedAsAccepted.watch⟩,
    ⟨createdSubscriptionIsAtItsUri.watch⟩, ⟨statelessUdmMayNameItsGroup.watch⟩, ⟨statelessUdmNamesItsSet.watch⟩, ⟨restorationUriMayComeFromTwoPlaces.watch⟩]
  scenario := courseOfAmfMessage 1 sdmMessagesHaveTheirBody.respected ++ courseOfAmfMessage 2 sdmAnswers204HaveNoBody.respected ++ courseOfAmfMessage 3 sdmSuccessHasItsCode.respected ++
    courseOfAmfMessage 4 patchThatIsNotFollowedReturnsTheSubscription.respected ++ courseOfAmfMessage 5 patchOfAPartReturnsSomething.respected ++
    courseOfAmfMessage 6 patchReportIsForThoseWhoKnowIt.respected ++ courseOfAmfMessage 7 patchReportMayReplaceTheSubscription.respected ++ courseOfAmfMessage 8 fullPatchHasNoContent.respected ++
    courseOfAmfMessage 9 subscriptionIsReturnedAsAccepted.respected ++ courseOfAmfMessage 10 createdSubscriptionIsAtItsUri.respected ++
    courseOfAmfMessage 11 statelessUdmMayNameItsGroup.respected ++ courseOfAmfMessage 12 statelessUdmNamesItsSet.respected ++ courseOfAmfDeed 13 restorationUriMayComeFromTwoPlaces.respected
  together := Or.inr (by decide +kernel)

def sdmRedirectionsSubject : Subject where
  title := "5G UDM subscriber data: redirections"
  members := [⟨sdmRequestsMayBeRedirected.watch⟩, ⟨sdmRedirectionGivesAnotherUri.watch⟩, ⟨newCallbackTargetMayBeNamed.watch⟩, ⟨newUdmIsNamed.watch⟩, ⟨newSdmTargetIsTrue.watch⟩,
    ⟨sdmRedirectionMayHaveABody.watch⟩, ⟨bodyOfAnSdmRedirectionHasItsType.watch⟩, ⟨scpNamesTheReselectedUdm.watch⟩]
  scenario := courseOfAmfMessage 1 sdmRequestsMayBeRedirected.respected ++ courseOfAmfMessage 2 sdmRedirectionGivesAnotherUri.respected ++ courseOfAmfMessage 3 newCallbackTargetMayBeNamed.respected ++
    courseOfAmfMessage 4 newUdmIsNamed.respected ++ courseOfAmfMessage 5 newSdmTargetIsTrue.respected ++ courseOfAmfMessage 6 sdmRedirectionMayHaveABody.respected ++
    courseOfAmfMessage 7 bodyOfAnSdmRedirectionHasItsType.respected ++ courseOfAmfDeed 8 scpNamesTheReselectedUdm.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
