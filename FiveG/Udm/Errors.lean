import FiveG.Udm.Service
import FiveG.Udm.Queries
import FiveG.Amf.Errors
import FiveG.Sbi.Statuses

/-! How a request of Nudm_SubscriberDataManagement fails: the status codes of each operation, the application errors with their reasons, and the bodies of the errors (29.503 6.1.3, 6.1.5, 6.1.7). -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-! ## Status codes and application errors -/

/-- A reason for which a request is rejected, with the operations whose tables list its application error, the status code and this error.
From: 29.503 6.1.3, 29.503 6.1.5.2, 29.503 6.1.7.3
Differs: FiveG.Amf.CommFailure, whose operations are those of the communication service -/
structure SdmFailure where
  reason : String
  ops : List SdmOp
  status : Nat
  cause : String
def sdmFailures : List SdmFailure := [
  ⟨"the policy of the operator requires a new authentication of the UE", [.getAmData, .subscribe], 403, "REAUTHENTICATION_REQUIRED"⟩,
  ⟨"the data of the UE that are asked for do not exist", [.getNssai, .getAmData, .getSmfSelection, .getContextInSmf, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .translateId, .getTraceData, .getSharedDataSet, .getContextInSmsf, .getGroupIds, .getLcsPrivacy, .getLcsMo, .getEcrData, .getContextInAmf, .getV2x, .getLcsBca, .getSharedData, .getProse, .getMbs, .getUserConsent, .getMultipleIds, .getTimeSync, .getLcsSubscription, .getRanging, .getA2x, .getRangingPrivacy], 404, "DATA_NOT_FOUND"⟩,
  ⟨"the user does not exist", [.getNssai, .getAmData, .getSmfSelection, .getContextInSmf, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .translateId, .getTraceData, .getContextInSmsf, .getLcsPrivacy, .getLcsMo, .getEcrData, .getContextInAmf, .getV2x, .getLcsBca, .getProse, .getMbs, .getUserConsent, .getMultipleIds, .getTimeSync, .getLcsSubscription, .getRanging, .getA2x, .getRangingPrivacy, .updateSor, .ackSor, .ackUpu, .ackSnssais, .ackCag, .subscribe, .unsubscribe, .modifySubscription], 404, "USER_NOT_FOUND"⟩,
  ⟨"no corresponding context exists", [.notifyChange], 404, "CONTEXT_NOT_FOUND"⟩, ⟨"the group identifier does not exist", [.getGroupIds], 404, "GROUP_IDENTIFIER_NOT_FOUND"⟩,
  ⟨"the subscription does not exist", [.unsubscribe, .modifySubscription, .unsubscribeShared, .modifyShared], 404, "SUBSCRIPTION_NOT_FOUND"⟩,
  ⟨"the subscription is for a resource that is not supported", [.subscribe, .subscribeShared], 501, "UNSUPPORTED_RESOURCE_URI"⟩,
  ⟨"the AF is not allowed to do this operation", [.translateId, .getGroupIds, .getMultipleIds], 403, "AF_NOT_ALLOWED"⟩,
  ⟨"the MTC provider is not authorized for this operation", [.getMultipleIds], 403, "MTC_PROVIDER_NOT_ALLOWED"⟩,
  ⟨"an attribute that must not be modified is in the request", [.modifySubscription, .modifyShared], 403, "MODIFICATION_NOT_ALLOWED"⟩]
/-- Codes of the OpenAPI file beside those of the tables and of 29.500: a conflict in the notification of a data restoration. -/
def fileCodes : List (SdmOp × Nat) := [(.notifyRestoration, 409)]
/-- The code stands in the table of the operation; or 29.500 makes it mandatory for the method; or it is a redirection, which every operation may have; or 304, for a reading with a condition. -/
def isSdmCode (o : SdmOp) (status : Nat) : Bool := status == 307 || status == 308 || (status == 304 && o.row.method == "GET") || fileCodes.contains (o, status) || sdmFailures.any (fun f => f.ops.contains o && f.status == status) ||
  (400 ≤ status && supportOf status o.row.method == some .mandatory)
/-- The rows of the reasons that the answering node knows to hold, for its operation. -/
def sdmReasonsOf {a : String} (x : AmfSent a) : List SdmFailure := sdmFailures.filter fun f => isAbout x f.ops && x.is f.reason
/-- It rejects a request for a reason of the table, and does not send its client elsewhere. -/
def failsForAnSdmReason {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.byNf && !(sdmReasonsOf x).isEmpty && !(300 ≤ x.status && x.status < 400)

/-- An answer that is no success has a status code that the table of its operation lists (`sdmFailures`, `fileCodes`), or an error code that 29.500 makes mandatory for its method, or 307 or 308. A reading with a condition may also be answered with 304. -/
abbrev sdmFailureHasAListedCode : Rule (AmfSent "sdm failure has a listed code") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩,
    ⟨"29.503", "6.1.10"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && 300 ≤ x.status
  demands x := (opIn x).any (isSdmCode · x.status)
  respected := { sent := sdmAnswer .getNssai 404 "{\"cause\":\"USER_NOT_FOUND\"}" }
  broken := { sent := sdmAnswer .getNssai 501 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmFailureHasAListedCode.watch : Watch sdmFailureHasAListedCode where read := amfMessages "sdm failure has a listed code"

/-- The UDM and its consumers support, for the operations of this service, the HTTP error codes that 29.500 makes mandatory for the method, and the common data structures of these codes. `about`: the code; `known`: the operation. -/
abbrev mandatorySdmErrorCodesApply : Rule (AmfDeed "mandatory sdm error codes apply") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.5.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isNf && ["supports an error code of 29.500 table 5.2.7.1-1", "supports the common data structure of an error code"].contains x.deed && (x.knows "operation").any fun o => (SdmOp.ofName o).any fun o => statusTable.any fun r => 400 ≤ r.1 && toString r.1 == x.about && supportOf r.1 o.row.method == some .mandatory
  demands x := x.done
  respected := { nfType := "UDM", deed := "supports an error code of 29.500 table 5.2.7.1-1", about := "406", known := [("operation", "retrieve the slices")], done := true }
  broken := { nfType := "UDM", deed := "supports the common data structure of an error code", about := "406", known := [("operation", "retrieve the slices")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatorySdmErrorCodesApply.watch : Watch mandatorySdmErrorCodesApply where read := amfDeeds "mandatory sdm error codes apply"

/-- A request that is rejected for a reason of the table is answered with the status code of this reason, or of one of them when several hold (`sdmFailures`). -/
abbrev sdmReasonHasItsCode : Rule (AmfSent "sdm reason has its code") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.7.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := failsForAnSdmReason x
  demands x := (sdmReasonsOf x).any (·.status == x.status)
  respected := { sent := sdmAnswer .getNssai 404 "{\"cause\":\"USER_NOT_FOUND\"}", told := [("the user does not exist", true)] }
  broken := { sent := sdmAnswer .getNssai 403, told := [("the user does not exist", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmReasonHasItsCode.watch : Watch sdmReasonHasItsCode where read := amfMessages "sdm reason has its code"

/-- For a reason of the table, the answer may give its application error as `cause` in a ProblemDetails object; it may leave it out. -/
abbrev sdmReasonMayHaveItsCause : Rule (AmfSent "sdm reason may have its cause") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.7.3"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := failsForAnSdmReason x
  demands x := (sdmReasonsOf x).any fun f => f.status == x.status && FiveG.Amf.commErrorGiven x == some f.cause
  respected := { sent := sdmAnswer .getNssai 404 "{\"cause\":\"USER_NOT_FOUND\"}", told := [("the user does not exist", true)] }
  broken := { sent := sdmAnswer .getNssai 404, told := [("the user does not exist", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmReasonMayHaveItsCause.watch : Watch sdmReasonMayHaveItsCause where read := amfMessages "sdm reason may have its cause"

/-- An application error of the table stands in an answer with its status code, and only when its reason holds (`sdmFailures`), whatever the operation: the table of the application errors has USER_NOT_FOUND and DATA_NOT_FOUND for every reading, and the tables of the operations do not. -/
abbrev sdmErrorMeansWhatItSays : Rule (AmfSent "sdm error means what it says") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩, ⟨"29.503", "6.1.7.3"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && sdmFailures.any fun f => FiveG.Amf.commErrorGiven x == some f.cause
  demands x := sdmFailures.any fun f => FiveG.Amf.commErrorGiven x == some f.cause && x.status == f.status && !x.isNot f.reason
  respected := { sent := sdmAnswer .getMultipleIds 403 "{\"cause\":\"AF_NOT_ALLOWED\"}" }
  broken := { sent := sdmAnswer .getMultipleIds 403 "{\"cause\":\"AF_NOT_ALLOWED\"}", told := [("the AF is not allowed to do this operation", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmErrorMeansWhatItSays.watch : Watch sdmErrorMeansWhatItSays where read := amfMessages "sdm error means what it says"

/-- A request to subscribe is refused with REAUTHENTICATION_REQUIRED only when it asks for a report at once. -/
abbrev subscriberIsAuthenticatedAgainForAReportOnly : Rule (AmfSent "subscriber is authenticated again for a report only") where
  sources := [⟨"29.503", "6.1.3.3.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := refuses x [.subscribe] && x.byNf && FiveG.Amf.commErrorGiven x == some "REAUTHENTICATION_REQUIRED"
  demands x := textIn x.askedJson "immediateReport" == "true"
  respected := { sent := sdmAnswer .subscribe 403 "{\"cause\":\"REAUTHENTICATION_REQUIRED\"}" (asked := "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"],\"immediateReport\":true}") }
  broken := { sent := sdmAnswer .subscribe 403 "{\"cause\":\"REAUTHENTICATION_REQUIRED\"}" (asked := "{\"nfInstanceId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14d02\",\"callbackReference\":\"https://amf1.example.com/cb/7\",\"monitoredResourceUris\":[\"imsi-123450000000001/am-data\"]}") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriberIsAuthenticatedAgainForAReportOnly.watch : Watch subscriberIsAuthenticatedAgainForAReportOnly where read := amfMessages "subscriber is authenticated again for a report only"

/-- The UDM knows only the subscribed DNNs: a request for session management data, or to subscribe to them, with a DNN that is not subscribed is answered with 404. -/
abbrev dnnThatIsNotSubscribedIsNotFound : Rule (AmfSent "dnn that is not subscribed is not found") where
  sources := [⟨"29.503", "6.1.3.3.1"⟩, ⟨"29.503", "6.1.3.8.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := answersTo x [.getSmData, .subscribe] && x.byNf && x.is "the DNN of the request is not a subscribed one" && !(300 ≤ x.status && x.status < 400)
  demands x := x.status == 404
  respected := { sent := sdmAnswer .getSmData 404 "{\"cause\":\"DATA_NOT_FOUND\"}" (query := some "dnn=ims"), told := [("the DNN of the request is not a subscribed one", true)] }
  broken := { sent := sdmAnswer .getSmData 200 "[]" (query := some "dnn=ims"), told := [("the DNN of the request is not a subscribed one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnThatIsNotSubscribedIsNotFound.watch : Watch dnnThatIsNotSubscribedIsNotFound where read := amfMessages "dnn that is not subscribed is not found"

/-- An answer may give a common application error of 29.500 table 5.2.7.2-1, with the status code that this table has for it. -/
abbrev commonErrorsMayBeUsedInSdm : Rule (AmfSent "common errors may be used in sdm") where
  sources := [⟨"29.503", "6.1.7.3"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && x.is "a common application error fits the failure"
  demands x := serverCauses.any fun r => FiveG.Amf.commErrorGiven x == some r.cause && r.codes.contains x.status
  respected := { sent := sdmAnswer .getNssai 503 "{\"cause\":\"NF_CONGESTION\"}", told := [("a common application error fits the failure", true)] }
  broken := { sent := sdmAnswer .getNssai 503, told := [("a common application error fits the failure", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonErrorsMayBeUsedInSdm.watch : Watch commonErrorsMayBeUsedInSdm where read := amfMessages "common errors may be used in sdm"

/-! ## Bodies of errors -/

/-- An answer with an error code of the table of its operation may have a ProblemDetails object as its body; it may have none. -/
abbrev sdmErrorMayHaveProblemDetails : Rule (AmfSent "sdm error may have problem details") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩]
  strength := .may
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := !x.isRequest && x.byNf && sdmFailures.any (fun f => isAbout x f.ops && f.status == x.status)
  demands x := !x.sent.body.isEmpty && outline.fitsType "ProblemDetails" x.json
  respected := { sent := sdmAnswer .getNssai 404 "{\"cause\":\"USER_NOT_FOUND\"}" }
  broken := { sent := sdmAnswer .getNssai 404 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmErrorMayHaveProblemDetails.watch : Watch sdmErrorMayHaveProblemDetails where read := amfMessages "sdm error may have problem details"

/-- The body of an error of this service, if there is one, is a ProblemDetails object. -/
abbrev sdmErrorBodyIsProblemDetails : Rule (AmfSent "sdm error body is problem details") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.5.4.2.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.13.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩, ⟨"29.503", "6.1.3.17.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.19.3.1"⟩,
    ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.21.3.1"⟩, ⟨"29.503", "6.1.3.22.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩,
    ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.5.2"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := !x.isRequest && x.byNf && (opIn x).isSome && 400 ≤ x.status && !x.sent.body.isEmpty
  demands x := x.json.isObject && outline.fitsType "ProblemDetails" x.json
  respected := { sent := sdmAnswer .getNssai 404 "{\"cause\":\"USER_NOT_FOUND\"}" }
  broken := { sent := sdmAnswer .getNssai 404 "\"USER_NOT_FOUND\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmErrorBodyIsProblemDetails.watch : Watch sdmErrorBodyIsProblemDetails where read := amfMessages "sdm error body is problem details"

/-- The answer 501 to a request to subscribe, to the data of a UE or to shared data, is not put in a cache. -/
abbrev refusalOfAResourceIsNotCached : Rule (AmfDeed "refusal of a resource is not cached") where
  sources := [⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.16.3.1"⟩]
  strength := .must
  actors := ["UDM", "AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF", "SCP"]
  applies x := x.deed == "stores in a cache the answer 501 to a request to subscribe"
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "stores in a cache the answer 501 to a request to subscribe", done := false }
  broken := { nfType := "AMF", deed := "stores in a cache the answer 501 to a request to subscribe", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusalOfAResourceIsNotCached.watch : Watch refusalOfAResourceIsNotCached where read := amfDeeds "refusal of a resource is not cached"

/-! ## The subjects -/

def sdmFailuresSubject : Subject where
  title := "5G UDM subscriber data: status codes and application errors"
  members := [⟨sdmFailureHasAListedCode.watch⟩, ⟨mandatorySdmErrorCodesApply.watch⟩, ⟨sdmReasonHasItsCode.watch⟩, ⟨sdmReasonMayHaveItsCause.watch⟩, ⟨sdmErrorMeansWhatItSays.watch⟩,
    ⟨subscriberIsAuthenticatedAgainForAReportOnly.watch⟩, ⟨dnnThatIsNotSubscribedIsNotFound.watch⟩, ⟨commonErrorsMayBeUsedInSdm.watch⟩]
  scenario := courseOfAmfMessage 1 sdmFailureHasAListedCode.respected ++ courseOfAmfDeed 2 mandatorySdmErrorCodesApply.respected ++ courseOfAmfMessage 3 sdmReasonHasItsCode.respected ++
    courseOfAmfMessage 4 sdmReasonMayHaveItsCause.respected ++ courseOfAmfMessage 5 sdmErrorMeansWhatItSays.respected ++
    courseOfAmfMessage 6 subscriberIsAuthenticatedAgainForAReportOnly.respected ++ courseOfAmfMessage 7 dnnThatIsNotSubscribedIsNotFound.respected ++
    courseOfAmfMessage 8 commonErrorsMayBeUsedInSdm.respected
  together := Or.inr (by decide +kernel)

def sdmErrorBodiesSubject : Subject where
  title := "5G UDM subscriber data: bodies of errors"
  members := [⟨sdmErrorMayHaveProblemDetails.watch⟩, ⟨sdmErrorBodyIsProblemDetails.watch⟩, ⟨refusalOfAResourceIsNotCached.watch⟩]
  scenario := courseOfAmfMessage 1 sdmErrorMayHaveProblemDetails.respected ++ courseOfAmfMessage 2 sdmErrorBodyIsProblemDetails.respected ++ courseOfAmfDeed 3 refusalOfAResourceIsNotCached.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
