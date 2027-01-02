import FiveG.Udm.Service
import FiveG.Udm.Api
import FiveG.SmPolicy.Shared
import FiveG.Nrf.QueryTable
import FiveG.Nrf.BootstrapApi

/-! What a consumer asks the UDM for with the parameters of the query in Nudm_SubscriberDataManagement, and what the UDM then returns (29.503 6.1.3). -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

open FiveG.SmPolicy (valuesAlong)

/-! ## The parameters -/

/-- How the value of a parameter is written: JSON, a list with commas between its items, a text of a type, or a truth value. A list has a least number of items, and in some parameters no item twice.
From: 29.503 6.1.3, 29.503 A.2 -/
inductive SdmParameterForm where | json (form : CommonForm) | list (item : String) (least : Nat) (unique : Bool) | text (type : String) | flag
/-- A parameter of a query, with the operations whose tables have it. The names and the forms are those of the OpenAPI file, which has `ext-group-id` where the table of 6.1.3.20.3.1 writes another name.
From: 29.503 6.1.3
Differs: FiveG.Nrf.QueryParameter, whose rows are for the discovery of the NRF -/
structure SdmParameter where
  name : String
  form : SdmParameterForm
  ops : List SdmOp
def sdmParameters : List SdmParameter := [
  ⟨"supported-features", .text "SupportedFeatures", [.getNssai, .getAmData, .getSmfSelection, .getContextInSmf, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .translateId, .getTraceData, .getSharedDataSet, .getContextInSmsf, .getGroupIds, .getLcsPrivacy, .getLcsMo, .getEcrData, .getContextInAmf, .getV2x, .getLcsBca, .getSharedData, .getProse, .getMbs, .getUserConsent, .getMultipleIds, .getTimeSync, .getLcsSubscription, .getRanging, .getA2x, .getRangingPrivacy, .modifySubscription, .modifyShared]⟩,
  ⟨"plmn-id", .json (one "PlmnIdNid"), [.getNssai, .getAmData, .getSmfSelection, .getContextInSmf, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .getTraceData, .getLcsBca]⟩,
  ⟨"disaster-roaming-ind", .flag, [.getNssai, .getAmData, .getSmfSelection, .getSmData, .getDataSets]⟩, ⟨"adjacent-plmns", .json (many "PlmnId"), [.getAmData, .getDataSets]⟩,
  ⟨"shared-data-ids", .list "SharedDataId" 0 false, [.getAmData, .subscribe]⟩, ⟨"shared-data-ids", .list "SharedDataId" 1 true, [.getSharedDataSet]⟩,
  ⟨"single-nssai", .json (one "Snssai"), [.getSmData, .getDataSets]⟩, ⟨"dnn", .text "Dnn", [.getSmData, .getDataSets]⟩, ⟨"dataset-names", .list "DataSetName" 2 true, [.getDataSets]⟩,
  ⟨"uc-purpose", .text "UcPurpose", [.getDataSets, .getUserConsent]⟩, ⟨"af-id", .text "", [.translateId, .getGroupIds, .getMultipleIds]⟩,
  ⟨"app-port-id", .json (one "AppPortId"), [.translateId, .getMultipleIds]⟩, ⟨"mtc-provider-info", .text "", [.translateId, .getMultipleIds]⟩,
  ⟨"requested-gpsi-type", .text "GpsiType", [.translateId, .getMultipleIds]⟩, ⟨"ext-group-id", .text "ExtGroupId", [.getGroupIds]⟩, ⟨"int-group-id", .text "GroupId", [.getGroupIds]⟩,
  ⟨"ue-id-ind", .flag, [.getGroupIds]⟩, ⟨"gpsi-list", .list "Gpsi" 1 false, [.getMultipleIds]⟩, ⟨"supi-list", .list "Supi" 1 false, [.getMultipleIds]⟩]
def listedIn (s : String) : List String := if s == "" then [] else (Http.pieces ',' s.toList [])
def fitsText (type s : String) : Bool := type == "" || outline.fitsType type (.string s)
def SdmParameterForm.accepts (f : SdmParameterForm) (s : String) : Bool := match f with
  | .json t => (Json.read (ascii s)).any (outline.fitsIn 24 t) | .text t => fitsText t s | .flag => s == "true" || s == "false"
  | .list t n u => let l := listedIn s; n ≤ l.length && l.all (fitsText t) && (!u || l.eraseDups.length == l.length)
/-- The texts of a parameter in the query of the request, or of the request that is answered. -/
def asks {a : String} (x : AmfSent a) (name : String) : List String := queryTexts x.request name
def hasParameter {a : String} (x : AmfSent a) (name : String) : Bool := !(asks x name).isEmpty
def parameterJson {a : String} (x : AmfSent a) (name : String) : Option Json := (asks x name).head?.bind fun s => Json.read (ascii s)
def parametersHere {a : String} (x : AmfSent a) : List SdmParameter := (opIn x).toList.flatMap fun o => sdmParameters.filter fun p => p.ops.contains o && hasParameter x p.name

/-- Each parameter of a query that the table of its operation has comes once at most, with a value of its type (`sdmParameters`). Objects and lists of networks are JSON as they are; other lists have commas between their items. `dataset-names` has two names at least and none twice; the identifiers in a request for shared data are one at least and none twice; to read the access and mobility data or to subscribe, `shared-data-ids` may be empty. -/
abbrev sdmParametersHaveTheirForm : Rule (AmfSent "sdm parameters have their form") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩,
    ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩,
    ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩, ⟨"29.503", "6.1.3.27.3.1"⟩,
    ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩,
    ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩, ⟨"29.503", "6.1.6.2.41"⟩, ⟨"29.503", "6.1.6.2.73"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && !(parametersHere x).isEmpty
  demands x := (parametersHere x).all fun p => match asks x p.name with | [s] => p.form.accepts s | _ => false
  respected := { sent := sdmAsk .getNssai (query := some "plmn-id=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%7D") }
  broken := { sent := sdmAsk .getDataSets (query := some "dataset-names=AM,AM") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmParametersHaveTheirForm.watch : Watch sdmParametersHaveTheirForm where read := amfMessages "sdm parameters have their form"

/-- A request for several data sets has `dataset-names`, and a request for shared data has `shared-data-ids`. -/
abbrev dataSetsAndSharedDataAreNamed : Rule (AmfSent "data sets and shared data are named") where
  sources := [⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := asksFor x [.getDataSets, .getSharedDataSet] && x.byNf
  demands x := if isAbout x [.getDataSets] then hasParameter x "dataset-names" else hasParameter x "shared-data-ids"
  respected := { sent := sdmAsk .getSharedDataSet (query := some "shared-data-ids=12345-a") }
  broken := { sent := sdmAsk .getSharedDataSet }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataSetsAndSharedDataAreNamed.watch : Watch dataSetsAndSharedDataAreNamed where read := amfMessages "data sets and shared data are named"

/-- The UDM supports each parameter that the table of an operation has for its query (`sdmParameters`). `about`: the operation; `known`: the parameter. -/
abbrev sdmParametersAreSupported : Rule (AmfDeed "sdm parameters are supported") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.4.3.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩,
    ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.17.3.2"⟩,
    ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩, ⟨"29.503", "6.1.3.27.3.1"⟩,
    ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩,
    ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.nfType == "UDM" && x.deed == "supports a parameter in the query of an operation" && sdmParameters.any fun p => x.knows "parameter" == [p.name] && p.ops.any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "UDM", deed := "supports a parameter in the query of an operation", about := "retrieve the slices", known := [("parameter", "plmn-id")], done := true }
  broken := { nfType := "UDM", deed := "supports a parameter in the query of an operation", about := "retrieve the slices", known := [("parameter", "plmn-id")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdmParametersAreSupported.watch : Watch sdmParametersAreSupported where read := amfDeeds "sdm parameters are supported"

/-- The parameters that say something only for some data sets, with the names of these.
From: 29.503 6.1.3.11.3.1 -/
def parametersOfDataSets : List (String × List String) := [("plmn-id", ["AM", "SMF_SEL", "SMS_SUB", "SM", "TRACE", "SMS_MNG"]), ("adjacent-plmns", ["AM"]), ("disaster-roaming-ind", ["AM", "SMF_SEL", "SM"]), ("single-nssai", ["SM"]), ("dnn", ["SM"]), ("uc-purpose", ["UC"])]
def dataSetsAsked {a : String} (x : AmfSent a) : List String := (asks x "dataset-names").flatMap listedIn
/-- The parameters of this table that go with one of the data sets asked for. -/
def parametersThatFit {a : String} (x : AmfSent a) : List String := (parametersOfDataSets.filter fun (_, l) => (dataSetsAsked x).any l.contains).map (·.1)

/-- In a request for several data sets, a parameter that is for some of them only comes with one of these (`parametersOfDataSets`): `plmn-id` with AM, SMF_SEL, SMS_SUB, SM, TRACE or SMS_MNG; `adjacent-plmns` with AM; `disaster-roaming-ind` with AM, SMF_SEL or SM; `single-nssai` and `dnn` with SM; `uc-purpose` with UC. -/
abbrev parametersGoWithTheirDataSets : Rule (AmfSent "parameters go with their data sets") where
  sources := [⟨"29.503", "6.1.3.11.3.1"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := asksFor x [.getDataSets] && x.byNf && parametersOfDataSets.any (fun (n, _) => hasParameter x n)
  demands x := parametersOfDataSets.all fun (n, _) => !hasParameter x n || (parametersThatFit x).contains n
  respected := { sent := sdmAsk .getDataSets (query := some "dataset-names=AM,SM&dnn=internet") }
  broken := { sent := sdmAsk .getDataSets (query := some "dataset-names=AM,TRACE&dnn=internet") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersGoWithTheirDataSets.watch : Watch parametersGoWithTheirDataSets where read := amfMessages "parameters go with their data sets"

/-- A request for several data sets may have a parameter of `parametersOfDataSets` that goes with one of them. -/
abbrev dataSetsMayBeNarrowed : Rule (AmfSent "data sets may be narrowed") where
  sources := [⟨"29.503", "6.1.3.11.3.1"⟩]
  strength := .may
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := asksFor x [.getDataSets] && x.byNf && !(parametersThatFit x).isEmpty
  demands x := (parametersThatFit x).any (hasParameter x)
  respected := { sent := sdmAsk .getDataSets (query := some "dataset-names=AM,SM&dnn=internet") }
  broken := { sent := sdmAsk .getDataSets (query := some "dataset-names=AM,SM") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataSetsMayBeNarrowed.watch : Watch dataSetsMayBeNarrowed where read := amfMessages "data sets may be narrowed"

/-- The `dnn` of a query is the network identifier of the DNN alone, without an operator identifier. -/
abbrev dnnOfAQueryHasNoOperator : Rule (AmfSent "dnn of a query has no operator") where
  sources := [⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := asksFor x [.getSmData, .getDataSets] && x.byNf && hasParameter x "dnn"
  demands x := (asks x "dnn").all fun d => (Nrf.dnnParts d).operator == none
  respected := { sent := sdmAsk .getSmData (query := some "dnn=internet") }
  broken := { sent := sdmAsk .getSmData (query := some "dnn=internet.mnc045.mcc123.gprs") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnOfAQueryHasNoOperator.watch : Watch dnnOfAQueryHasNoOperator where read := amfMessages "dnn of a query has no operator"

/-- A request for the SMS subscription data or the SMS management data has `plmn-id` when the UE is served by an SNPN. -/
abbrev snpnIsNamedForSmsData : Rule (AmfSent "snpn is named for sms data") where
  sources := [⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩]
  strength := .must
  actors := ["AMF", "SMSF"]
  applies x := asksFor x [.getSmsData, .getSmsManagement] && x.byNf && x.is "an SNPN serves the UE"
  demands x := (parameterJson x "plmn-id").any (·.has "nid")
  respected := { sent := sdmAsk .getSmsData (query := some "plmn-id=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%2C%22nid%22%3A%22000007ed9d5%22%7D"), told := [("an SNPN serves the UE", true)] }
  broken := { sent := sdmAsk .getSmsData, told := [("an SNPN serves the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnIsNamedForSmsData.watch : Watch snpnIsNamedForSmsData where read := amfMessages "snpn is named for sms data"

def disasterRoaming : String := "the Disaster Roaming service is applied"

/-- When a request has `disaster-roaming-ind`, its value is true if the Disaster Roaming service is applied, and false if it is not. -/
abbrev disasterRoamingIsToldTruly : Rule (AmfSent "disaster roaming is told truly") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := x.isRequest && x.byNf && isAbout x [.getNssai, .getAmData, .getSmfSelection, .getSmData, .getDataSets] && hasParameter x "disaster-roaming-ind" && (x.is disasterRoaming || x.isNot disasterRoaming)
  demands x := asks x "disaster-roaming-ind" == [if x.is disasterRoaming then "true" else "false"]
  respected := { sent := sdmAsk .getNssai (query := some "disaster-roaming-ind=true"), told := [(disasterRoaming, true)] }
  broken := { sent := sdmAsk .getNssai (query := some "disaster-roaming-ind=false"), told := [(disasterRoaming, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterRoamingIsToldTruly.watch : Watch disasterRoamingIsToldTruly where read := amfMessages "disaster roaming is told truly"

/-- What the UDM takes a parameter for that the request leaves out.
From: 29.503 6.1.3 -/
def sdmDefaults : List (String × List SdmOp × String) := [
  ("disaster-roaming-ind", [.getNssai, .getAmData, .getSmfSelection, .getSmData, .getDataSets], "false"), ("plmn-id", [.getNssai, .getAmData, .getSmfSelection, .getContextInSmf, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .getTraceData, .getLcsBca], "the HPLMN"), ("ue-id-ind", [.getGroupIds], "false")]

/-- The UDM takes a missing `plmn-id` for the HPLMN, and a missing `disaster-roaming-ind` or `ue-id-ind` for false (`sdmDefaults`). `about`: the operation; `known`: the parameter, and the value that the UDM takes. -/
abbrev missingParameterHasItsDefault : Rule (AmfDeed "missing parameter has its default") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩,
    ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.nfType == "UDM" && x.deed == "takes a parameter that the request leaves out for a value" && x.done && !(x.knows "value").isEmpty && sdmDefaults.any fun (p, l, _) => x.knows "parameter" == [p] && l.any (·.name == x.about)
  demands x := (x.knows "value").all fun v => sdmDefaults.any fun (p, l, d) => x.knows "parameter" == [p] && l.any (·.name == x.about) && d == v
  respected := { nfType := "UDM", deed := "takes a parameter that the request leaves out for a value", about := "retrieve group identifiers", known := [("parameter", "ue-id-ind"), ("value", "false")], done := true }
  broken := { nfType := "UDM", deed := "takes a parameter that the request leaves out for a value", about := "retrieve group identifiers", known := [("parameter", "ue-id-ind"), ("value", "true")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingParameterHasItsDefault.watch : Watch missingParameterHasItsDefault where read := amfDeeds "missing parameter has its default"

/-! ## Which network, which UE, which slice -/

/-- A network as a text: the country and the network code, and behind a colon the identifier of an SNPN. -/
def networkText (j : Json) : String := textIn j "mcc" ++ "-" ++ textIn j "mnc" ++ if j.has "nid" then ":" ++ textIn j "nid" else ""
def networkOfTheAnswer : String := "network for which the returned data are"
def homeNetwork : String := "HPLMN of the UE"
/-- The network whose data the request wants: the one of `plmn-id`, or the home network. -/
def networkWanted {a : String} (x : AmfSent a) : List String := match parameterJson x "plmn-id" with | some j => [networkText j] | none => x.known homeNetwork

/-- The UDM returns the data of the UE for the PLMN or the SNPN of `plmn-id`, and for the HPLMN when the request has no `plmn-id`. This is for the slices, the access and mobility data, the SMF selection data, the DNN configurations, the SMS data, the trace data, the types of LCS broadcast assistance data and several data sets at once. `known`: the network for which the returned data are, and the HPLMN. -/
abbrev dataAreForTheNetworkAskedFor : Rule (AmfSent "data are for the network asked for") where
  sources := [⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩,
    ⟨"29.503", "6.1.3.14.3.1"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getNssai, .getAmData, .getSmfSelection, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .getTraceData, .getLcsBca] && x.byNf && !(x.known networkOfTheAnswer).isEmpty && !(networkWanted x).isEmpty
  demands x := x.known networkOfTheAnswer == networkWanted x
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (facts := [.known "network for which the returned data are" "123-45"]) (query := some "plmn-id=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%7D") }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (facts := [.known "network for which the returned data are" "999-01", .known "HPLMN of the UE" "999-01"]) (query := some "plmn-id=%7B%22mcc%22%3A%22123%22%2C%22mnc%22%3A%2245%22%7D") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataAreForTheNetworkAskedFor.watch : Watch dataAreForTheNetworkAskedFor where read := amfMessages "data are for the network asked for"

/-- The data that the UDM returns are those of the UE that the URI names, by its SUPI or its GPSI, and for the translation of an identifier the other identity of this UE. `known`: the identity, as the URI writes it, of the UE whose data are returned. -/
abbrev dataAreThoseOfTheUeAskedFor : Rule (AmfSent "data are those of the ue asked for") where
  sources := [⟨"29.503", "6.1.3.2.2"⟩, ⟨"29.503", "6.1.3.2.3.1"⟩, ⟨"29.503", "6.1.3.5.2"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.6.2"⟩, ⟨"29.503", "6.1.3.6.3.1"⟩, ⟨"29.503", "6.1.3.7.2"⟩,
    ⟨"29.503", "6.1.3.7.3.1"⟩, ⟨"29.503", "6.1.3.8.2"⟩, ⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.9.2"⟩, ⟨"29.503", "6.1.3.9.3.1"⟩, ⟨"29.503", "6.1.3.10.2"⟩, ⟨"29.503", "6.1.3.10.3.1"⟩,
    ⟨"29.503", "6.1.3.11.1"⟩, ⟨"29.503", "6.1.3.11.2"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.3.12.2"⟩, ⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.14.2"⟩, ⟨"29.503", "6.1.3.14.3.1"⟩,
    ⟨"29.503", "6.1.3.18.1"⟩, ⟨"29.503", "6.1.3.18.2"⟩, ⟨"29.503", "6.1.3.18.3.1"⟩, ⟨"29.503", "6.1.3.23.2"⟩, ⟨"29.503", "6.1.3.23.3.1"⟩, ⟨"29.503", "6.1.3.24.2"⟩, ⟨"29.503", "6.1.3.24.3.1"⟩,
    ⟨"29.503", "6.1.3.25.1"⟩, ⟨"29.503", "6.1.3.25.2"⟩, ⟨"29.503", "6.1.3.25.3.1"⟩, ⟨"29.503", "6.1.3.26.1"⟩, ⟨"29.503", "6.1.3.26.2"⟩, ⟨"29.503", "6.1.3.26.3.1"⟩, ⟨"29.503", "6.1.3.27.2"⟩,
    ⟨"29.503", "6.1.3.27.3.1"⟩, ⟨"29.503", "6.1.3.28.2"⟩, ⟨"29.503", "6.1.3.28.3.1"⟩, ⟨"29.503", "6.1.3.30.2"⟩, ⟨"29.503", "6.1.3.30.3.1"⟩, ⟨"29.503", "6.1.3.31.2"⟩, ⟨"29.503", "6.1.3.31.3.1"⟩,
    ⟨"29.503", "6.1.3.32.2"⟩, ⟨"29.503", "6.1.3.32.3.1"⟩, ⟨"29.503", "6.1.3.34.2"⟩, ⟨"29.503", "6.1.3.35.3.1"⟩, ⟨"29.503", "6.1.3.36.2"⟩, ⟨"29.503", "6.1.3.36.3.1"⟩, ⟨"29.503", "6.1.3.37.2"⟩,
    ⟨"29.503", "6.1.3.37.3.1"⟩, ⟨"29.503", "6.1.3.38.2"⟩, ⟨"29.503", "6.1.3.38.3"⟩, ⟨"29.503", "6.1.3.39.2"⟩, ⟨"29.503", "6.1.3.39.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x ([.getNssai, .getAmData, .getSmfSelection, .getContextInSmf, .getSmData, .getSmsData, .getSmsManagement, .getDataSets, .translateId, .getTraceData, .getSharedDataSet, .getContextInSmsf, .getGroupIds, .getLcsPrivacy, .getLcsMo, .getEcrData, .getContextInAmf, .getV2x, .getLcsBca, .getSharedData, .getProse, .getMbs, .getUserConsent, .getMultipleIds, .getTimeSync, .getLcsSubscription, .getRanging, .getA2x, .getRangingPrivacy].filter fun o => ![SdmOp.getSharedDataSet, .getSharedData, .getGroupIds, .getMultipleIds].contains o) && x.byNf && !(x.known "UE whose data are returned").isEmpty
  demands x := (x.known "UE whose data are returned").all fun u => (sdmIdentityIn x.request.path).any (sameText · u)
  respected := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (facts := [.known "UE whose data are returned" "imsi-123450000000001"]) }
  broken := { sent := sdmAnswer .getNssai 200 "{\"defaultSingleNssais\":[{\"sst\":1}]}" (facts := [.known "UE whose data are returned" "imsi-123450000000002"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataAreThoseOfTheUeAskedFor.watch : Watch dataAreThoseOfTheUeAskedFor where read := amfMessages "data are those of the ue asked for"

/-- The sets of data in an answer, each with its name in `dataset-names`.
From: 29.503 6.1.6.2.15, 29.503 6.1.6.3.3 -/
def dataSetAttributes : List (String × String) := [("AM", "amData"), ("SMF_SEL", "smfSelData"), ("UEC_AMF", "uecAmfData"), ("UEC_SMF", "uecSmfData"), ("UEC_SMSF", "uecSmsfData"), ("SMS_SUB", "smsSubsData"), ("SM", "smData"), ("TRACE", "traceData"), ("SMS_MNG", "smsMngData"),
  ("LCS_PRIVACY", "lcsPrivacyData"), ("LCS_MO", "lcsMoData"), ("LCS_SUB", "lcsSubscriptionData"), ("LCS_BCA", "lcsBroadcastAssistanceTypesData"), ("V2X", "v2xData"), ("PROSE", "proseData"), ("MBS", "mbsData"), ("UC", "ucData"), ("A2X", "a2xData"), ("RANGINGSL_PRIVACY", "rangingSlPrivacyData")]
def missingSet : String := "data set that the UE does not have"

/-- The answer to a request for several data sets has each set that `dataset-names` lists (`dataSetAttributes`). `known`: the sets that do not exist for the UE, which may be missing. -/
abbrev dataSetsAskedForAreReturned : Rule (AmfSent "data sets asked for are returned") where
  sources := [⟨"29.503", "6.1.3.11.3.1"⟩, ⟨"29.503", "6.1.6.2.15"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getDataSets] && x.byNf && hasParameter x "dataset-names"
  demands x := dataSetAttributes.all fun (n, k) => x.json.has k || !(dataSetsAsked x).contains n || (x.known missingSet).contains n
  respected := { sent := sdmAnswer .getDataSets 200 "{\"amData\":{},\"smfSelData\":{}}" (query := some "dataset-names=AM,SMF_SEL") }
  broken := { sent := sdmAnswer .getDataSets 200 "{\"amData\":{},\"smfSelData\":{}}" (query := some "dataset-names=AM,TRACE") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataSetsAskedForAreReturned.watch : Watch dataSetsAskedForAreReturned where read := amfMessages "data sets asked for are returned"

/-- The session management data in an answer, one for each slice: a list, or the list in an ExtendedSmSubsData. -/
def smDataIn {a : String} (x : AmfSent a) : List Json :=
  (if isAbout x [.getDataSets] then x.json.values "smData" else if isAbout x [.getSmData] then [x.json] else []).flatMap fun j => match j with | .array l => l | j => (j.values "individualSmSubsData").flatMap Json.items
/-- A slice fits `single-nssai`: it has the same type, and the same differentiator when the parameter has one. The reserved differentiator FFFFFF fits the slice without differentiator alone. -/
def sliceFits (asked slice : Json) : Bool := textIn asked "sst" == textIn slice "sst" && (!asked.has "sd" || if sameText (textIn asked "sd") "ffffff" then !slice.has "sd" else slice.has "sd" && sameText (textIn asked "sd") (textIn slice "sd"))
def sliceIsAskedFor {a : String} (x : AmfSent a) (slice : Json) : Bool := (parameterJson x "single-nssai").all (sliceFits · slice)
def dnnIsAskedFor {a : String} (x : AmfSent a) (dnn : String) : Bool := (asks x "dnn").all (sameText · dnn)
/-- The DNN configurations of an answer, each with its slice. -/
def configurationsIn {a : String} (x : AmfSent a) : List (Json × String) := (smDataIn x).flatMap fun s => (s.values "singleNssai").flatMap fun n => ((s.values "dnnConfigurations").flatMap Nrf.entriesOf).map fun (d, _) => (n, d)
def configurationThere : String := "DNN configuration in the data of the UE for this network"
/-- A slice and a DNN, written with a slash between them. -/
def configurationOf (s : String) : Json × String := match cut '/' s with | [n, d] => ((Json.read (ascii n)).getD .null, d) | _ => (.null, "")

/-- The session management data that the UDM returns are those of the slices that fit `single-nssai`, when the request has it: with a differentiator, this slice alone; without one, every slice of the same slice/service type, whatever its differentiator; with the reserved differentiator FFFFFF, only the slice of this type that has none. -/
abbrev smDataAreForTheSliceAskedFor : Rule (AmfSent "sm data are for the slice asked for") where
  sources := [⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getSmData, .getDataSets] && x.byNf && hasParameter x "single-nssai" && !(smDataIn x).isEmpty
  demands x := (smDataIn x).all fun s => (s.values "singleNssai").all (sliceIsAskedFor x)
  respected := { sent := sdmAnswer .getSmData 200 "[{\"singleNssai\":{\"sst\":1},\"dnnConfigurations\":{\"internet\":{}}}]" (query := some "single-nssai=%7B%22sst%22%3A1%7D") }
  broken := { sent := sdmAnswer .getSmData 200 "[{\"singleNssai\":{\"sst\":1,\"sd\":\"0000a1\"},\"dnnConfigurations\":{\"internet\":{}}}]" (query := some "single-nssai=%7B%22sst%22%3A1%2C%22sd%22%3A%22FFFFFF%22%7D") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smDataAreForTheSliceAskedFor.watch : Watch smDataAreForTheSliceAskedFor where read := amfMessages "sm data are for the slice asked for"

/-- The DNN configurations that the UDM returns are those of `dnn`, when the request has it, and of no other DNN. -/
abbrev smDataAreForTheDnnAskedFor : Rule (AmfSent "sm data are for the dnn asked for") where
  sources := [⟨"29.503", "6.1.3.8.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getSmData, .getDataSets] && x.byNf && hasParameter x "dnn" && !(configurationsIn x).isEmpty
  demands x := (configurationsIn x).all fun (_, d) => dnnIsAskedFor x d
  respected := { sent := sdmAnswer .getSmData 200 "[{\"singleNssai\":{\"sst\":1},\"dnnConfigurations\":{\"internet\":{}}}]" (query := some "dnn=internet") }
  broken := { sent := sdmAnswer .getSmData 200 "[{\"singleNssai\":{\"sst\":1},\"dnnConfigurations\":{\"internet\":{}}}]" (query := some "dnn=ims") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smDataAreForTheDnnAskedFor.watch : Watch smDataAreForTheDnnAskedFor where read := amfMessages "sm data are for the dnn asked for"

/-- The UDM returns every DNN configuration that fits the request: all of them without `single-nssai` and `dnn`, those of the slice with `single-nssai` alone, those of the DNN in every slice where it is available with `dnn` alone, and the one of the DNN in the slice with both. `known`: each configuration that the UE has for the network asked for and that is not given through shared data, as the JSON of the slice, a slash and the DNN. -/
abbrev allConfigurationsAskedForAreReturned : Rule (AmfSent "all configurations asked for are returned") where
  sources := [⟨"29.503", "6.1.3.8.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getSmData] && x.byNf && (x.known configurationThere).any fun t => sliceIsAskedFor x (configurationOf t).1 && dnnIsAskedFor x (configurationOf t).2
  demands x := (x.known configurationThere).all fun t => let c := configurationOf t; !(sliceIsAskedFor x c.1 && dnnIsAskedFor x c.2) || (configurationsIn x).any fun (n, d) => sameText d c.2 && sameText (objectText n) (objectText c.1)
  respected := { sent := sdmAnswer .getSmData 200 "[{\"singleNssai\":{\"sst\":1},\"dnnConfigurations\":{\"internet\":{}}}]" (facts := [.known "DNN configuration in the data of the UE for this network" "{\"sst\":1}/internet"]) }
  broken := { sent := sdmAnswer .getSmData 200 "[{\"singleNssai\":{\"sst\":1},\"dnnConfigurations\":{\"internet\":{}}}]" (facts := [.known "DNN configuration in the data of the UE for this network" "{\"sst\":1}/ims"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allConfigurationsAskedForAreReturned.watch : Watch allConfigurationsAskedForAreReturned where read := amfMessages "all configurations asked for are returned"

/-- The adjacent networks for which an answer has restrictions or consents. -/
def adjacentIn {a : String} (x : AmfSent a) : List String := ((if isAbout x [.getDataSets] then x.json.values "amData" else [x.json]).flatMap fun j => j.values "adjacentPlmnRestrictions" ++ j.values "adjacentPlmnMdtUserConsents").flatMap fun m => (Nrf.entriesOf m).map (·.1)

/-- The access and mobility data in an answer have restrictions or consents for MDT of adjacent networks only for the PLMNs that `adjacent-plmns` names, and none when the request has no such parameter. -/
abbrev adjacentRestrictionsAreForThoseNamed : Rule (AmfSent "adjacent restrictions are for those named") where
  sources := [⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getAmData, .getDataSets] && x.byNf && !(adjacentIn x).isEmpty
  demands x := (adjacentIn x).all ((((parameterJson x "adjacent-plmns").map Json.items).getD []).map networkText).contains
  respected := { sent := sdmAnswer .getAmData 200 "{\"adjacentPlmnRestrictions\":{\"999-01\":{}}}" (query := some "adjacent-plmns=%5B%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D%5D") }
  broken := { sent := sdmAnswer .getAmData 200 "{\"adjacentPlmnRestrictions\":{\"999-01\":{}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adjacentRestrictionsAreForThoseNamed.watch : Watch adjacentRestrictionsAreForThoseNamed where read := amfMessages "adjacent restrictions are for those named"

/-- When the request has `adjacent-plmns`, the UDM may return restrictions or consents for MDT of these networks. -/
abbrev adjacentRestrictionsMayBeReturned : Rule (AmfSent "adjacent restrictions may be returned") where
  sources := [⟨"29.503", "6.1.3.5.3.1"⟩, ⟨"29.503", "6.1.3.11.3.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := grants x [.getAmData, .getDataSets] && x.byNf && hasParameter x "adjacent-plmns"
  demands x := !(adjacentIn x).isEmpty
  respected := { sent := sdmAnswer .getAmData 200 "{\"adjacentPlmnRestrictions\":{\"999-01\":{}}}" (query := some "adjacent-plmns=%5B%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D%5D") }
  broken := { sent := sdmAnswer .getAmData 200 "{}" (query := some "adjacent-plmns=%5B%7B%22mcc%22%3A%22999%22%2C%22mnc%22%3A%2201%22%7D%5D") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adjacentRestrictionsMayBeReturned.watch : Watch adjacentRestrictionsMayBeReturned where read := amfMessages "adjacent restrictions may be returned"

/-- What the UDM does with `plmn-id` in a request for the SMFs of a UE. -/
def smfNetworkUses : List UdmDuty := [⟨["UDM"], "uses plmn-id of a request for the context in SMF data to check the restriction of core network types for this network", [[]]⟩,
  ⟨["UDM"], "answers a request for the context in SMF data without the context in the PGW data of the HSS", [["the EPC is restricted for the network of plmn-id"]]⟩]
def smfNetworkMisuse : String := "uses plmn-id of a request for the context in SMF data for another purpose than the check of the restriction of core network types"

/-- The UDM may use `plmn-id` in a request for the SMFs of a UE to check whether a core network type is restricted for this network. When the EPC is, it need not fetch the context in the PGW data from the HSS (`smfNetworkUses`). -/
abbrev networkMayTellWhetherEpcIsRestricted : Rule (AmfDeed "network may tell whether epc is restricted") where
  sources := [⟨"29.503", "6.1.3.7.3.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := dueIn smfNetworkUses x
  demands x := x.done
  respected := { nfType := "UDM", deed := "uses plmn-id of a request for the context in SMF data to check the restriction of core network types for this network", done := true }
  broken := { nfType := "UDM", deed := "uses plmn-id of a request for the context in SMF data to check the restriction of core network types for this network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMayTellWhetherEpcIsRestricted.watch : Watch networkMayTellWhetherEpcIsRestricted where read := amfDeeds "network may tell whether epc is restricted"

/-- The UDM does not use `plmn-id` in a request for the SMFs of a UE for anything else than this check. -/
abbrev networkOfSmfDataHasNoOtherUse : Rule (AmfDeed "network of smf data has no other use") where
  sources := [⟨"29.503", "6.1.3.7.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.isNf && x.nfType == "UDM" && x.deed == smfNetworkMisuse
  demands x := x.done == false
  respected := { nfType := "UDM", deed := smfNetworkMisuse, done := false }
  broken := { nfType := "UDM", deed := smfNetworkMisuse, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkOfSmfDataHasNoOtherUse.watch : Watch networkOfSmfDataHasNoOtherUse where read := amfDeeds "network of smf data has no other use"

/-! ## Shared data -/

def noneAtTheConsumer : String := "no shared data are available at the consumer"
def availableThere : String := "identifier of shared data available at the consumer"
def sharedAlready {a : String} (x : AmfSent a) : List String := (asks x "shared-data-ids").flatMap listedIn
/-- The shared access and mobility data that an answer conveys. -/
def sharedDataConveyed {a : String} (x : AmfSent a) : List Json := valuesAlong ["sharedDataList"] x.json ++ valuesAlong ["report", "amData", "sharedDataList"] x.json

/-- When a request for the access and mobility data or a request to subscribe has `shared-data-ids`, each identifier is one of shared data that the consumer has already; an empty list says that it has none. `known`: these identifiers. -/
abbrev sharedDataAtTheConsumerAreNamed : Rule (AmfSent "shared data at the consumer are named") where
  sources := [⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["AMF", "SMF", "SMSF", "NEF", "GMLC", "TSCTSF", "NWDAF", "DCCF", "LMF", "EIF", "5G DDNMF", "5G PKMF", "PAnF", "SLPKMF", "AF"]
  applies x := asksFor x [.getAmData, .subscribe] && x.byNf && hasParameter x "shared-data-ids" && (!(x.known availableThere).isEmpty || x.is noneAtTheConsumer || x.isNot noneAtTheConsumer)
  demands x := (sharedAlready x).all (x.known availableThere).contains && (!(sharedAlready x).isEmpty || (x.known availableThere).isEmpty && !x.isNot noneAtTheConsumer)
  respected := { sent := sdmAsk .getAmData (facts := [.known "identifier of shared data available at the consumer" "12345-a"]) (query := some "shared-data-ids=12345-a") }
  broken := { sent := sdmAsk .getAmData (facts := [.known "identifier of shared data available at the consumer" "12345-a"]) (query := some "shared-data-ids=") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataAtTheConsumerAreNamed.watch : Watch sharedDataAtTheConsumerAreNamed where read := amfMessages "shared data at the consumer are named"

/-- The answer to a request for the access and mobility data, or to a request to subscribe, conveys no shared data when the request has no `shared-data-ids`. -/
abbrev sharedDataAreNotConveyedUnasked : Rule (AmfSent "shared data are not conveyed unasked") where
  sources := [⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getAmData, .subscribe] && x.byNf && !hasParameter x "shared-data-ids"
  demands x := (sharedDataConveyed x).isEmpty
  respected := { sent := sdmAnswer .getAmData 200 "{\"sharedAmDataIds\":[\"12345-a\"]}" }
  broken := { sent := sdmAnswer .getAmData 200 "{\"sharedAmDataIds\":[\"12345-a\"],\"sharedDataList\":[{\"sharedDataId\":\"12345-a\",\"sharedAmData\":{}}]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataAreNotConveyedUnasked.watch : Watch sharedDataAreNotConveyedUnasked where read := amfMessages "shared data are not conveyed unasked"

def sharedIdsGiven {a : String} (x : AmfSent a) : List String := (valuesAlong ["sharedAmDataIds"] x.json ++ valuesAlong ["report", "amData", "sharedAmDataIds"] x.json).map plainText

/-- When `shared-data-ids` is empty, the UDM may include in its answer the shared data of every identifier that the answer has. -/
abbrev allSharedDataMayBeConveyed : Rule (AmfSent "all shared data may be conveyed") where
  sources := [⟨"29.503", "6.1.3.3.3.1"⟩, ⟨"29.503", "6.1.3.5.3.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := grants x [.getAmData, .subscribe] && x.byNf && hasParameter x "shared-data-ids" && (sharedAlready x).isEmpty && !(sharedIdsGiven x).isEmpty
  demands x := (sharedIdsGiven x).all ((sharedDataConveyed x).map (textIn · "sharedDataId")).contains
  respected := { sent := sdmAnswer .getAmData 200 "{\"sharedAmDataIds\":[\"12345-a\"],\"sharedDataList\":[{\"sharedDataId\":\"12345-a\",\"sharedAmData\":{}}]}" (query := some "shared-data-ids=") }
  broken := { sent := sdmAnswer .getAmData 200 "{\"sharedAmDataIds\":[\"12345-a\"]}" (query := some "shared-data-ids=") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allSharedDataMayBeConveyed.watch : Watch allSharedDataMayBeConveyed where read := amfMessages "all shared data may be conveyed"

/-- The shared data that the UDM returns have an identifier that `shared-data-ids` lists, or, when one piece is read, the one in the URI. -/
abbrev sharedDataReturnedAreThoseNamed : Rule (AmfSent "shared data returned are those named") where
  sources := [⟨"29.503", "6.1.3.15.1"⟩, ⟨"29.503", "6.1.3.15.3.1"⟩, ⟨"29.503", "6.1.3.29.1"⟩, ⟨"29.503", "6.1.3.29.2"⟩, ⟨"29.503", "6.1.3.29.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getSharedDataSet, .getSharedData] && x.byNf
  demands x := if isAbout x [.getSharedDataSet] then x.json.items.all fun j => (sharedAlready x).contains (textIn j "sharedDataId") else (sdmIdentityIn x.request.path) == some (textIn x.json "sharedDataId")
  respected := { sent := sdmAnswer .getSharedDataSet 200 "[{\"sharedDataId\":\"12345-a\",\"sharedAmData\":{}}]" (query := some "shared-data-ids=12345-a") }
  broken := { sent := sdmAnswer .getSharedDataSet 200 "[{\"sharedDataId\":\"12345-a\",\"sharedAmData\":{}}]" (query := some "shared-data-ids=12345-b") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataReturnedAreThoseNamed.watch : Watch sharedDataReturnedAreThoseNamed where read := amfMessages "shared data returned are those named"

/-! ## Identifiers of UEs and groups -/

/-- The request translates SUPIs: the URI has one, or `supi-list` is there. It translates GPSIs: the URI has one, or `gpsi-list` is there. -/
def startsFromSupi {a : String} (x : AmfSent a) : Bool := if isAbout x [.translateId] then (sdmIdentityIn x.request.path).any (fun i => outline.fitsType "Supi" (.string (percentDecode i)) && !outline.fitsType "Gpsi" (.string (percentDecode i))) else isAbout x [.getMultipleIds] && hasParameter x "supi-list"
def startsFromGpsi {a : String} (x : AmfSent a) : Bool := isAbout x [.translateId] && (sdmIdentityIn x.request.path).any fun i => outline.fitsType "Gpsi" (.string (percentDecode i)) && !outline.fitsType "Supi" (.string (percentDecode i))
/-- What the consumer has to tell of the application, when it knows it: the parameter, and the circumstance. -/
def applicationParameters : List (String × String) := [("app-port-id", "the application port identity is available"), ("mtc-provider-info", "the information on the MTC provider is available")]
def manySupis : String := feature "MultiSupiToGpsiTranslation"

/-- A request that turns a SUPI, or the SUPIs of `supi-list`, into a GPSI has `app-port-id` when the application port identity is available, and `mtc-provider-info` when the information on the MTC provider is available (`applicationParameters`). -/
abbrev supiComesWithItsApplication : Rule (AmfSent "supi comes with its application") where
  sources := [⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩]
  strength := .must
  actors := ["NEF", "TSCTSF"]
  applies x := asksFor x [.translateId, .getMultipleIds] && x.byNf && startsFromSupi x && applicationParameters.any (x.is ·.2)
  demands x := applicationParameters.all fun (p, c) => !x.is c || hasParameter x p
  respected := { sent := sdmAsk .translateId (query := some "app-port-id=%7B%22destinationPort%22%3A765%7D"), told := [("the application port identity is available", true)] }
  broken := { sent := sdmAsk .translateId, told := [("the application port identity is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiComesWithItsApplication.watch : Watch supiComesWithItsApplication where read := amfMessages "supi comes with its application"

/-- A request that turns a SUPI, or the SUPIs of `supi-list`, into a GPSI may say with `requested-gpsi-type` which type of GPSI it wants. -/
abbrev gpsiTypeMayBeAskedFor : Rule (AmfSent "gpsi type may be asked for") where
  sources := [⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩]
  strength := .may
  actors := ["NEF", "TSCTSF"]
  applies x := asksFor x [.translateId, .getMultipleIds] && x.byNf && startsFromSupi x
  demands x := hasParameter x "requested-gpsi-type"
  respected := { sent := sdmAsk .translateId (query := some "requested-gpsi-type=MSISDN") }
  broken := { sent := sdmAsk .translateId }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpsiTypeMayBeAskedFor.watch : Watch gpsiTypeMayBeAskedFor where read := amfMessages "gpsi type may be asked for"

/-- A request that turns a GPSI into a SUPI should not have `requested-gpsi-type`. -/
abbrev gpsiTypeIsNotAskedForOfAGpsi : Rule (AmfSent "gpsi type is not asked for of a gpsi") where
  sources := [⟨"29.503", "6.1.3.12.3.1"⟩]
  strength := .should
  actors := ["NEF"]
  applies x := asksFor x [.translateId] && x.byNf && startsFromGpsi x
  demands x := !hasParameter x "requested-gpsi-type"
  respected := { sent := sdmAsk .translateId (i := "msisdn-33612345678") }
  broken := { sent := sdmAsk .translateId (query := some "requested-gpsi-type=EXT_ID") (i := "msisdn-33612345678") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpsiTypeIsNotAskedForOfAGpsi.watch : Watch gpsiTypeIsNotAskedForOfAGpsi where read := amfMessages "gpsi type is not asked for of a gpsi"

/-- What the UDM returns beside the SUPI. -/
def otherGpsi : List UdmDuty := [⟨["UDM"], "returns the GPSI of the type that the URI does not use", [["the request for a translation names the UE by its GPSI", "the UE has a GPSI of the other type"]]⟩]

/-- When the URI of a request for a translation has a GPSI, the UDM returns the GPSI of the type that the URI does not use, if the UE has one (`otherGpsi`). -/
abbrev otherGpsiIsReturned : Rule (AmfDeed "other gpsi is returned") where
  sources := [⟨"29.503", "6.1.3.12.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := dueIn otherGpsi x
  demands x := x.done
  respected := { nfType := "UDM", deed := "returns the GPSI of the type that the URI does not use", told := [("the request for a translation names the UE by its GPSI", true), ("the UE has a GPSI of the other type", true)], done := true }
  broken := { nfType := "UDM", deed := "returns the GPSI of the type that the URI does not use", told := [("the request for a translation names the UE by its GPSI", true), ("the UE has a GPSI of the other type", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherGpsiIsReturned.watch : Watch otherGpsiIsReturned where read := amfDeeds "other gpsi is returned"

/-- A request for the identifiers of several UEs has `gpsi-list` or `supi-list`, and not both: one of them excludes the other, and `gpsi-list` has to be there without `supi-list`. -/
abbrev gpsisOrSupisAreNamed : Rule (AmfSent "gpsis or supis are named") where
  sources := [⟨"29.503", "6.1.3.33.3.1"⟩]
  strength := .must
  actors := ["TSCTSF", "NEF"]
  applies x := asksFor x [.getMultipleIds] && x.byNf
  demands x := hasParameter x "gpsi-list" != hasParameter x "supi-list"
  respected := { sent := sdmAsk .getMultipleIds (query := some "gpsi-list=msisdn-33612345678") }
  broken := { sent := sdmAsk .getMultipleIds (query := some "gpsi-list=msisdn-33612345678&supi-list=imsi-123450000000001") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gpsisOrSupisAreNamed.watch : Watch gpsisOrSupisAreNamed where read := amfMessages "gpsis or supis are named"

/-- Without the feature MultiSupiToGpsiTranslation, a request for the identifiers of several UEs has `gpsi-list`, and none of the parameters that belong to the feature: `supi-list`, `app-port-id`, `mtc-provider-info` and `requested-gpsi-type`. -/
abbrev supiListNeedsItsFeature : Rule (AmfSent "supi list needs its feature") where
  sources := [⟨"29.503", "6.1.3.33.3.1"⟩]
  strength := .must
  actors := ["TSCTSF", "NEF"]
  applies x := asksFor x [.getMultipleIds] && x.byNf && x.isNot manySupis
  demands x := hasParameter x "gpsi-list" && !["supi-list", "app-port-id", "mtc-provider-info", "requested-gpsi-type"].any (hasParameter x)
  respected := { sent := sdmAsk .getMultipleIds (query := some "gpsi-list=msisdn-33612345678"), told := [(manySupis, false)] }
  broken := { sent := sdmAsk .getMultipleIds (query := some "supi-list=imsi-123450000000001"), told := [(manySupis, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiListNeedsItsFeature.watch : Watch supiListNeedsItsFeature where read := amfMessages "supi list needs its feature"

/-- A request for group identifiers names the group by `ext-group-id` or by `int-group-id`. Whether it may have both is not clear in the text, and is left open. -/
abbrev aGroupIsNamed : Rule (AmfSent "a group is named") where
  sources := [⟨"29.503", "6.1.3.20.3.1"⟩]
  strength := .must
  actors := ["NEF", "GMLC", "TSCTSF"]
  applies x := asksFor x [.getGroupIds] && x.byNf
  demands x := hasParameter x "ext-group-id" || hasParameter x "int-group-id"
  respected := { sent := sdmAsk .getGroupIds (query := some "ext-group-id=extgroupid-g1@example.com") }
  broken := { sent := sdmAsk .getGroupIds (query := some "ue-id-ind=true") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def aGroupIsNamed.watch : Watch aGroupIsNamed where read := amfMessages "a group is named"

/-- When a request for group identifiers has `ue-id-ind`, its value is true if the identifiers of the UEs are required, and false if they are not. When they are required, the parameter is there, since its absence says false. -/
abbrev membersAreAskedForTruly : Rule (AmfSent "members are asked for truly") where
  sources := [⟨"29.503", "6.1.3.20.3.1"⟩]
  strength := .must
  actors := ["NEF", "GMLC", "TSCTSF"]
  applies x := asksFor x [.getGroupIds] && x.byNf && (x.is "the UE identifiers of the group are required" || x.isNot "the UE identifiers of the group are required")
  demands x := if x.is "the UE identifiers of the group are required" then asks x "ue-id-ind" == ["true"] else asks x "ue-id-ind" == ["false"] || !hasParameter x "ue-id-ind"
  respected := { sent := sdmAsk .getGroupIds (query := some "ext-group-id=extgroupid-g1@example.com&ue-id-ind=true"), told := [("the UE identifiers of the group are required", true)] }
  broken := { sent := sdmAsk .getGroupIds (query := some "ext-group-id=extgroupid-g1@example.com"), told := [("the UE identifiers of the group are required", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def membersAreAskedForTruly.watch : Watch membersAreAskedForTruly where read := amfMessages "members are asked for truly"

/-- When `ue-id-ind` is true, the UDM returns the identifiers of the UEs of the group, if the group has any. -/
abbrev membersAreReturnedWhenAskedFor : Rule (AmfSent "members are returned when asked for") where
  sources := [⟨"29.503", "6.1.3.20.3.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := grants x [.getGroupIds] && x.byNf && asks x "ue-id-ind" == ["true"] && !x.isNot "the group has UEs"
  demands x := x.json.has "ueIdList"
  respected := { sent := sdmAnswer .getGroupIds 200 "{\"ueIdList\":[{\"supi\":\"imsi-123450000000001\"}]}" (query := some "ext-group-id=extgroupid-g1@example.com&ue-id-ind=true") }
  broken := { sent := sdmAnswer .getGroupIds 200 "{\"intGroupId\":\"0a0b0c0d-123-45-0a0b\"}" (query := some "ext-group-id=extgroupid-g1@example.com&ue-id-ind=true") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def membersAreReturnedWhenAskedFor.watch : Watch membersAreReturnedWhenAskedFor where read := amfMessages "members are returned when asked for"

/-- A request to translate an identifier, or for the identifiers of a group or of several UEs, that has no `af-id` may be answered without any further authorization of the AF. `about`: the operation. -/
abbrev requestWithoutAfNeedsNoAuthorization : Rule (AmfDeed "request without af needs no authorization") where
  sources := [⟨"29.503", "6.1.3.12.3.1"⟩, ⟨"29.503", "6.1.3.20.3.1"⟩, ⟨"29.503", "6.1.3.33.3.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.isNf && x.nfType == "UDM" && x.deed == "answers a request without af-id without an authorization of the AF" && [SdmOp.translateId, .getGroupIds, .getMultipleIds].any (·.name == x.about)
  demands x := x.done
  respected := { nfType := "UDM", deed := "answers a request without af-id without an authorization of the AF", about := "translate an identifier", done := true }
  broken := { nfType := "UDM", deed := "answers a request without af-id without an authorization of the AF", about := "translate an identifier", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestWithoutAfNeedsNoAuthorization.watch : Watch requestWithoutAfNeedsNoAuthorization where read := amfDeeds "request without af needs no authorization"

/-! ## The subjects -/

def sdmParametersSubject : Subject where
  title := "5G UDM subscriber data: the parameters of the queries"
  members := [⟨sdmParametersHaveTheirForm.watch⟩, ⟨dataSetsAndSharedDataAreNamed.watch⟩, ⟨sdmParametersAreSupported.watch⟩, ⟨parametersGoWithTheirDataSets.watch⟩, ⟨dataSetsMayBeNarrowed.watch⟩,
    ⟨dnnOfAQueryHasNoOperator.watch⟩, ⟨snpnIsNamedForSmsData.watch⟩, ⟨disasterRoamingIsToldTruly.watch⟩, ⟨missingParameterHasItsDefault.watch⟩]
  scenario := courseOfAmfMessage 1 sdmParametersHaveTheirForm.respected ++ courseOfAmfMessage 2 dataSetsAndSharedDataAreNamed.respected ++ courseOfAmfDeed 3 sdmParametersAreSupported.respected ++
    courseOfAmfMessage 4 parametersGoWithTheirDataSets.respected ++ courseOfAmfMessage 5 dataSetsMayBeNarrowed.respected ++ courseOfAmfMessage 6 dnnOfAQueryHasNoOperator.respected ++
    courseOfAmfMessage 7 snpnIsNamedForSmsData.respected ++ courseOfAmfMessage 8 disasterRoamingIsToldTruly.respected ++ courseOfAmfDeed 9 missingParameterHasItsDefault.respected
  together := Or.inr (by decide +kernel)

def sdmSelectionSubject : Subject where
  title := "5G UDM subscriber data: network, UE and slice of the data"
  members := [⟨dataAreForTheNetworkAskedFor.watch⟩, ⟨dataAreThoseOfTheUeAskedFor.watch⟩, ⟨dataSetsAskedForAreReturned.watch⟩, ⟨smDataAreForTheSliceAskedFor.watch⟩, ⟨smDataAreForTheDnnAskedFor.watch⟩,
    ⟨allConfigurationsAskedForAreReturned.watch⟩, ⟨adjacentRestrictionsAreForThoseNamed.watch⟩, ⟨adjacentRestrictionsMayBeReturned.watch⟩, ⟨networkMayTellWhetherEpcIsRestricted.watch⟩,
    ⟨networkOfSmfDataHasNoOtherUse.watch⟩]
  scenario := courseOfAmfMessage 1 dataAreForTheNetworkAskedFor.respected ++ courseOfAmfMessage 2 dataAreThoseOfTheUeAskedFor.respected ++ courseOfAmfMessage 3 dataSetsAskedForAreReturned.respected ++
    courseOfAmfMessage 4 smDataAreForTheSliceAskedFor.respected ++ courseOfAmfMessage 5 smDataAreForTheDnnAskedFor.respected ++
    courseOfAmfMessage 6 allConfigurationsAskedForAreReturned.respected ++ courseOfAmfMessage 7 adjacentRestrictionsAreForThoseNamed.respected ++
    courseOfAmfMessage 8 adjacentRestrictionsMayBeReturned.respected ++ courseOfAmfDeed 9 networkMayTellWhetherEpcIsRestricted.respected ++
    courseOfAmfDeed 10 networkOfSmfDataHasNoOtherUse.respected
  together := Or.inr (by decide +kernel)

def sdmSharedDataQueriesSubject : Subject where
  title := "5G UDM subscriber data: shared data in the queries"
  members := [⟨sharedDataAtTheConsumerAreNamed.watch⟩, ⟨sharedDataAreNotConveyedUnasked.watch⟩, ⟨allSharedDataMayBeConveyed.watch⟩, ⟨sharedDataReturnedAreThoseNamed.watch⟩]
  scenario := courseOfAmfMessage 1 sharedDataAtTheConsumerAreNamed.respected ++ courseOfAmfMessage 2 sharedDataAreNotConveyedUnasked.respected ++ courseOfAmfMessage 3 allSharedDataMayBeConveyed.respected ++
    courseOfAmfMessage 4 sharedDataReturnedAreThoseNamed.respected
  together := Or.inr (by decide +kernel)

def sdmIdentifierQueriesSubject : Subject where
  title := "5G UDM subscriber data: identifiers of UEs and groups in the queries"
  members := [⟨supiComesWithItsApplication.watch⟩, ⟨gpsiTypeMayBeAskedFor.watch⟩, ⟨gpsiTypeIsNotAskedForOfAGpsi.watch⟩, ⟨otherGpsiIsReturned.watch⟩, ⟨gpsisOrSupisAreNamed.watch⟩,
    ⟨supiListNeedsItsFeature.watch⟩, ⟨aGroupIsNamed.watch⟩, ⟨membersAreAskedForTruly.watch⟩, ⟨membersAreReturnedWhenAskedFor.watch⟩, ⟨requestWithoutAfNeedsNoAuthorization.watch⟩]
  scenario := courseOfAmfMessage 1 supiComesWithItsApplication.respected ++ courseOfAmfMessage 2 gpsiTypeMayBeAskedFor.respected ++ courseOfAmfMessage 3 gpsiTypeIsNotAskedForOfAGpsi.respected ++
    courseOfAmfDeed 4 otherGpsiIsReturned.respected ++ courseOfAmfMessage 5 gpsisOrSupisAreNamed.respected ++ courseOfAmfMessage 6 supiListNeedsItsFeature.respected ++
    courseOfAmfMessage 7 aGroupIsNamed.respected ++ courseOfAmfMessage 8 membersAreAskedForTruly.respected ++ courseOfAmfMessage 9 membersAreReturnedWhenAskedFor.respected ++
    courseOfAmfDeed 10 requestWithoutAfNeedsNoAuthorization.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
