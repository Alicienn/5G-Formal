import FiveG.Http
/-! 24.560: AimlModelInfo, what is said of an AI/ML model. -/
namespace FiveG.Aiml

/-- A value sent where an AimlModelInfo is expected, before any check.
From: 24.560 6.8.6.2.7
Also: AimlModelInfo -/
structure ModelInfo where
  json : Json

/-- The values of AimlModelType, 24.560 6.3.6.3.4. -/
def modelTypes : List String := ["DECISION_TREE", "LINEAR_REGRESSION", "NEURAL_NETWORK", "OTHER_MODEL_TYPE"]

/-- EndPoint, 29.558 8.1.5.2.5: exactly one way to address the server. -/
def isEndPoint (j : Json) : Bool :=
  j.isObject && j.atMostOne "fqdn" Json.isString && j.atMostOne "uri" Json.isString
  && j.atMostOne "ipv4Addrs" (Json.isArrayOf Json.isString) && j.atMostOne "ipv6Addrs" (Json.isArrayOf Json.isString)
  && (["fqdn", "uri", "ipv4Addrs", "ipv6Addrs"].filter j.has).length == 1

/-- MLModel, 29.482 6.2.1.6.2.4. The structured types inside it are only known to be objects here: their own clauses say the rest. -/
def isMlModel (j : Json) : Bool :=
  j.isObject && j.one "mlModelId" Json.isString && j.atMostOne "adaeAnalyticsId" Json.isString
  && j.atMostOne "mlModelSize" (fun v => v.integer?.any (0 ≤ ·)) && j.atMostOne "mlModelSrcId" Json.isString
  && j.atMostOne "valServiceIds" (Json.isArrayOf Json.isString)
  && j.atMostOne "domain" (Json.isOneOf ["SPEECH_RECOGNITION", "IMAGE_RECOGNITION", "IMAGE_PROCESSING", "LOCATION_PREDICTION", "CUSTOM"])
  && j.atMostOne "customDomain" Json.isString
  && (!j.has "customDomain" || j.one "domain" (Json.isOneOf ["CUSTOM"]))
  && j.atMostOne "vendors" (Json.isArrayOf Json.isString) && j.atMostOne "interopInfo" Json.isString
  && j.atMostOne "phaseInfo" Json.isObject && j.atMostOne "storeDiscReqs" Json.isObject && j.atMostOne "usageReqs" Json.isObject
  && ["vendors", "interopInfo", "phaseInfo", "storeDiscReqs"].any j.has

/-- MLModelProfile, 29.482 6.2.1.6.2.3. -/
def isMlModelProfile (j : Json) : Bool :=
  j.isObject && j.atMostOne "mlModelProfId" Json.isString && j.atMostOne "aimleServId" Json.isString && j.atMostOne "aimleRepId" Json.isString
  && j.one "mlModelInfo" isMlModel && j.atMostOne "mlModelUri" isEndPoint

/-- Where a capture shows one: in `modelInfo.aimlModels` of a request of Aimlec_MLModTngCapEva (24.560 6.8.6.2.2 and 6.8.6.2.4),
and in `mlModelList[].mlModelInfo` of a response of Aimles_UeTLModelSelectionAssistance (6.9.6.2.3 and 6.9.6.2.5). -/
def readModelInfos (es : List Event) : List (Nat × ModelInfo) :=
  (Http.exchanges es).flatMap fun x =>
    if x.request.path.contains "aimlec-ml-mtce" then
      (((x.request.json.values "modelInfo").flatMap (·.values "aimlModels")).flatMap Json.items).map fun j => (x.number, ⟨j⟩)
    else if x.request.path.contains "aimles-ue-tl-msa" then
      match x.answer with
      | some (m, r) => (((r.json.values "mlModelList").flatMap Json.items).flatMap (·.values "mlModelInfo")).map fun j => (m, ⟨j⟩)
      | none => []
    else []

def aProfile : Json := .object [("mlModelInfo", .object [("mlModelId", .string "m1"), ("interopInfo", .string "onnx")])]
def fullInfo : ModelInfo := ⟨.object [("aimlModelType", .string "NEURAL_NETWORK"), ("mlModelProf", aProfile)]⟩

/-- It is a structured type: a JSON object. -/
abbrev modelInfoIsObject : Rule ModelInfo where
  sources := [⟨"24.560", "6.8.6.2.7"⟩]
  strength := .must
  actors := ["any"]
  applies _ := True
  demands i := i.json.isObject
  respected := fullInfo
  broken := ⟨.string "NEURAL_NETWORK"⟩
  respected_ok := by decide
  broken_ok := by decide
def modelInfoIsObject.watch : Watch modelInfoIsObject where read := readModelInfos

/-- aimlModelType, 0..1, one of the values of AimlModelType. -/
abbrev modelTypeValue : Rule ModelInfo where
  sources := [⟨"24.560", "6.8.6.2.7"⟩, ⟨"24.560", "6.3.6.3.4"⟩]
  strength := .must
  actors := ["any"]
  applies i := i.json.has "aimlModelType"
  demands i := i.json.one "aimlModelType" (Json.isOneOf modelTypes)
  respected := fullInfo
  broken := ⟨.object [("aimlModelType", .string "neural network")]⟩
  respected_ok := by decide
  broken_ok := by decide
def modelTypeValue.watch : Watch modelTypeValue where read := readModelInfos

/-- mlModelProf, 0..1, an MLModelProfile. -/
abbrev modelProfileValue : Rule ModelInfo where
  sources := [⟨"24.560", "6.8.6.2.7"⟩]
  strength := .must
  actors := ["any"]
  applies i := i.json.has "mlModelProf"
  demands i := i.json.one "mlModelProf" isMlModelProfile
  respected := fullInfo
  broken := ⟨.object [("mlModelProf", .object [("mlModelProfId", .string "p1")])]⟩
  respected_ok := by decide
  broken_ok := by decide
def modelProfileValue.watch : Watch modelProfileValue where read := readModelInfos

/-- aimlModelType is optional: it may be given. -/
abbrev mayGiveModelType : Rule ModelInfo where
  sources := [⟨"24.560", "6.8.6.2.7"⟩]
  strength := .may
  actors := ["any"]
  applies _ := True
  demands i := i.json.has "aimlModelType"
  respected := fullInfo
  broken := ⟨.object [("mlModelProf", aProfile)]⟩
  respected_ok := by decide
  broken_ok := by decide
def mayGiveModelType.watch : Watch mayGiveModelType where read := readModelInfos

/-- mlModelProf is optional: it may be given. -/
abbrev mayGiveModelProfile : Rule ModelInfo where
  sources := [⟨"24.560", "6.8.6.2.7"⟩]
  strength := .may
  actors := ["any"]
  applies _ := True
  demands i := i.json.has "mlModelProf"
  respected := fullInfo
  broken := ⟨.object [("aimlModelType", .string "NEURAL_NETWORK")]⟩
  respected_ok := by decide
  broken_ok := by decide
def mayGiveModelProfile.watch : Watch mayGiveModelProfile where read := readModelInfos

def modelInfoScenario : List Event := [
  Http.write 1 "server" "client" "POST /aimlec-ml-mtce/v1/request HTTP/1.1\r\nHost: client\r\nContent-Type: application/json"
    "{\"aimleServerId\":\"s1\",\"modelInfo\":{\"aimlModels\":[{\"aimlModelType\":\"NEURAL_NETWORK\",\"mlModelProf\":{\"mlModelInfo\":{\"mlModelId\":\"m1\",\"interopInfo\":\"onnx\"}}}]}}",
  Http.write 2 "client" "server" "HTTP/1.1 200 OK\r\nContent-Type: application/json" "{\"capEvalOut\":\"ABILITY_TO_JOIN\",\"testResult\":\"ok\"}"]

def modelInfoType : Subject where
  title := "AIMLE: what is said of an AI/ML model"
  members := [⟨modelInfoIsObject.watch⟩, ⟨modelTypeValue.watch⟩, ⟨modelProfileValue.watch⟩, ⟨mayGiveModelType.watch⟩, ⟨mayGiveModelProfile.watch⟩]
  scenario := modelInfoScenario
  together := Or.inr (by decide +kernel)

end FiveG.Aiml
