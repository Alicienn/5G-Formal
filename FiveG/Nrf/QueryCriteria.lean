import FiveG.Nrf.QueryTable

/-! When a registered profile matches a query parameter of a discovery request (29.510 6.2.3.2.3.1, with the meaning of the attributes of the profile in 6.1.6.2): `queryCriteria` for the parameters that select, `firstChoices` for those that only give a first choice, which the NRF has to take if there is one, and `preferenceCriteria` for the other preferences.
A judgement is `some true` or `some false`, and `none` when the profile or this file does not tell, for example for a range given by a pattern. A rule accuses a node only on a sure judgement. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Judgements -/

/-- Whether a profile matches: surely, surely not, or not known.
From: none, a way to read what is known of a profile -/
abbrev Judgement := Option Bool
/-- Surely true if one is, surely false if all are. -/
def oneOf (l : List Judgement) : Judgement := if l.contains (some true) then some true else if l.contains none then none else some false
/-- Surely true if all are, surely false if one is. -/
def allOf (l : List Judgement) : Judgement := if l.contains (some false) then some false else if l.contains none then none else some true

/-! ## Attributes of a profile -/

/-- The values of an attribute, those of an array one by one. An attribute `smfInfo` is also read in the map `smfInfoList`, and so on for every name. -/
def valuesAt (j : Json) (name : String) : List Json :=
  ((j.values name).flatMap fun | .array l => l | v => [v]) ++ (j.values (name ++ "List")).flatMap fun | .object l => l.map (·.2) | _ => []
/-- The values at the end of a path of attributes. -/
def reached : List String → Json → List Json
  | [], j => [j]
  | n :: path, j => (valuesAt j n).flatMap (reached path)
def reachedBy (paths : List (List String)) (profile : Json) : List Json := paths.flatMap (reached · profile)
def servicesHeld (profile : Json) : List Json := elementsAt profile "nfServices" ++ elementsAt profile "nfServiceList"
def servicesNamed (profile : Json) (name : String) : List Json := (servicesHeld profile).filter fun s => textAt s "serviceName" == some name

/-! ## Comparisons -/

/-- The same JSON value; for two texts, upper and lower case are the same. -/
def equalValues (a b : Json) : Bool := match a.string?, b.string? with | some s, some t => sameText s t | _, _ => a.same b
/-- SST and SD are both the same. An S-NSSAI without SD is not the same as one with an SD. -/
def sameSlice (a b : Json) : Bool :=
  let sd (j : Json) : Option String := (textAt j "sd").map fun s => String.ofList (s.toList.map Char.toLower)
  (a.values "sst").filterMap Json.integer? == (b.values "sst").filterMap Json.integer? && sd a == sd b
/-- A number with the count of its digits. Two numbers are only compared when the count is the same. -/
def digitsAs (number : List Char → Option Nat) (s : String) : Option (Nat × Nat) := (number s.toList).map (s.toList.length, ·)
/-- The number in an identity: what follows the last hyphen, as in `imsi-123450000000001`. -/
def identityNumber (s : String) : Option (Nat × Nat) := digitsAs decimalNumber ((Http.pieces '-' s.toList []).getLast?.getD "")
def ipv4Number (s : String) : Option (Nat × Nat) := match (Http.pieces '.' s.toList []).map fun p => decimalNumber p.toList with
  | [some a, some b, some c, some d] => some (4, ((a * 256 + b) * 256 + c) * 256 + d)
  | _ => none
/-- The value is between the start and the end of a range. A range given by a pattern is not judged. -/
def inRange (number : String → Option (Nat × Nat)) (value : String) (range : Json) : Judgement := match textAt range "start", textAt range "end" with
  | some s, some e => match number value, number s, number e with | some v, some a, some b => some (v.1 == a.1 && v.1 == b.1 && a.2 ≤ v.2 && v.2 ≤ b.2) | _, _, _ => some false
  | _, _ => none
/-- The TAI is in the range: the same PLMN, or SNPN, and the TAC in one of its ranges. -/
def taiInRange (tai range : Json) : Judgement :=
  if !((range.values "plmnId").any fun p => (tai.values "plmnId").any p.same) || (textAt range "nid").map String.toList != (textAt tai "nid").map String.toList then some false
  else oneOf ((elementsAt range "tacRangeList").map fun r => inRange (digitsAs hexNumber) ((textAt tai "tac").getD "") r)
/-- Every feature of `wanted` is set in `offered`, two texts of SupportedFeatures. -/
def hasAllFeatures (wanted offered : String) : Bool := (featureBits wanted).all (hasFeature offered ·)
where featureBits (mask : String) : List Nat := ((List.range (4 * mask.toList.length)).map (· + 1)).filter (hasFeature mask ·)
/-- The same for PFCP features, whose text begins with the first octet. -/
def hasAllPfcpFeatures (wanted offered : String) : Bool :=
  (List.range wanted.toList.length).all fun i => match hexDigit (wanted.toList[i]?.getD '0'), hexDigit (offered.toList[i]?.getD '0') with | some w, some o => (List.range 4).all fun b => !w.testBit b || o.testBit b | _, _ => false
/-- The DNN of the query matches that of a profile: the same Network Identifier, and the same Operator Identifier or none; or an Operator Identifier in that of the profile only; or one in the query only, which is then that of a PLMN of the NF. "*" stands for any DNN. -/
def dnnMatches (profile : Json) (asked registered : String) : Judgement :=
  let a := dnnParts asked
  let r := dnnParts registered
  if registered == "*" then some true else if a.network != r.network then some false
  else match a.operator, r.operator with
    | some x, some y => some (x == y)
    | none, _ => some true
    | some x, none => if profile.has "plmnList" then some ((elementsAt profile "plmnList").any fun p => operatorIdentifier ((textAt p "mcc").getD "") ((textAt p "mnc").getD "") == x) else none

/-! ## Forms of criteria -/

/-- How a value of a query parameter is judged against a profile. The query is there for the parameters that are read together.
From: none, the form of the criteria of this file -/
abbrev Judge := List (String × String) → String → Json → Judgement
/-- What the absence of an attribute means: the NF serves any value, it serves none, or it is not known.
From: 29.510 6.1.6.2.2 -/
inductive Absence where | any | none | unknown
deriving DecidableEq
def Absence.judgement : Absence → Judgement | .any => some true | .none => some false | .unknown => Option.none
/-- At least one item of the value is at one of these paths of the profile. -/
def oneAt (absent : Absence) (paths : List (List String)) : Judge := fun _ v p =>
  if (reachedBy paths p).isEmpty then absent.judgement else some ((itemsOf v).any fun i => (reachedBy paths p).any (equalValues i))
/-- Every item of the value is at one of these paths of the profile. -/
def allAt (absent : Absence) (paths : List (List String)) : Judge := fun _ v p =>
  if (reachedBy paths p).isEmpty then absent.judgement else some ((itemsOf v).all fun i => (reachedBy paths p).any (equalValues i))
/-- The value is in one of the ranges at these paths. -/
def inRangesAt (number : String → Option (Nat × Nat)) (absent : Absence) (paths : List (List String)) : Judge := fun _ v p =>
  if (reachedBy paths p).isEmpty then absent.judgement else oneOf ((reachedBy paths p).map (inRange number v))
def isSet (paths : List (List String)) (p : Json) : Bool := (reachedBy paths p).any fun | .bool b => b | _ => false
/-- true: the NF has this capability; false: it has not. -/
def capability (paths : List (List String)) : Judge := fun _ v p => some (isSet paths p == (v == "true"))
/-- true: the NF has this capability; false: as if the parameter was not there. -/
def capabilityIfTrue (paths : List (List String)) : Judge := fun _ v p => some (v != "true" || isSet paths p)
/-- Every capability that is true in the value is true in the object at this path. -/
def capabilitiesAt (path : List String) : Judge := fun _ v p => some ((reached path p).any fun o => (entriesOf (valueOf v)).all fun (n, j) => (match j with | .bool true => isTrue o n | _ => true))
def taiServed (paths : List String) (tai p : Json) : Judgement :=
  let at_ (last : String) : List Json := reachedBy (paths.map ([·, last])) p
  if (at_ "taiList").isEmpty && (at_ "taiRangeList").isEmpty then some true else oneOf (((at_ "taiList").map fun t => some (t.same tai)) ++ (at_ "taiRangeList").map (taiInRange tai))

def taiHolders : List String := ["amfInfo", "smfInfo", "upfInfo", "nefInfo", "nwdafInfo", "mfafInfo", "dccfInfo", "mbSmfInfo", "mbUpfInfo", "trustAfInfo"]
/-- The S-NSSAIs that a profile, or a service, lists: for the PLMNs of the query when there is a list for each PLMN, which then prevails. -/
def slicesOf (query : List (String × String)) (holder : Json) : List Json :=
  let plmns := (query.filter (·.1 == "target-plmn-list")).flatMap fun q => itemsOf q.2
  if holder.has "perPlmnSnssaiList" then ((elementsAt holder "perPlmnSnssaiList").filter fun e => plmns.isEmpty || (e.values "plmnId").any fun p => plmns.any p.same).flatMap (elementsAt · "sNssaiList") else elementsAt holder "sNssais"
def sliceHolders (p : Json) : List Json := (p :: servicesHeld p).filter fun h => h.has "sNssais" || h.has "perPlmnSnssaiList"
def judgeSlices : Judge := fun q v p => if (sliceHolders p).isEmpty then some true else some ((sliceHolders p).any fun h => (slicesOf q h).any fun s => (itemsOf v).any (sameSlice s))
def judgePlmnSlices : Judge := fun _ v p => if (sliceHolders p).isEmpty then some true else
  if !(sliceHolders p).any fun h => h.has "perPlmnSnssaiList" then none else
  some ((itemsOf v).any fun e => (sliceHolders p).any fun h => (elementsAt h "perPlmnSnssaiList").any fun r => (r.values "plmnId").any (fun m => (e.values "plmnId").any m.same) && (elementsAt r "sNssaiList").any fun s => (elementsAt e "sNssaiList").any (sameSlice s))
/-- Where the profiles of some NF types list their DNNs for each S-NSSAI. -/
def dnnTables : List (String × String × String) := [("smfInfo", "sNssaiSmfInfoList", "dnnSmfInfoList"), ("upfInfo", "sNssaiUpfInfoList", "dnnUpfInfoList"), ("easdfInfo", "sNssaiEasdfInfoList", "dnnEasdfInfoList"),
  ("mbUpfInfo", "sNssaiMbUpfInfoList", "dnnUpfInfoList"), ("mbSmfInfo", "sNssaiInfo", "dnnInfoList"), ("tsctsfInfo", "sNssaiInfo", "dnnInfoList")]
/-- The entries for the DNNs of the S-NSSAIs of the query, or of every S-NSSAI if it has none. -/
def dnnEntries (query : List (String × String)) (p : Json) : List Json :=
  let asked := (query.filter (·.1 == "snssais")).flatMap fun q => itemsOf q.2
  dnnTables.flatMap fun (info, slices, dnns) => ((reached [info, slices] p).filter fun e => asked.isEmpty || (e.values "sNssai").any fun s => asked.any (sameSlice s)).flatMap (valuesAt · dnns)
def judgeDnn : Judge := fun q v p =>
  let plain := (reachedBy [["pcfInfo", "dnnList"], ["bsfInfo", "dnnList"], ["pcscfInfo", "dnnList"]] p).filterMap Json.string?
  if plain.isEmpty && (dnnTables.all fun (info, slices, _) => (reached [info, slices] p).isEmpty) then none else oneOf ((plain ++ (dnnEntries q p).filterMap (textAt · "dnn")).map (dnnMatches p v))
/-- An attribute of the entry for the DNN of the query. -/
def atDnn (name : String) : Judge := fun q v p =>
  let entries := (dnnEntries q p).filter fun e => q.all fun (n, d) => n != "dnn" || (textAt e "dnn").any fun r => dnnMatches p d r == some true
  if (entries.flatMap (valuesAt · name)).isEmpty then none else some ((itemsOf v).any fun i => (entries.flatMap (valuesAt · name)).any (equalValues i))
/-- For a UPF: the private addresses of the IP domain if the query has one, otherwise the addresses of the UEs or those that a NAT gives them. For a BSF or a P-CSCF: the addresses that it serves. -/
def judgeIpv4 : Judge := fun q v p =>
  let entries := reached ["upfInfo", "sNssaiUpfInfoList", "dnnUpfInfoList"] p
  let domain := (q.filter (·.1 == "ip-domain")).map (·.2)
  let ranges := if !(reached ["upfInfo"] p).isEmpty then (if domain.isEmpty then entries.flatMap fun e => elementsAt e "ipv4AddressRanges" ++ elementsAt e "natedIpv4AddressRanges"
      else entries.flatMap fun e => (e.values "privateIpv4AddressRangesPerIpDomain").flatMap fun m => domain.flatMap (elementsAt m ·))
    else reachedBy [["bsfInfo", "ipv4AddressRanges"], ["pcscfInfo", "servedIpv4AddressRanges"]] p
  if ranges.isEmpty then (if (reached ["upfInfo"] p).isEmpty then none else some false) else oneOf (ranges.map (inRange ipv4Number v))
/-- One item in common, for each array of `asked`; the same value for what is not an array or an object. `skip`: attributes judged apart. -/
def sharesEach (skip : List String) : (fuel : Nat) → (asked offered : Json) → Bool
  | 0, _, _ => false
  | fuel + 1, .object l, o => l.all fun (n, v) => skip.contains n || (o.values n).any (sharesEach skip fuel v)
  | _ + 1, .array l, .array m => l.any fun i => m.any (equalValues i)
  | _ + 1, a, o => equalValues a o
/-- VFL information that a profile offers. -/
def vflOffers (p : Json) : List Json := reachedBy [["nwdafInfo", "mlAnalyticsList"], ["trustAfInfo", "vflInfo"], ["nefInfo", "unTrustAfInfoList", "vflInfo"]] p
/-- A server or a client is also one that is both. Feature IDs are only asked of a client. -/
def vflMatches (asked offered : Json) : Bool :=
  let wanted := (textAt asked "vflCapabilityType").toList ++ (if asked.has "featureIds" then ["VFL_CLIENT"] else [])
  sharesEach ["vflCapabilityType", "featureIds"] 4 asked offered && wanted.all (fun c => textAt offered "vflCapabilityType" == some c || textAt offered "vflCapabilityType" == some "VFL_SERVER_AND_CLIENT") &&
    (!asked.has "featureIds" || (elementsAt asked "featureIds").any fun f => (elementsAt offered "featureIds").any (equalValues f))
/-- The TMGI of the session is in a range of the MB-SMF, which serves the TAI of the query if it has one; or the session is one that the MB-SMF serves now, in the area session of the query if it has one. -/
def mbsServed (query : List (String × String)) (p session : Json) : Judgement :=
  let areas := (query.filter (·.1 == "area-session-id")).map (·.2)
  let tais := (query.filter (·.1 == "tai")).map fun q => valueOf q.2
  let inTmgiRange := (reached ["mbSmfInfo", "tmgiRange"] p).map fun r => if (session.values "tmgi").any fun t => (t.values "plmnId").any (fun m => (r.values "plmnId").any m.same) && (match textAt t "mbsServiceId", textAt r "mbsServiceIdStart", textAt r "mbsServiceIdEnd" with
      | some v, some a, some b => (match hexNumber v.toList, hexNumber a.toList, hexNumber b.toList with | some v, some a, some b => a ≤ v && v ≤ b | _, _, _ => false) | _, _, _ => false) then allOf (tais.map (taiServed ["mbSmfInfo"] · p)) else some false
  let current := ((reached ["mbSmfInfo", "mbsSession"] p).filter fun s => (s.values "mbsSessionId").any session.same).map fun s => if !areas.all fun a => (s.values "mbsAreaSessions").any fun m => (entriesOf m).any (·.1 == a) then some false
      else if tais.isEmpty || !s.has "mbsAreaSessions" then some true else none
  oneOf ((if areas.isEmpty then inTmgiRange else []) ++ current)
/-- An N3 termination of the query is one of those in the object. -/
def sharesEndpoint (asked offered : Json) : Bool := (entriesOf asked).any fun (n, v) => (offered.values n).any fun o => sharesEach [] 2 v o
def servedByAccess (own preferred : String) : Judge := fun _ v p => some ((reachedBy [["upfInfo", own], ["upfInfo", preferred]] p).any (sharesEndpoint (valueOf v)))
/-- Features of the services, each required from the service of the same rank in `service-names`. -/
def judgeFeatures : Judge := fun q v p =>
  let names := ((q.filter (·.1 == "service-names")).flatMap fun n => itemsOf n.2).filterMap Json.string?
  some ((names.zip ((itemsOf v).filterMap Json.string?)).any fun (n, f) => (servicesNamed p n).any fun s => hasAllFeatures f ((textAt s "supportedFeatures").getD "0"))

def defaultSubscriptions (last : String) : List (List String) := [[], ["nfServices"], ["nfService"]].map (· ++ ["defaultNotificationSubscriptions", last])

/-! ## The criteria -/

/-- A query parameter and how it is judged.
From: 29.510 6.2.3.2.3.1 -/
structure QueryCriterion where
  name : String
  judge : Judge

/-- The parameters that every profile returned has to match, one and all. Where the text lets other profiles be returned if none matches, the criterion admits these too, and `firstChoices` has the parameter as well. -/
def queryCriteria : List QueryCriterion := [
  ⟨"target-nf-type", oneAt .none [["nfType"]]⟩, ⟨"target-nf-instance-id", oneAt .none [["nfInstanceId"]]⟩, ⟨"target-nf-instance-id-list", oneAt .none [["nfInstanceId"]]⟩, ⟨"target-nf-fqdn", oneAt .none [["fqdn"]]⟩,
  ⟨"target-nf-set-id", oneAt .none [["nfSetIdList"]]⟩, ⟨"target-nf-service-set-id", fun q v p => if q.any (·.1 == "target-nf-set-id") then none else oneAt .none [["nfServices", "nfServiceSetIdList"], ["nfService", "nfServiceSetIdList"]] q v p⟩,
  ⟨"service-names", oneAt .none [["nfServices", "serviceName"], ["nfService", "serviceName"]]⟩, ⟨"required-features", judgeFeatures⟩, ⟨"supported-features", judgeFeatures⟩,
  ⟨"target-plmn-list", oneAt .unknown [["plmnList"]]⟩, ⟨"target-snpn", oneAt .unknown [["snpnList"]]⟩, ⟨"snssais", judgeSlices⟩, ⟨"plmn-specific-snssai-list", judgePlmnSlices⟩, ⟨"nsi-list", oneAt .any [["nsiList"]]⟩, ⟨"dnn", judgeDnn⟩,
  ⟨"ipv4-index", atDnn "ipv4IndexList"⟩, ⟨"ipv6-index", atDnn "ipv6IndexList"⟩, ⟨"dnai-list", oneAt .unknown [["smfInfo", "sNssaiSmfInfoList", "dnnSmfInfoList", "dnaiList"], ["upfInfo", "sNssaiUpfInfoList", "dnnUpfInfoList", "dnaiList"], ["easdfInfo", "sNssaiEasdfInfoList", "dnnEasdfInfoList", "dnaiList"], ["nefInfo", "dnaiList"]]⟩,
  ⟨"smf-serving-area", oneAt .unknown [["upfInfo", "smfServingArea"]]⟩, ⟨"mbsmf-serving-area", oneAt .unknown [["mbUpfInfo", "mbSmfServingArea"]]⟩,
  ⟨"tai", fun q v p => if q.any (·.1 == "mbs-session-id-list") then some true else taiServed taiHolders (valueOf v) p⟩,
  ⟨"tai-list", fun q v p => (if q.any (· == ("nf-tai-list-ind", "true")) then oneOf else allOf) ((itemsOf v).map (taiServed taiHolders · p))⟩, ⟨"lom-tai-list", fun _ v p => if (reachedBy [["smfInfo", "lomTaiList"], ["smfInfo", "lomTaiRangeList"]] p).isEmpty then some false
    else oneOf ((itemsOf v).flatMap fun t => ((reached ["smfInfo", "lomTaiList"] p).map fun r => some (r.same t)) ++ (reached ["smfInfo", "lomTaiRangeList"] p).map (taiInRange t))⟩,
  ⟨"pru-tai", fun _ v p => if (reached ["lmfInfo", "pruExistenceInfo"] p).isEmpty then some false else oneOf ((reached ["lmfInfo", "pruExistenceInfo"] p).map fun e => if e.has "taiList" || e.has "taiRangeList" then oneOf (((elementsAt e "taiList").map fun t => some (t.same (valueOf v))) ++ (elementsAt e "taiRangeList").map (taiInRange (valueOf v))) else none)⟩,
  ⟨"amf-region-id", oneAt .none [["amfInfo", "amfRegionId"]]⟩, ⟨"amf-set-id", oneAt .none [["amfInfo", "amfSetId"]]⟩, ⟨"guami", oneAt .none [["amfInfo", "guamiList"], ["amfInfo", "backupInfoAmfFailure"], ["amfInfo", "backupInfoAmfRemoval"]]⟩, ⟨"pra-id-list", oneAt .none [["amfInfo", "praIdList"]]⟩,
  ⟨"supi", inRangesAt identityNumber .unknown [["pcfInfo", "supiRanges"], ["chfInfo", "supiRangeList"], ["ausfInfo", "supiRanges"], ["bsfInfo", "supiRanges"], ["udmInfo", "supiRanges"], ["tsctsfInfo", "supiRanges"], ["nssaafInfo", "supiRanges"], ["udrInfo", "supiRanges"], ["udsfInfo", "supiRanges"], ["pcscfInfo", "supiRanges"]]⟩,
  ⟨"gpsi", inRangesAt identityNumber .unknown [["chfInfo", "gpsiRangeList"], ["pcfInfo", "gpsiRanges"], ["bsfInfo", "gpsiRanges"], ["udmInfo", "gpsiRanges"], ["tsctsfInfo", "gpsiRanges"], ["udrInfo", "gpsiRanges"], ["pcscfInfo", "gpsiRanges"]]⟩,
  ⟨"imsi", inRangesAt identityNumber .unknown [["hssInfo", "imsiRanges"], ["dcsfInfo", "imsiRanges"]]⟩, ⟨"msisdn", inRangesAt identityNumber .unknown [["hssInfo", "msisdnRanges"], ["dcsfInfo", "msisdnRanges"]]⟩,
  ⟨"ue-ipv4-address", judgeIpv4⟩, ⟨"ip-domain", fun q v p => if (reached ["bsfInfo"] p).isEmpty then some true else oneAt .any [["bsfInfo", "ipDomainList"]] q v p⟩,
  ⟨"routing-indicator", oneAt .any [["ausfInfo", "routingIndicators"], ["aanfInfo", "routingIndicators"], ["udmInfo", "routingIndicators"], ["ausfInfo", "suciInfos", "routingInds"], ["udmInfo", "suciInfos", "routingInds"]]⟩,
  ⟨"home-pub-key-id", fun _ v p => let keys := reachedBy [["ausfInfo", "suciInfos", "hNwPubKeyIds"], ["udmInfo", "suciInfos", "hNwPubKeyIds"]] p
    if keys.isEmpty then none else some (keys.any fun k => k.integer?.any fun n => toString n == v)⟩,
  ⟨"group-id-list", oneAt .none (["udrInfo", "udmInfo", "hssInfo", "pcfInfo", "ausfInfo", "bsfInfo", "udsfInfo", "chfInfo", "pcscfInfo"].map ([·, "groupId"]))⟩,
  ⟨"pgw-ind", fun _ v p => some (!(reachedBy [["smfInfo", "pgwFqdn"], ["smfInfo", "pgwFqdnList"]] p).isEmpty == (v == "true"))⟩, ⟨"pgw", oneAt .none [["smfInfo", "pgwFqdn"], ["smfInfo", "pgwFqdnList"]]⟩, ⟨"pgw-ip", oneAt .none [["smfInfo", "pgwIpAddrList"]]⟩,
  ⟨"access-type", oneAt .any [["smfInfo", "accessType"], ["pcscfInfo", "accessType"], ["lmfInfo", "servingAccessTypes"]]⟩, ⟨"pfd-data", fun _ v p => some ((reached ["nefInfo", "pfdData"] p).any fun o => ["appIds", "afIds"].any fun n => (elementsAt (valueOf v) n).any fun i => (elementsAt o n).any (equalValues i))⟩,
  ⟨"data-set", oneAt .any [["udrInfo", "supportedDataSets"]]⟩, ⟨"chf-supported-plmn", fun q v p => inRangesAt identityNumber .any [["chfInfo", "plmnRangeList"]] q (((textAt (valueOf v) "mcc").getD "") ++ ((textAt (valueOf v) "mnc").getD "")) p⟩,
  ⟨"upf-iwk-eps-ind", capability [["upfInfo", "iwkEpsInd"]]⟩, ⟨"upf-ue-ip-addr-ind", capability [["upfInfo", "ueIpAddrInd"]]⟩, ⟨"redundant-gtpu", capability [["upfInfo", "redundantGtpu"]]⟩, ⟨"ipups", capability [["upfInfo", "ipups"]]⟩, ⟨"sxa-ind", capability [["upfInfo", "sxaInd"]]⟩, ⟨"data-forwarding", capability [["upfInfo", "dataForwarding"]]⟩,
  ⟨"redundant-transport", fun q v p => let asked := (q.filter (·.1 == "snssais")).flatMap fun s => itemsOf s.2
    some (((reached ["upfInfo", "sNssaiUpfInfoList"] p).any fun e => (asked.isEmpty || (e.values "sNssai").any fun s => asked.any (sameSlice s)) && isTrue e "redundantTransport") == (v == "true"))⟩,
  ⟨"v2x-support-ind", capability [["pcfInfo", "v2xSupportInd"]]⟩, ⟨"prose-support-ind", capability [["pcfInfo", "proseSupportInd"]]⟩, ⟨"pru-support-ind", capability [["lmfInfo", "pruSupportInd"]]⟩,
  ⟨"a2x-support-ind", capabilityIfTrue [["pcfInfo", "a2xSupportInd"]]⟩, ⟨"ranging-sl-pos-support-ind", capabilityIfTrue [["pcfInfo", "rangingSlPosSupportInd"], ["lmfInfo", "rangingslposSupportInd"]]⟩, ⟨"ursp-delivery-eps-support-ind", capabilityIfTrue [["pcfInfo", "urspEpsSupport"]]⟩,
  ⟨"analytics-aggregation-ind", capabilityIfTrue [["nwdafInfo", "nwdafCapability", "analyticsAggregation"]]⟩, ⟨"analytics-metadata-prov-ind", capabilityIfTrue [["nwdafInfo", "nwdafCapability", "analyticsMetadataProvisioning"]]⟩, ⟨"ml-accuracy-checking-ind", capabilityIfTrue [["nwdafInfo", "nwdafCapability", "mlModelAccuracyChecking"]]⟩,
  ⟨"analytics-accuracy-checking-ind", capabilityIfTrue [["nwdafInfo", "nwdafCapability", "analyticsAccuracyChecking"]]⟩, ⟨"roaming-exchange-ind", capabilityIfTrue [["nwdafInfo", "nwdafCapability", "roamingExchange"]]⟩,
  ⟨"support-onboarding-capability", capabilityIfTrue [["amfInfo", "amfOnboardingCapability"], ["smfInfo", "smfOnboardingCapability"]]⟩, ⟨"high-latency-com", capabilityIfTrue [["amfInfo", "highLatencyCom"]]⟩, ⟨"uas-nf-functionality-ind", capabilityIfTrue [["nefInfo", "uasNfFunctionalityInd"]]⟩,
  ⟨"multi-mem-af-sess-qos-ind", capabilityIfTrue [["nefInfo", "multiMemAfSessQosInd"]]⟩, ⟨"member-ue-sel-assist-ind", capabilityIfTrue [["nefInfo", "memberUESelAssistInd"]]⟩, ⟨"ml-model-storage-ind", capabilityIfTrue [["adrfInfo", "mlModelStorageInd"]]⟩, ⟨"data-storage-ind", capabilityIfTrue [["adrfInfo", "dataStorageInd"]]⟩,
  ⟨"data-subscription-relocation-support-ind", capabilityIfTrue [["dccfInfo", "dataSubsRelocInd"]]⟩, ⟨"aiml-positioning-ind", capabilityIfTrue [["lmfInfo", "aimlPosInd"]]⟩, ⟨"any-ue-ind", fun q v p => if (reached ["udrInfo"] p).isEmpty then none else capabilityIfTrue [["udrInfo", "anyUeInd"]] q v p⟩,
  ⟨"vsmf-support-ind", fun _ v p => some (v != "true" || isSet [["smfInfo", "vsmfSupportInd"]] p || (reached ["smfInfo", "vsmfSupportInd"] p).isEmpty)⟩, ⟨"ismf-support-ind", fun _ v p => some (v != "true" || isSet [["smfInfo", "ismfSupportInd"]] p || (reached ["smfInfo", "ismfSupportInd"] p).isEmpty)⟩,
  ⟨"event-id-list", allAt .any [["nwdafInfo", "eventIds"]]⟩, ⟨"nwdaf-event-list", allAt .any [["nwdafInfo", "nwdafEvents"]]⟩, ⟨"upf-event-list", allAt .none [["upfInfo", "upfEvents"]]⟩, ⟨"pdu-session-types", allAt .any [["upfInfo", "pduSessionTypes"], ["upfInfo", "sNssaiUpfInfoList", "dnnUpfInfoList", "pduSessionTypes"]]⟩,
  ⟨"serving-scope", allAt .none [["servingScope"]]⟩, ⟨"scp-domain-list", allAt .none [["scpDomains"]]⟩, ⟨"media-capability-list", allAt .none [["mrfInfo", "mediaCapabilityList"], ["mrfpInfo", "mediaCapabilityList"], ["mfInfo", "mediaCapabilityList"]]⟩, ⟨"aiot-area-ids", allAt .none [["aiotfInfo", "aiotAreaIDList"]]⟩,
  ⟨"operator-config-capabilities", allAt .none [["upfInfo", "opConfigCaps"]]⟩, ⟨"upf-packet-inspection-func", allAt .none [["upfInfo", "packetInspectionFunctionalities"]]⟩, ⟨"required-pfcp-features", fun _ v p => let held := (reachedBy [["upfInfo", "supportedPfcpFeatures"], ["mbUpfInfo", "supportedPfcpFeatures"]] p).filterMap Json.string?
    some (held.isEmpty || held.any (hasAllPfcpFeatures v))⟩,
  ⟨"atsss-capability", capabilitiesAt ["upfInfo", "atsssCapability"]⟩, ⟨"v2x-capability", capabilitiesAt ["pcfInfo", "v2xCapability"]⟩, ⟨"prose-capability", capabilitiesAt ["pcfInfo", "proseCapability"]⟩, ⟨"a2x-capability", capabilitiesAt ["pcfInfo", "a2xCapability"]⟩, ⟨"nsacf-capability", capabilitiesAt ["nsacfInfo", "nsacfCapability"]⟩,
  ⟨"w-agf-info", servedByAccess "wAgfInfo" "preferredWAgfInfoList"⟩, ⟨"tngf-info", servedByAccess "tngfInfo" "preferredTngfInfoList"⟩, ⟨"twif-info", servedByAccess "twifInfo" "preferredTwifInfoList"⟩, ⟨"upf-select-epdg-info", fun _ v p => some ((reached ["upfInfo", "preferredEpdgInfoList"] p).any (sharesEndpoint (valueOf v)))⟩,
  ⟨"lmf-id", oneAt .none [["lmfInfo", "lmfId"]]⟩, ⟨"an-node-type", oneAt .any [["lmfInfo", "servingAnNodeTypes"]]⟩, ⟨"rat-type", oneAt .any [["lmfInfo", "servingRatTypes"]]⟩, ⟨"gmlc-number", oneAt .none [["gmlcInfo", "gmlcNumbers"]]⟩, ⟨"nef-id", oneAt .none [["nefInfo", "nefId"]]⟩,
  ⟨"af-data", fun _ v p => some ((elementsAt (valueOf v) "afEvents").all fun e => (reached ["trustAfInfo", "afEvents"] p).any (equalValues e))⟩, ⟨"af-ee-data", fun _ v p => some ((elementsAt (valueOf v) "afEvents").all fun e => (reached ["nefInfo", "afEeData", "afEvents"] p).any (equalValues e))⟩,
  ⟨"ims-domain-name", oneAt .unknown [["dcsfInfo", "imsDomainNameList"]]⟩, ⟨"upf-n6-ip", oneAt .unknown [["easdfInfo", "upfN6IpAddressList"]]⟩, ⟨"nsac-sai", oneAt .unknown [["nsacfInfo", "nsacSaiList"]]⟩, ⟨"served-nf-set-id", oneAt .unknown [["scpInfo", "servedNfSetIdList"]]⟩,
  ⟨"serving-nf-set-id", oneAt .unknown [["nwdafInfo", "servingNfSetIdList"], ["dccfInfo", "servingNfSetIdList"], ["mfafInfo", "servingNfSetIdList"]]⟩, ⟨"serving-nf-type", oneAt .unknown [["nwdafInfo", "servingNfTypeList"], ["dccfInfo", "servingNfTypeList"], ["mfafInfo", "servingNfTypeList"]]⟩,
  ⟨"remote-plmn-id", oneAt .unknown [["scpInfo", "remotePlmnList"], ["seppInfo", "remotePlmnList"]]⟩, ⟨"remote-snpn-id", oneAt .unknown [["scpInfo", "remoteSnpnList"], ["seppInfo", "remoteSnpnList"]]⟩, ⟨"n32-purposes", oneAt .any [["seppInfo", "n32Purposes"]]⟩,
  ⟨"vendor-ids", oneAt .none [["vendorId"]]⟩, ⟨"support-serving-plmn", oneAt .any [["pcscfInfo", "servingPlmns"]]⟩, ⟨"2g3g-location-area", fun _ v p => if (reached ["upfInfo", "2g3gLocationAreaList"] p).any (valueOf v).same then some true else if (reached ["upfInfo", "2g3gLocationAreaRangeList"] p).isEmpty && !(reached ["upfInfo", "2g3gLocationAreaList"] p).isEmpty then some false else none⟩,
  ⟨"dns-sec-protoc", oneAt .any [["easdfInfo", "dnsSecurityProtocols"]]⟩, ⟨"ml-analytics-info-list", fun _ v p => some ((itemsOf v).any fun i => (reached ["nwdafInfo", "mlAnalyticsList"] p).any (sharesEach [] 4 i))⟩, ⟨"vfl-caps", fun _ v p => some ((itemsOf v).any fun i => (vflOffers p).any (vflMatches i))⟩,
  ⟨"notification-type", oneAt .none (defaultSubscriptions "notificationType")⟩, ⟨"n1-msg-class", oneAt .none (defaultSubscriptions "n1MessageClass")⟩, ⟨"n2-info-class", oneAt .none (defaultSubscriptions "n2InformationClass")⟩,
  ⟨"realm-id", fun _ v p => if (reached ["udsfInfo", "storageIdRanges"] p).isEmpty then none else some ((reached ["udsfInfo", "storageIdRanges"] p).any (·.has v))⟩, ⟨"aiot-device-id", oneAt .unknown [["admInfo", "deviceIdList"]]⟩,
  ⟨"storage-id", fun q v p => let ranges := (q.filter (·.1 == "realm-id")).flatMap fun r => (reached ["udsfInfo", "storageIdRanges"] p).flatMap (elementsAt · r.2); if ranges.isEmpty then none else oneOf (ranges.map (inRange identityNumber v))⟩,
  ⟨"ipv4-addr", fun q v p => oneOf [oneAt .unknown [["scpInfo", "ipv4Addresses"]] q v p, inRangesAt ipv4Number .unknown [["scpInfo", "ipv4AddrRanges"]] q v p]⟩,
  ⟨"mbs-session-id-list", fun q v p => oneOf ((itemsOf v).map (mbsServed q p))⟩]

/-- The attribute that the NRF tries first: the profiles that it returns match it whenever one does that matches the rest. `preferred-nf-instances`: the instances listed. `guami`: an AMF that has the GUAMI, before its backups. The W-AGF, TNGF or TWIF: a UPF at the same place, before a preferred one. `vsmf-support-ind`, `ismf-support-ind` with true: an SMF that says that it supports the role. `dns-sec-protoc`, `client-type`: an NF that names one of the protocols, or the type. `preferred-pgw-ind`: combined SMF/PGW-C with true, standalone SMF with false. `tai-list`: an NF that serves all the TAIs. -/
def firstChoices : List QueryCriterion := [
  ⟨"preferred-nf-instances", oneAt .none [["nfInstanceId"]]⟩, ⟨"preferred-tai", fun _ v p => taiServed taiHolders (valueOf v) p⟩, ⟨"preferred-serving-scope", oneAt .none [["servingScope"]]⟩,
  ⟨"preferred-full-plmn", fun _ v p => if v != "true" then none else some (reachedBy (taiHolders.flatMap fun h => [[h, "taiList"], [h, "taiRangeList"]]) p).isEmpty⟩,
  ⟨"preferred-pgw-ind", fun _ v p => some (!(reachedBy [["smfInfo", "pgwFqdn"], ["smfInfo", "pgwFqdnList"]] p).isEmpty == (v == "true"))⟩, ⟨"guami", oneAt .none [["amfInfo", "guamiList"]]⟩,
  ⟨"vsmf-support-ind", capabilityIfTrue [["smfInfo", "vsmfSupportInd"]]⟩, ⟨"ismf-support-ind", capabilityIfTrue [["smfInfo", "ismfSupportInd"]]⟩, ⟨"dns-sec-protoc", oneAt .none [["easdfInfo", "dnsSecurityProtocols"]]⟩,
  ⟨"client-type", oneAt .none [["lmfInfo", "servingClientTypes"], ["gmlcInfo", "servingClientTypes"]]⟩, ⟨"tai-list", fun _ v p => allOf ((itemsOf v).map (taiServed taiHolders · p))⟩,
  ⟨"w-agf-info", fun _ v p => some ((reached ["upfInfo", "wAgfInfo"] p).any (sharesEndpoint (valueOf v)))⟩, ⟨"tngf-info", fun _ v p => some ((reached ["upfInfo", "tngfInfo"] p).any (sharesEndpoint (valueOf v)))⟩, ⟨"twif-info", fun _ v p => some ((reached ["upfInfo", "twifInfo"] p).any (sharesEndpoint (valueOf v)))⟩]

/-- The profile has this locality, and the other ones that describe it more. -/
def atLocality (p l : Json) : Bool := (l :: elementsAt l "addlLocDescrItems").all fun d => (p.values "extLocality").any fun m => (textAt d "localityType").any fun t => (m.values t).any fun v => v.string? == textAt d "localityValue"
/-- The best rank, from 1, that `ext-preferred-locality` gives to a locality of the profile. -/
def localityRank (v : String) (p : Json) : Option Nat := ((((entriesOf (valueOf v)).filter fun (_, l) => l.items.any (atLocality p)).filterMap fun (k, _) => decimalNumber k.toList).foldl (fun b n => some (match b with | some m => min m n | none => n)) none)
/-- Major, Minor and Patch; a part that is missing counts as 0. -/
def versionNumbers (v : List Char) : Nat × Nat × Nat := let n := (Http.pieces '.' v []).map fun p => (decimalNumber p.toList).getD 0; (n.headD 0, n[1]?.getD 0, n[2]?.getD 0)
/-- The version matches an indication such as ">=1.2.0": an operator and a version. No operator, or one that is not known, means "=". -/
def versionFits (indication version : String) : Bool :=
  let signs := indication.toList.takeWhile fun c => !c.isDigit
  let wanted := indication.toList.drop signs.length
  let (a, b, c) := versionNumbers wanted
  let (x, y, z) := versionNumbers version.toList
  let before (p q : Nat × Nat × Nat) : Bool := p.1 < q.1 || (p.1 == q.1 && (p.2.1 < q.2.1 || (p.2.1 == q.2.1 && p.2.2 < q.2.2)))
  match String.ofList signs with
  | ">" => before (a, b, c) (x, y, z) | ">=" => !before (x, y, z) (a, b, c) | "<" => before (x, y, z) (a, b, c) | "<=" => !before (a, b, c) (x, y, z) | "^" => a == x
  | _ => version.toList == wanted
/-- Every feature of a vendor in `wanted` is among those of `holder`. -/
def hasVendorFeatures (wanted holder : Json) : Bool := (entriesOf wanted).all fun (vendor, l) => l.items.all fun f => (holder.values "supportedVendorSpecificFeatures").any fun m => (elementsAt m vendor).any f.same

/-- The other preferences: the NRF prefers the profiles that match, but may return others too. For a map whose keys are services, one service that matches is enough. -/
def preferenceCriteria : List QueryCriterion := [
  ⟨"preferred-locality", oneAt .none [["locality"]]⟩, ⟨"ext-preferred-locality", fun _ v p => some (localityRank v p).isSome⟩, ⟨"preferred-collocated-nf-types", oneAt .none [["collocatedNfInstances", "nfType"]]⟩,
  ⟨"preferred-api-versions", fun _ v p => some ((entriesOf (valueOf v)).any fun (s, i) => i.string?.any fun i => (servicesNamed p s).any fun h => (reached ["versions", "apiFullVersion"] h).any fun f => f.string?.any (versionFits i))⟩,
  ⟨"preferred-features", fun _ v p => some ((entriesOf (valueOf v)).any fun (s, f) => f.string?.any fun f => (servicesNamed p s).any fun h => hasAllFeatures f ((textAt h "supportedFeatures").getD "0"))⟩,
  ⟨"preferred-analytics-delays", fun _ v p => some ((entriesOf (valueOf v)).any fun (e, d) => d.integer?.any fun d => (reached ["nwdafInfo"] p).any fun n => ((elementsAt n "eventIds" ++ elementsAt n "nwdafEvents").any (·.string? == some e)) && (n.values "analyticsDelay").any fun o => o.integer?.any (· ≤ d))⟩,
  ⟨"preferred-operator-config-capabilities", allAt .none [["upfInfo", "opConfigCaps"]]⟩, ⟨"preferred-upf-packet-inspection-func", allAt .none [["upfInfo", "packetInspectionFunctionalities"]]⟩, ⟨"preferred-up-positioning-ind", capabilityIfTrue [["lmfInfo", "upPositioningInd"]]⟩]
/-- The preferences for features of a vendor, of a service or of the NF. -/
def vendorPreferences : List QueryCriterion := [
  ⟨"preferred-vendor-specific-features", fun _ v p => some ((entriesOf (valueOf v)).any fun (s, w) => (servicesNamed p s).any (hasVendorFeatures w))⟩, ⟨"preferred-vendor-specific-nf-features", fun _ v p => some (hasVendorFeatures (valueOf v) p)⟩]

/-! ## Judging the profiles for an answer -/

/-- The parameters that an NRF ignores: those that it does not support; `supported-features` unless `service-names` has one service; the FQDN of a requester of another PLMN; and those that count for nothing with the value false. -/
def falseMeansAbsent : List String := ["vsmf-support-ind", "ismf-support-ind", "analytics-aggregation-ind", "analytics-metadata-prov-ind", "support-onboarding-capability", "uas-nf-functionality-ind", "target-nw-resolution"]
def isIgnored {a : String} (x : NrfSent a) (q : String × String) : Bool :=
  !considers x q.1 || (q.1 == "supported-features" && (itemsAsked x "service-names").length != 1) || (q.1 == "requester-nf-instance-fqdn" && (x.sent.next.any fun n => n.network != "" && n.network != x.sent.sender.network)) || (falseMeansAbsent.contains q.1 && q.2 == "false")
/-- The query without what the NRF ignores. -/
def countedQuery {a : String} (x : NrfSent a) : List (String × String) := x.query.filter fun q => !isIgnored x q
/-- Parameters that say who asks, or how the answer is to be, and select no profile by themselves. -/
def neutralParameters : List String := ["requester-nf-type", "requester-nf-instance-id", "requester-nf-instance-fqdn", "requester-plmn-list", "requester-snpn-list", "requester-snssais", "requester-plmn-specific-snssai-list", "requester-features", "additional-snssais", "hnrf-uri", "nrf-disc-uri", "limit",
  "max-payload-size", "max-payload-size-ext", "nf-tai-list-ind", "complete-profile", "complete-search-result", "ind-com-with-del-disc", "ind-com-wo-del-disc", "area-session-id", "preferences-precedence", "client-type", "exclude-nfinst-list", "exclude-nfset-list", "remote-plmn-id-roaming"]
/-- The judgement of a profile for each parameter that selects. A parameter that no criterion covers leaves it unknown. -/
def judgedBy (query : List (String × String)) (p : Json) : List (String × Judgement) := query.filterMap fun (n, v) => match queryCriteria.find? (·.name == n) with
  | some c => some (n, c.judge query v p)
  | none => if neutralParameters.contains n || isPreferenceName n then none else some (n, none)
where isPreferenceName (n : String) : Bool := startsWithText n "preferred-" || startsWithText n "ext-preferred-"
def matchesQuery (query : List (String × String)) (p : Json) : Judgement := allOf ((judgedBy query p).map (·.2))

/-- What the request says of its requester, for each attribute by which a profile or a service restricts who may discover it: the values in the query, and whether one of them is among those allowed. An SNPN is only allowed if it is listed, or if it is that of the NF. -/
def authorizationParameters : List (String × List String) := [("allowedNfTypes", ["requester-nf-type"]), ("allowedPlmns", ["requester-plmn-list", "requester-plmn-specific-snssai-list"]), ("allowedSnpns", ["requester-snpn-list"]), ("allowedNssais", ["requester-snssais", "requester-plmn-specific-snssai-list"])]
/-- The values of these parameters to compare with the attribute: S-NSSAIs, or PLMNs, out of a list for each PLMN. -/
def requesterValues (query : List (String × String)) (limit : String) (parameters : List String) : List Json := (query.filter fun q => parameters.contains q.1).flatMap fun q =>
  (itemsOf q.2).flatMap fun i => if q.1 != "requester-plmn-specific-snssai-list" then [i] else if limit == "allowedNssais" then elementsAt i "sNssaiList" else i.values "plmnId"
/-- A service, or a profile without services, admits the requester: its own list prevails over that of the profile, and no list admits everybody. -/
def holderAdmits (query : List (String × String)) (profile holder : Json) : Judgement := allOf (authorizationParameters.map fun (limit, parameters) =>
  let asked := requesterValues query limit parameters
  let allowed := if holder.has limit then elementsAt holder limit else elementsAt profile limit
  if asked.isEmpty then (if allowed.isEmpty then some true else none)
  else if allowed.isEmpty then (if limit == "allowedSnpns" then (if profile.has "snpnList" then some (asked.any fun i => (elementsAt profile "snpnList").any i.same) else none) else some true)
  else some (asked.any fun i => allowed.any fun l => if limit == "allowedNssais" then sameSlice i l else equalValues i l))
/-- The requester may discover the NF: one service at least admits it. The fact "NF instance whose domains exclude the requester" has the instances with lists of domains of which none matches that of the requester; "NF instance whose domains include the requester", those with one that does. -/
def admits {a : String} (x : NrfSent a) (p : Json) : Judgement :=
  let domains : Judgement := if (x.known "NF instance whose domains exclude the requester").contains (idOf p) then some false
    else if (x.known "NF instance whose domains include the requester").contains (idOf p) || !(p :: servicesHeld p).any (·.has "allowedNfDomains") then some true else none
  let holders := if (servicesHeld p).isEmpty then [p] else servicesHeld p
  allOf [if hasParam x "requester-nf-instance-fqdn" && !(countedQuery x).any (·.1 == "requester-nf-instance-fqdn") then some true else domains, oneOf (holders.map (holderAdmits (countedQuery x) p))]

/-- The instance, or a set of it, is one that the query asks to leave out. -/
def isExcluded {a : String} (x : NrfSent a) (p : Json) : Bool :=
  (itemsAsked x "exclude-nfinst-list").any (·.string? == some (idOf p)) || (itemsAsked x "exclude-nfset-list").any fun s => (elementsAt p "nfSetIdList").any (equalValues s)
/-- The registered profiles that surely match everything but the preferences, and that the requester may discover. -/
def candidates {a : String} (x : NrfSent a) : List Json := (registered x).filter fun p =>
  textAt p "nfStatus" == some "REGISTERED" && !isExcluded x p && matchesQuery (countedQuery x) p == some true && admits x p == some true
/-- Of two profiles, `p` matches one preference at least that `q` does not match, and misses none that `q` may match. -/
def isPreferred (query : List (String × String)) (criteria : List QueryCriterion) (p q : Json) : Bool :=
  let judged := query.flatMap fun (n, v) => (criteria.filter (·.name == n)).map fun c => (c.judge query v p, c.judge query v q)
  (judged.any fun (a, b) => a == some true && b == some false) && judged.all fun (a, b) => a == some true || b == some false
/-- A successful answer with the profiles that the NRF knows, for a query without `complex-query`, which would relate the parameters in another way. -/
def answersPlainQuery {a : String} (x : NrfSent a) : Bool := findsProfiles x && !hasParam x "complex-query" && !(registered x).isEmpty

end FiveG.Nrf
