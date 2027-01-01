import FiveG.CommonData.Readings

/-! The structured types about multicast and broadcast services (29.571 5.9.4), and what their receivers do. -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- Every object of the types about MBS is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row (`mbsTypes`). An object may have more attributes than these. -/
abbrev mbsObjectsHaveTheirAttributes : Rule (CommonValue "mbs objects have their attributes") where
  sources := [⟨"29.571", "5.9.4.1"⟩, ⟨"29.571", "5.9.4.2"⟩, ⟨"29.571", "5.9.4.3"⟩, ⟨"29.571", "5.9.4.4"⟩, ⟨"29.571", "5.9.4.5"⟩, ⟨"29.571", "5.9.4.6"⟩, ⟨"29.571", "5.9.4.7"⟩, ⟨"29.571", "5.9.4.8"⟩,
    ⟨"29.571", "5.9.4.9"⟩, ⟨"29.571", "5.9.4.10"⟩, ⟨"29.571", "5.9.4.11"⟩, ⟨"29.571", "5.9.4.12"⟩, ⟨"29.571", "5.9.4.13"⟩, ⟨"29.571", "5.9.4.14"⟩, ⟨"29.571", "5.9.4.15"⟩, ⟨"29.571", "5.9.4.16"⟩,
    ⟨"29.571", "5.9.4.17"⟩, ⟨"29.571", "5.9.4.19"⟩, ⟨"29.571", "5.9.4.20"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf mbsTypes
  demands x := fitsType x.type x.value
  respected := { type := "Tmgi", value := readJson "{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}" }
  broken := { type := "Tmgi", value := readJson "{\"mbsServiceId\":\"a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsObjectsHaveTheirAttributes.watch : Watch mbsObjectsHaveTheirAttributes where read := commonValues "mbs objects have their attributes"

/-- In the types about MBS, a conditional attribute is there in each case where its row calls for it (`needed` in `mbsTypes`). -/
abbrev neededMbsAttributesAreGiven : Rule (CommonValue "needed mbs attributes are given") where
  sources := [⟨"29.571", "5.9.4.6"⟩, ⟨"29.571", "5.9.4.7"⟩, ⟨"29.571", "5.9.4.8"⟩, ⟨"29.571", "5.9.4.13"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf mbsTypes && !(neededRows x).isEmpty
  demands x := (neededRows x).all fun r => x.value.has r.name
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}},\"expirationTime\":\"2027-01-02T00:00:00Z\"}", told := [("it answers the creation of an MBS session with success", true), ("the request had tmgiAllocReq with true", true)] }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}}", told := [("it answers the creation of an MBS session with success", true), ("the request had tmgiAllocReq with true", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededMbsAttributesAreGiven.watch : Watch neededMbsAttributesAreGiven where read := commonValues "needed mbs attributes are given"

/-- In the types about MBS, an attribute is absent when its condition shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `mbsTypes`). -/
abbrev mbsAttributesStayInTheirCase : Rule (CommonValue "mbs attributes stay in their case") where
  sources := [⟨"29.571", "5.9.4.6"⟩, ⟨"29.571", "5.9.4.13"⟩, ⟨"29.571", "5.9.4.19"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf mbsTypes && !(barredRows x).isEmpty
  demands x := (barredRows x).any (fun r => x.value.has r.name) = false
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}", told := [("the MBS session is location dependent", false), ("the MBS session is local", false)] }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}]}}", told := [("the MBS session is location dependent", false), ("the MBS session is local", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAttributesStayInTheirCase.watch : Watch mbsAttributesStayInTheirCase where read := commonValues "mbs attributes stay in their case"

/-- In the types about MBS, an attribute with a case of its own may be given in this case (`offered` in `mbsTypes`). -/
abbrev mbsAttributesMayBeGivenInTheirCase : Rule (CommonValue "mbs attributes may be given in their case") where
  sources := [⟨"29.571", "5.9.4.6"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf mbsTypes && !(offeredRows x).isEmpty
  demands x := (offeredRows x).any fun r => x.value.has r.name
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"mbsServiceArea\":{\"taiList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}]}}", told := [("the MBS session is local", true)] }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}", told := [("the MBS session is local", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAttributesMayBeGivenInTheirCase.watch : Watch mbsAttributesMayBeGivenInTheirCase where read := commonValues "mbs attributes may be given in their case"

/-- In the types about MBS, the sender may give each attribute that is left to it, if the other attributes of the object do not shut it out. -/
abbrev optionalMbsAttributesMayBeGiven : Rule (CommonValue "optional mbs attributes may be given") where
  sources := [⟨"29.571", "5.9.4.1"⟩, ⟨"29.571", "5.9.4.4"⟩, ⟨"29.571", "5.9.4.6"⟩, ⟨"29.571", "5.9.4.7"⟩, ⟨"29.571", "5.9.4.13"⟩, ⟨"29.571", "5.9.4.16"⟩, ⟨"29.571", "5.9.4.17"⟩, ⟨"29.571", "5.9.4.19"⟩,
    ⟨"29.571", "5.9.4.20"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf mbsTypes && !(freeRows x).isEmpty
  demands x := (freeRows x).any fun r => x.value.has r.name
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"dnn\":\"internet\"}" }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalMbsAttributesMayBeGiven.watch : Watch optionalMbsAttributesMayBeGiven where read := commonValues "optional mbs attributes may be given"

/-- In the types about MBS, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, one with another, or one according to the value of another (the bonds of `mbsTypes`). -/
abbrev mbsAttributesAgree : Rule (CommonValue "mbs attributes agree") where
  sources := [⟨"29.571", "5.9.4.1"⟩, ⟨"29.571", "5.9.4.4"⟩, ⟨"29.571", "5.9.4.6"⟩, ⟨"29.571", "5.9.4.10"⟩, ⟨"29.571", "5.9.4.11"⟩, ⟨"29.571", "5.9.4.13"⟩, ⟨"29.571", "5.9.4.17"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf mbsTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"anyUeInd\":true}" }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"BROADCAST\",\"anyUeInd\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAttributesAgree.watch : Watch mbsAttributesAgree where read := commonValues "mbs attributes agree"

/-- In the types about MBS, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `mbsTypes`). -/
abbrev mbsAttributesSayWhatIsKnown : Rule (CommonValue "mbs attributes say what is known") where
  sources := [⟨"29.571", "5.9.4.1"⟩, ⟨"29.571", "5.9.4.2"⟩, ⟨"29.571", "5.9.4.3"⟩, ⟨"29.571", "5.9.4.4"⟩, ⟨"29.571", "5.9.4.5"⟩, ⟨"29.571", "5.9.4.6"⟩, ⟨"29.571", "5.9.4.7"⟩, ⟨"29.571", "5.9.4.8"⟩,
    ⟨"29.571", "5.9.4.9"⟩, ⟨"29.571", "5.9.4.10"⟩, ⟨"29.571", "5.9.4.11"⟩, ⟨"29.571", "5.9.4.12"⟩, ⟨"29.571", "5.9.4.13"⟩, ⟨"29.571", "5.9.4.14"⟩, ⟨"29.571", "5.9.4.15"⟩, ⟨"29.571", "5.9.4.16"⟩,
    ⟨"29.571", "5.9.4.17"⟩, ⟨"29.571", "5.9.4.19"⟩, ⟨"29.571", "5.9.4.20"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf mbsTypes && !(knownRows x).isEmpty
  demands x := (knownRows x).all (givesWhatIsKnown x)
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"dnn\":\"internet\"}", known := [("DNN", "\"internet\"")] }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"dnn\":\"ims\"}", known := [("DNN", "\"internet\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAttributesSayWhatIsKnown.watch : Watch mbsAttributesSayWhatIsKnown where read := commonValues "mbs attributes say what is known"

/-- In the types about MBS, an attribute should be there when the sender has what it gives (`wanted` in `mbsTypes`). -/
abbrev timeOfAnMbsEventShouldBeGiven : Rule (CommonValue "time of an mbs event should be given") where
  sources := [⟨"29.571", "5.9.4.10"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf mbsTypes && !(wantedRows x).isEmpty
  demands x := (wantedRows x).all fun r => x.value.has r.name
  respected := { type := "MbsSessionEventReport", value := readJson "{\"eventType\":\"MBS_REL_TMGI_EXPIRY\",\"timeStamp\":\"2027-01-01T10:00:00Z\"}", told := [("when the event came is available", true)] }
  broken := { type := "MbsSessionEventReport", value := readJson "{\"eventType\":\"MBS_REL_TMGI_EXPIRY\"}", told := [("when the event came is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timeOfAnMbsEventShouldBeGiven.watch : Watch timeOfAnMbsEventShouldBeGiven where read := commonValues "time of an mbs event should be given"

/-- The attributes that are out of place in the message where the value stands. -/
def misplaced {a : String} (x : CommonValue a) : List String :=
  let of := fun (l : List (String × List String)) => (l.filter (·.1 == x.type)).flatMap (·.2)
  (if x.holds [inResponse] then of requestOnly else []) ++ if x.holds [inRequest] then of responseOnly else []

/-- An attribute of an MBS session or of a subscription that the text marks as write-only should not be in a response, and one that it marks as read-only should not be in a request, which is what OpenAPI means by these words (`requestOnly`, `responseOnly`). -/
abbrev mbsAttributesShouldGoInTheirDirection : Rule (CommonValue "mbs attributes should go in their direction") where
  sources := [⟨"29.571", "5.9.4.6"⟩, ⟨"29.571", "5.9.4.7"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := (misplaced x).isEmpty = false
  demands x := hasOneOf x.value (misplaced x) = false
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}", told := [("the value stands in a request", true)] }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"areaSessionId\":4}", told := [("the value stands in a request", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAttributesShouldGoInTheirDirection.watch : Watch mbsAttributesShouldGoInTheirDirection where read := commonValues "mbs attributes should go in their direction"

/-- An MBS session that is location dependent has `locationDependent` with true (`mbsCases`). -/
abbrev locationDependentSessionIsMarked : Rule (CommonValue "location dependent session is marked") where
  sources := [⟨"29.571", "5.9.4.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(casesFor mbsCases x).isEmpty
  demands x := (casesFor mbsCases x).all fun c => c.values.contains (x.text c.field)
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"locationDependent\":true}", told := [("the MBS session is location dependent", true)] }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}", told := [("the MBS session is location dependent", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationDependentSessionIsMarked.watch : Watch locationDependentSessionIsMarked where read := commonValues "location dependent session is marked"

/-- The request for a TMGI is not there when the identity of the session already has one. -/
abbrev noTmgiIsAskedBesideATmgi : Rule (CommonValue "no tmgi is asked beside a tmgi") where
  sources := [⟨"29.571", "5.9.4.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "MbsSession" ∧ (placesIn ["mbsSessionId", "tmgi"] x.value).isEmpty = false
  demands x := x.value.has "tmgiAllocReq" = false
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}" }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"tmgiAllocReq\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTmgiIsAskedBesideATmgi.watch : Watch noTmgiIsAskedBesideATmgi where read := commonValues "no tmgi is asked beside a tmgi"

/-- The request for a TMGI may be there when the identity of the session has only an SSM. -/
abbrev tmgiMayBeAskedBesideAnSsm : Rule (CommonValue "tmgi may be asked beside an ssm") where
  sources := [⟨"29.571", "5.9.4.6"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "MbsSession" ∧ x.value.has "mbsSessionId" = true ∧ (placesIn ["mbsSessionId", "tmgi"] x.value).isEmpty = true
  demands x := x.value.has "tmgiAllocReq" = true
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"ssm\":{\"sourceIpAddr\":{\"ipv4Addr\":\"192.0.2.1\"},\"destIpAddr\":{\"ipv4Addr\":\"232.1.1.1\"}}},\"tmgiAllocReq\":true,\"serviceType\":\"MULTICAST\"}" }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"ssm\":{\"sourceIpAddr\":{\"ipv4Addr\":\"192.0.2.1\"},\"destIpAddr\":{\"ipv4Addr\":\"232.1.1.1\"}}},\"serviceType\":\"MULTICAST\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tmgiMayBeAskedBesideAnSsm.watch : Watch tmgiMayBeAskedBesideAnSsm where read := commonValues "tmgi may be asked beside an ssm"

/-- Whether a TMGI or an ingress address is asked for, whether a session is location dependent, and whether every UE may join it: the sender gives the value that means what it wants to say, or leaves the attribute out where its absence means it (`mbsFlags`). -/
abbrev mbsFlagsSayWhatIsMeant : Rule (CommonValue "mbs flags say what is meant") where
  sources := [⟨"29.571", "5.9.4.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(meantRows (mbsFlags) x).isEmpty
  demands x := saysWhatIsMeant (mbsFlags) x
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\",\"anyUeInd\":true}", known := [("meaning of anyUeInd", "every UE may join the session")] }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}", known := [("meaning of anyUeInd", "every UE may join the session")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsFlagsSayWhatIsMeant.watch : Watch mbsFlagsSayWhatIsMeant where read := commonValues "mbs flags say what is meant"

/-- Whether a TMGI or an ingress address is asked for, whether a session is location dependent, and whether every UE may join it: the receiver takes the value, or the absence of the attribute, for what it means (`mbsFlags`). -/
abbrev mbsFlagsAreUnderstood : Rule (CommonConclusion "mbs flags are understood") where
  sources := [⟨"29.571", "5.9.4.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := !(readRows (mbsFlags) x).isEmpty
  demands x := (readRows (mbsFlags) x).all fun m => m.says = x.result
  respected := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}", field := "anyUeInd", result := "the session is not open to every UE" }
  broken := { type := "MbsSession", value := readJson "{\"mbsSessionId\":{\"tmgi\":{\"mbsServiceId\":\"0000a1\",\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}},\"serviceType\":\"MULTICAST\"}", field := "anyUeInd", result := "every UE may join the session" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsFlagsAreUnderstood.watch : Watch mbsFlagsAreUnderstood where read := commonConclusions "mbs flags are understood"

/-- The address is a multicast one: 224 to 239 in the first octet of IPv4, FF in the first octet of IPv6. -/
def isMulticast (address : Json) : Bool :=
  (address.values "ipv4Addr").any (fun a => let n := numberOf ((cut '.' (plainText a)).headD ""); 224 ≤ n && n ≤ 239) ||
  ["ipv6Addr", "ipv6Prefix"].any fun n => (address.values n).any fun a => ((plainText a).toList.takeWhile (· != ':')).length == 4 && (after "ff" (plainText a)).isSome

/-- In a source specific multicast address, the source is a unicast address and the destination a multicast one. -/
abbrev ssmGoesFromOneToMany : Rule (CommonValue "ssm goes from one to many") where
  sources := [⟨"29.571", "5.9.4.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "Ssm"
  demands x := (x.value.values "sourceIpAddr").all (!isMulticast ·) ∧ (x.value.values "destIpAddr").all isMulticast = true
  respected := { type := "Ssm", value := readJson "{\"sourceIpAddr\":{\"ipv4Addr\":\"192.0.2.1\"},\"destIpAddr\":{\"ipv4Addr\":\"232.1.1.1\"}}" }
  broken := { type := "Ssm", value := readJson "{\"sourceIpAddr\":{\"ipv4Addr\":\"192.0.2.1\"},\"destIpAddr\":{\"ipv4Addr\":\"192.0.2.9\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssmGoesFromOneToMany.watch : Watch ssmGoesFromOneToMany where read := commonValues "ssm goes from one to many"

/-- A cell is in an MBS service area if its tracking area is in the list of these, or if the cell itself is in the list of cells. `beside`: the cell and its tracking area; `result`: yes or no. -/
abbrev serviceAreaJoinsCellsAndTrackingAreas : Rule (CommonConclusion "service area joins cells and tracking areas") where
  sources := [⟨"29.571", "5.9.4.4"⟩, ⟨"29.571", "5.9.4.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "MbsServiceArea" && x.field == "has the cell" && !(givenFor x.beside "cell").isEmpty && !(givenFor x.beside "tracking area").isEmpty
  demands x := let inside := (givenFor x.beside "cell").any (fun c => (placesIn ["ncgiList", "*", "cellList", "*"] x.value).any fun d => sameContent 8 (readJson c) d && sameContent 8 d (readJson c)) || (givenFor x.beside "tracking area").any fun t => (placesIn ["taiList", "*"] x.value).any fun d => sameContent 8 (readJson t) d && sameContent 8 d (readJson t); x.result = if inside then "yes" else "no"
  respected := { type := "MbsServiceArea", value := readJson "{\"ncgiList\":[{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"cellList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"0000000a1\"}]}],\"taiList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4306\"}]}", field := "has the cell", beside := [("cell", "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"0000000a1\"}"), ("tracking area", "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"}")], result := "yes" }
  broken := { type := "MbsServiceArea", value := readJson "{\"ncgiList\":[{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"cellList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"0000000a1\"}]}],\"taiList\":[{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4306\"}]}", field := "has the cell", beside := [("cell", "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"nrCellId\":\"0000000a2\"}"), ("tracking area", "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4306\"}")], result := "no" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceAreaJoinsCellsAndTrackingAreas.watch : Watch serviceAreaJoinsCellsAndTrackingAreas where read := commonConclusions "service area joins cells and tracking areas"

def usesIntendedArea : String := "uses the intended service area of a non-terrestrial network"
def mbsLimits : List CommonDuty := [⟨usesIntendedArea, [["the node is not an NG-RAN node"]]⟩,
  ⟨"sends an AMF more than one information transfer for an MBS session in one message that creates or updates its context", [["several MB-UPFs cover the service area of the session"]]⟩,
  ⟨"sends the data of an MBS session to an ingress address", [["a later list of ingress addresses does not have this one"]]⟩, ⟨"notifies an event of a subscription to an MBS session", [["the expiry time of the subscription is past"]]⟩]
def mbsDuties : List CommonDuty := [⟨"passes on the intended service area as it received it", [["the node is an MB-SMF or an AMF"]]⟩,
  ⟨"gives each MB-UPF a part of the service area that is larger than the area served by an AMF or by an AMF set", [["several MB-UPFs cover the service area of the session"]]⟩]
def mbsOptions : List CommonDuty := [⟨"gives mapped cell identities in an MBS service area", [["the cells are those of a non-terrestrial network"]]⟩, ⟨"chooses with the tracking area of the cells an AMF that serves their NG-RAN nodes", [["the service area lists cells"]]⟩,
  ⟨"adds an intended service area to restrict the MBS service area further", [["the node is a NEF or an MBSF", "the session uses a non-terrestrial network"]]⟩]

/-- Only NG-RAN uses an intended service area. When several MB-UPFs cover a session, an AMF receives one information transfer for it in a message that creates or updates the context, no more. Data do not go to an ingress address after others replaced it. Notifications stop when the subscription expires (`mbsLimits`). -/
abbrev mbsNodesRefrain : Rule (DataDeed "mbs nodes refrain") where
  sources := [⟨"29.571", "5.9.4.4"⟩, ⟨"29.571", "5.9.4.6"⟩, ⟨"29.571", "5.9.4.7"⟩, ⟨"29.571", "5.9.4.14"⟩]
  strength := .must
  actors := ["AMF", "MB-SMF", "NEF", "MBSF", "AF"]
  applies x := isCalledFor mbsLimits x
  demands x := x.done = false
  respected := { deed := "uses the intended service area of a non-terrestrial network", told := [("the node is not an NG-RAN node", true)], done := false }
  broken := { deed := "uses the intended service area of a non-terrestrial network", told := [("the node is not an NG-RAN node", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsNodesRefrain.watch : Watch mbsNodesRefrain where read := commonDeeds "mbs nodes refrain"

/-- An MB-SMF and an AMF pass on the intended service area unchanged. When several MB-UPFs cover a session, the area that each serves is larger than the one that an AMF or its set serves (`mbsDuties`). -/
abbrev mbsNodesPassOnAndDivideAreas : Rule (DataDeed "mbs nodes pass on and divide areas") where
  sources := [⟨"29.571", "5.9.4.4"⟩, ⟨"29.571", "5.9.4.6"⟩]
  strength := .must
  actors := ["AMF", "MB-SMF"]
  applies x := isCalledFor mbsDuties x
  demands x := x.done = true
  respected := { deed := "passes on the intended service area as it received it", told := [("the node is an MB-SMF or an AMF", true)], done := true }
  broken := { deed := "passes on the intended service area as it received it", told := [("the node is an MB-SMF or an AMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsNodesPassOnAndDivideAreas.watch : Watch mbsNodesPassOnAndDivideAreas where read := commonDeeds "mbs nodes pass on and divide areas"

/-- The cells of an MBS service area may be mapped cells in a non-terrestrial network, where the NEF or the MBSF may add an intended service area; the tracking area given with the cells may serve to find an AMF (`mbsOptions`). -/
abbrev mbsAreasMayBeUsedOtherwise : Rule (DataDeed "mbs areas may be used otherwise") where
  sources := [⟨"29.571", "5.9.4.4"⟩, ⟨"29.571", "5.9.4.5"⟩]
  strength := .may
  actors := ["NEF", "MBSF", "NF service consumer"]
  applies x := isCalledFor mbsOptions x
  demands x := x.done = true
  respected := { deed := "gives mapped cell identities in an MBS service area", told := [("the cells are those of a non-terrestrial network", true)], done := true }
  broken := { deed := "gives mapped cell identities in an MBS service area", told := [("the cells are those of a non-terrestrial network", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsAreasMayBeUsedOtherwise.watch : Watch mbsAreasMayBeUsedOtherwise where read := commonDeeds "mbs areas may be used otherwise"

/-- Each key of the map of MBS keys stands in it once. -/
abbrev keysOfASecurityContextDiffer : Rule (CommonValue "keys of a security context differ") where
  sources := [⟨"29.571", "5.9.4.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "MbsSecurityContext"
  demands x := (placesIn ["keyList"] x.value).all fun m => (membersOf m).all fun k => ((membersOf m).filter (· == k)).length == 1
  respected := { type := "MbsSecurityContext", value := readJson "{\"keyList\":{\"a\":{\"keyDomainId\":\"AAAA\",\"mskId\":\"AAAAAA==\",\"msk\":\"AAAAAAAAAAAAAAAAAAAAAA==\"},\"b\":{\"keyDomainId\":\"AAAA\",\"mskId\":\"AAAAAA==\",\"msk\":\"AAAAAAAAAAAAAAAAAAAAAA==\"}}}" }
  broken := { type := "MbsSecurityContext", value := readJson "{\"keyList\":{\"a\":{},\"a\":{}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysOfASecurityContextDiffer.watch : Watch keysOfASecurityContextDiffer where read := commonValues "keys of a security context differ"

/-- The identity of the MTK is given when the sender has it, as `mtkID` with the table or as `mtkId` with the OpenAPI description. -/
abbrev availableMtkIsIdentified : Rule (CommonValue "available mtk is identified") where
  sources := [⟨"29.571", "5.9.4.13"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "MbsKeyInfo" ∧ x.holds ["mtkID is available"] = true
  demands x := hasOneOf x.value ["mtkID", "mtkId"] = true
  respected := { type := "MbsKeyInfo", value := readJson "{\"keyDomainId\":\"AAAA\",\"mskId\":\"AAAAAA==\",\"msk\":\"AAAAAAAAAAAAAAAAAAAAAA==\",\"mtkId\":\"AAA=\"}", told := [("mtkID is available", true)] }
  broken := { type := "MbsKeyInfo", value := readJson "{\"keyDomainId\":\"AAAA\",\"mskId\":\"AAAAAA==\",\"msk\":\"AAAAAAAAAAAAAAAAAAAAAA==\"}", told := [("mtkID is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def availableMtkIsIdentified.watch : Watch availableMtkIsIdentified where read := commonValues "available mtk is identified"

/-- For a multicast session in an SNPN, the key domain should be made of the MCC and the MNC, although it may then not be unique. `known`: these three octets, in base64. -/
abbrev keyDomainOfAnSnpnShouldHaveItsPlmn : Rule (CommonValue "key domain of an snpn should have its plmn") where
  sources := [⟨"29.571", "5.9.4.13"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "MbsKeyInfo" ∧ x.holds ["the session is a multicast one in an SNPN"] = true ∧ (x.knows "MCC and MNC in three octets").isEmpty = false
  demands x := (x.knows "MCC and MNC in three octets").contains (x.text "keyDomainId") = true
  respected := { type := "MbsKeyInfo", value := readJson "{\"keyDomainId\":\"YvIQ\",\"mskId\":\"AAAAAA==\",\"msk\":\"AAAAAAAAAAAAAAAAAAAAAA==\"}", told := [("the session is a multicast one in an SNPN", true)], known := [("MCC and MNC in three octets", "YvIQ")] }
  broken := { type := "MbsKeyInfo", value := readJson "{\"keyDomainId\":\"AAAA\",\"mskId\":\"AAAAAA==\",\"msk\":\"AAAAAAAAAAAAAAAAAAAAAA==\"}", told := [("the session is a multicast one in an SNPN", true)], known := [("MCC and MNC in three octets", "YvIQ")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyDomainOfAnSnpnShouldHaveItsPlmn.watch : Watch keyDomainOfAnSnpnShouldHaveItsPlmn where read := commonValues "key domain of an snpn should have its plmn"

/-- In the map of media components, the key of each component is its number. -/
abbrev mediaComponentsStandUnderTheirNumber : Rule (CommonValue "media components stand under their number") where
  sources := [⟨"29.571", "5.9.4.16"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "MbsServiceInfo"
  demands x := (x.value.values "mbsMediaComps").all fun m => match m with | .object l => l.all fun (k, c) => !c.isObject || textIn c "mbsMedCompNum" == k | _ => true
  respected := { type := "MbsServiceInfo", value := readJson "{\"mbsMediaComps\":{\"1\":{\"mbsMedCompNum\":1}}}" }
  broken := { type := "MbsServiceInfo", value := readJson "{\"mbsMediaComps\":{\"2\":{\"mbsMedCompNum\":1}}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mediaComponentsStandUnderTheirNumber.watch : Watch mediaComponentsStandUnderTheirNumber where read := commonValues "media components stand under their number"

/-- The reservation priorities for the component named in this question, the one that prevails first. -/
def priorityOf (question : String) (j : Json) : List String := ((placesIn ["mbsMediaComps", "#"] j).map plainText).flatMap fun k =>
  if question != "reservation priority of component " ++ k then [] else (placesIn ["mbsMediaComps", k, "mbsSdfResPrio"] j ++ j.values "mbsSdfResPrio").map plainText

/-- The reservation priority of a media component applies to its flows, before the one of the service information that holds it; a component without one has that of the service information. `field`: the number of the component after these words; `result`: the priority of its flows. -/
abbrev priorityOfTheComponentPrevails : Rule (CommonConclusion "priority of the component prevails") where
  sources := [⟨"29.571", "5.9.4.16"⟩, ⟨"29.571", "5.9.4.17"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "MbsServiceInfo" && !(priorityOf x.field x.value).isEmpty
  demands x := (priorityOf x.field x.value).head? = some x.result
  respected := { type := "MbsServiceInfo", value := readJson "{\"mbsMediaComps\":{\"1\":{\"mbsMedCompNum\":1,\"mbsSdfResPrio\":\"PRIO_2\"}},\"mbsSdfResPrio\":\"PRIO_5\"}", field := "reservation priority of component 1", result := "PRIO_2" }
  broken := { type := "MbsServiceInfo", value := readJson "{\"mbsMediaComps\":{\"1\":{\"mbsMedCompNum\":1,\"mbsSdfResPrio\":\"PRIO_2\"}},\"mbsSdfResPrio\":\"PRIO_5\"}", field := "reservation priority of component 1", result := "PRIO_5" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityOfTheComponentPrevails.watch : Watch priorityOfTheComponentPrevails where read := commonConclusions "priority of the component prevails"

end FiveG.CommonData
