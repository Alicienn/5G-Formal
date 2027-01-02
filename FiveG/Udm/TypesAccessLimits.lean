import FiveG.Udm.Service

/-! The structured data types for the limits of access in a subscription (29.503 6.1.6.2): what each has, when an attribute is there, what it means, and what the network functions do with it. The rows come from the tables of each clause: name, type, presence and cardinality; where the OpenAPI file differs in a name, a type, a bound or in what is required, it counts. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-- The types for the limits of access in a subscription: the attributes of each, with their presence and the circumstances that the text gives. -/
def accessLimitsTypes : List CommonType := [
  ⟨"CagData", "6.1.6.2.36", [
    need "cagInfos" (.either .emptyObject (.mapFrom (.such isPlmnText) (one "CagInfo"))) "the closed access groups in each network",
    { name := "provisioningTime", form := (one "DateTime"), says := "when the changed groups were provided, as the sign of a change", needed := [[ackPending]], barred := [(ackPending, false)] },
    loose "conditionalCagInfos" (.either .emptyObject (.mapFrom (.such isPlmnText) (one "ConditionalCagInfo"))) "the closed access groups with a condition in each network"], []⟩,
  ⟨"CagInfo", "6.1.6.2.37", [
    need "allowedCagList" (.listFrom 0 none (one "CagId")) "the allowed closed access groups", free "cagOnlyIndicator" .flagValue "whether the UE may come to 5GS over CAG cells only"], []⟩,
  ⟨"ConditionalCagInfo", "6.1.6.2.94", [
    need "allowedCagList" (many "CagId") "the allowed closed access groups", free "cagOnlyIndicator" .flagValue "whether the UE may come to 5GS over CAG cells only",
    { name := "validTimePeriod", form := (one "ValidTimePeriod"), says := "the period for all these groups", optional := true, barred := [(has "cagSpecificValidTimePeriodList", true)] },
    free "cagSpecificValidTimePeriodList" (.mapFrom (one "CagId") (many "ValidTimePeriod")) "the periods of single groups"], []⟩,
  ⟨"PlmnRestriction", "6.1.6.2.74", [
    free "ratRestrictions" (.listFrom 0 none (one "RatType")) "the RAT types that are restricted in the adjacent network",
    free "forbiddenAreas" (.listFrom 0 none (one "Area")) "the forbidden areas in the adjacent network",
    free "serviceAreaRestriction" (one "ServiceAreaRestriction") "the restriction of the service area in the adjacent network",
    free "coreNetworkTypeRestrictions" (.listFrom 0 none (one "CoreNetworkType")) "the restricted core network types in the adjacent network",
    free "accessTypeRestrictions" (.listFrom 0 (some 2) (one "AccessType")) "the restricted access types in the adjacent network",
    free "primaryRatRestrictions" (.listFrom 0 none (one "RatType")) "the RAT types that are restricted as the primary one in the adjacent network",
    free "secondaryRatRestrictions" (.listFrom 0 none (one "RatType")) "the RAT types that are restricted as the secondary one in the adjacent network"], []⟩,
  ⟨"EcRestrictionDataWb", "6.1.6.2.48", [
    free "ecModeARestricted" .flagValue "whether enhanced coverage mode A is restricted", free "ecModeBRestricted" .flagValue "whether enhanced coverage mode B is restricted"], []⟩,
  ⟨"EnhancedCoverageRestrictionData", "6.1.6.2.56", [
    free "plmnEcInfoList" (many "PlmnEcInfo") "the serving networks where enhanced coverage restriction is allowed, each with its configuration"], []⟩,
  ⟨"EdrxParameters", "6.1.6.2.57", [
    need "ratType" (one "RatType") "the RAT type of the eDRX value", need "edrxValue" (.such (bitsIn 4)) "the length of the eDRX cycle, as the four bits of 24.008"], []⟩,
  ⟨"PtwParameters", "6.1.6.2.58", [
    need "operationMode" (one "OperationMode") "the operation mode of the paging time window", need "ptwValue" (.such (bitsIn 4)) "the length of the paging time window, as four bits of 24.008",
    loose "extendedPtwValue" (.such (bitsIn 8)) "the length of the paging time window, as eight bits of 24.008"], []⟩]

/-- What the attributes of one object ask of each other, in the types for the limits of access in a subscription. -/
def accessLimitsBonds : List PolicyBond := [
  ⟨"EcRestrictionDataWb", [], .someOf ["ecModeARestricted", "ecModeBRestricted"]⟩, ⟨"EcRestrictionDataWb", [], .settles "ecModeARestricted" "true" "ecModeBRestricted" "true"⟩,
  ⟨"CagData", [], .calls "cagInfos" ["{}"] ["provisioningTime"]⟩, ⟨"CagData", [], .calls "conditionalCagInfos" ["{}"] ["provisioningTime"]⟩]

/-- The values that a case settles in the types for the limits of access in a subscription, each as a text. -/
def accessLimitsCases : List CommonCase := [
  ⟨"EdrxParameters", "ratType", [], ["EUTRA", "NBIOT", "LTE-M", "NR", "NR_REDCAP", "NR_EREDCAP"]⟩]

/-- What the values of attributes in the types for the limits of access in a subscription mean, those of an absent attribute included, with an empty text. -/
def accessLimitsMeanings : List PolicyMeaning := [
  ⟨"CagInfo", "cagOnlyIndicator", "true", "the UE may come to 5GS over CAG cells only", false⟩, ⟨"CagInfo", "cagOnlyIndicator", "false", "the UE is not limited to CAG cells", false⟩,
  ⟨"CagInfo", "cagOnlyIndicator", "", "the UE is not limited to CAG cells", false⟩, ⟨"ConditionalCagInfo", "cagOnlyIndicator", "true", "the UE may come to 5GS over CAG cells only", false⟩,
  ⟨"ConditionalCagInfo", "cagOnlyIndicator", "false", "the UE is not limited to CAG cells", false⟩, ⟨"ConditionalCagInfo", "cagOnlyIndicator", "", "the UE is not limited to CAG cells", false⟩,
  ⟨"EcRestrictionDataWb", "ecModeARestricted", "true", "enhanced coverage mode A is restricted", false⟩,
  ⟨"EcRestrictionDataWb", "ecModeARestricted", "false", "enhanced coverage mode A is not restricted", false⟩,
  ⟨"EcRestrictionDataWb", "ecModeARestricted", "", "enhanced coverage mode A is not restricted", false⟩,
  ⟨"EcRestrictionDataWb", "ecModeBRestricted", "true", "enhanced coverage mode B is restricted", false⟩,
  ⟨"EcRestrictionDataWb", "ecModeBRestricted", "false", "enhanced coverage mode B is not restricted", false⟩,
  ⟨"EcRestrictionDataWb", "ecModeBRestricted", "", "enhanced coverage mode B is not restricted", false⟩, ⟨"CagData", "cagInfos", "{}", "no CAG is subscribed in any network", false⟩,
  ⟨"CagData", "conditionalCagInfos", "{}", "no CAG is subscribed in any network", false⟩]

/-- What the network functions do with the limits of access in a subscription. -/
def accessLimitsDuties : List UdmDuty := [
  ⟨["UDM"], "gives the closed access groups of all networks", [["provisioningTime is there"]]⟩,
  ⟨["AMF"], "updates the UE with the closed access groups of all networks", [["it received provisioningTime with the closed access groups"]]⟩,
  ⟨["UDM"], "sets the state of the closed access groups in the UE back to WAITING_FOR_ACK in the UDR", [["the roaming UE changed its visited network"], ["another PEI came together with the SUPI"]]⟩,
  ⟨["UDM"], "sends the new AMF the closed access groups of all networks with provisioningTime", [["the roaming UE changed its visited network"]]⟩,
  ⟨["AMF"], "takes the closed access group as allowed for good", [["the group has neither a period of its own nor a common one"]]⟩,
  ⟨["UDM"], "pairs ratType and edrxValue as 24.008 10.5.5.32 does", [["it gives EdrxParameters"]]⟩,
  ⟨["UDM"], "pairs the operation mode with its paging time window as 24.008 10.5.5.32 does", [["it gives PtwParameters"]]⟩,
  ⟨["AMF"], "discards the value 5GC of coreNetworkTypeRestrictions of an adjacent network", [["it received coreNetworkTypeRestrictions with 5GC for the adjacent network"]]⟩]

/-- What the network functions do not do with the limits of access in a subscription. -/
def accessLimitsProhibitions : List UdmDuty := [
  ⟨["AMF"], "uses ptwValue", [["the operation mode is none of WB_S1, NB_S1, WB_N1 and NB_N1"], ["extendedPtwValue is there"]]⟩,
  ⟨["AMF"], "uses extendedPtwValue", [["the operation mode is none of NR_N1, NR_N1_REDCAP and NR_N1_EREDCAP"]]⟩]

/-- What the network functions should do with the limits of access in a subscription. -/
def accessLimitsAdvice : List UdmDuty := [
  ⟨["UDM"], "gives only the closed access groups that count for the serving network", [["provisioningTime is absent"]]⟩,
  ⟨["UDM"], "gives the closed access group in cagInfos", [["the group has neither a period of its own nor a common one"]]⟩]

/-- What the network functions should not do with the limits of access in a subscription. -/
def accessLimitsWarnings : List UdmDuty := [
  ⟨["UDM"], "sends the closed access groups that have validity periods", [["the consumer does not support the feature Cag-Info-With-Validity-Periods"]]⟩]

/-- What the network functions may do with the limits of access in a subscription. -/
def accessLimitsOptions : List UdmDuty := [
  ⟨["UDM"], "gives closed access groups with validity periods in cagInfos without their periods", [["the consumer does not support the feature Cag-Info-With-Validity-Periods", "its local policies allow it"]]⟩]

/-! ## The rules -/

/-- Every object of the types for the limits of access in a subscription is as its table says (`accessLimitsTypes`): each mandatory attribute is there once, each other one at most once, and each has the type, the bounds and the number of elements of its row. What stands inside an attribute with a type of its own is judged with that type. An object may have more attributes than these. -/
abbrev typesOfAccessLimitsHaveTheirAttributes : Rule (CommonValue "types of access limits have their attributes") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩, ⟨"29.503", "6.1.6.2.37"⟩, ⟨"29.503", "6.1.6.2.48"⟩, ⟨"29.503", "6.1.6.2.56"⟩, ⟨"29.503", "6.1.6.2.57"⟩, ⟨"29.503", "6.1.6.2.58"⟩, ⟨"29.503", "6.1.6.2.74"⟩,
    ⟨"29.503", "6.1.6.2.94"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessLimitsTypes
  demands x := hasItsAttributes accessLimitsTypes x
  respected := { type := "CagData", value := readJson "{\"cagInfos\":{\"123-45\":{\"allowedCagList\":[\"0000000a\"]}}}" }
  broken := { type := "CagData", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typesOfAccessLimitsHaveTheirAttributes.watch : Watch typesOfAccessLimitsHaveTheirAttributes where read := sdmValues "types of access limits have their attributes"

/-- In the types for the limits of access in a subscription, an attribute is there in each case for which its row calls for it (`needed` in `accessLimitsTypes`). -/
abbrev neededAttributesOfAccessLimitsAreGiven : Rule (CommonValue "needed attributes of access limits are given") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessLimitsTypes && !(neededIn accessLimitsTypes x).isEmpty
  demands x := (neededIn accessLimitsTypes x).all fun r => x.value.has r.name
  respected := { type := "CagData", value := readJson "{\"cagInfos\":{\"123-45\":{\"allowedCagList\":[\"0000000a\"]}},\"provisioningTime\":\"2026-05-01T10:00:00Z\"}", told := [(ackPending, true)] }
  broken := { type := "CagData", value := readJson "{\"cagInfos\":{\"123-45\":{\"allowedCagList\":[\"0000000a\"]}}}", told := [(ackPending, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfAccessLimitsAreGiven.watch : Watch neededAttributesOfAccessLimitsAreGiven where read := sdmValues "needed attributes of access limits are given"

/-- In the types for the limits of access in a subscription, an attribute is absent when a condition of its row shuts it out, or when its row lets it be given in certain cases only and none of them is there (`barred` and `offered` in `accessLimitsTypes`). -/
abbrev attributesOfAccessLimitsStayInTheirCase : Rule (CommonValue "attributes of access limits stay in their case") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩, ⟨"29.503", "6.1.6.2.94"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessLimitsTypes && !(shutOutIn accessLimitsTypes x).isEmpty
  demands x := (shutOutIn accessLimitsTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "CagData", value := readJson "{\"cagInfos\":{\"123-45\":{\"allowedCagList\":[\"0000000a\"]}}}", told := [(ackPending, false)] }
  broken := { type := "CagData", value := readJson "{\"cagInfos\":{\"123-45\":{\"allowedCagList\":[\"0000000a\"]}},\"provisioningTime\":\"2026-05-01T10:00:00Z\"}", told := [(ackPending, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAccessLimitsStayInTheirCase.watch : Watch attributesOfAccessLimitsStayInTheirCase where read := sdmValues "attributes of access limits stay in their case"

/-- In the types for the limits of access in a subscription, the sender may give each attribute that its row leaves open and that no condition asks for or shuts out. -/
abbrev optionalAttributesOfAccessLimitsMayBeGiven : Rule (CommonValue "optional attributes of access limits may be given") where
  sources := [⟨"29.503", "6.1.6.2.37"⟩, ⟨"29.503", "6.1.6.2.48"⟩, ⟨"29.503", "6.1.6.2.56"⟩, ⟨"29.503", "6.1.6.2.74"⟩, ⟨"29.503", "6.1.6.2.94"⟩]
  strength := .may
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessLimitsTypes && !(openIn accessLimitsTypes x).isEmpty
  demands x := (openIn accessLimitsTypes x).any fun r => x.value.has r.name
  respected := { type := "CagInfo", value := readJson "{\"allowedCagList\":[\"0000000a\"],\"cagOnlyIndicator\":true}" }
  broken := { type := "CagInfo", value := readJson "{\"allowedCagList\":[\"0000000a\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfAccessLimitsMayBeGiven.watch : Watch optionalAttributesOfAccessLimitsMayBeGiven where read := sdmValues "optional attributes of access limits may be given"

/-- In the types for the limits of access in a subscription, an attribute that is there gives what its row names, as the sender knows it (`says` in `accessLimitsTypes`). -/
abbrev attributesOfAccessLimitsSayWhatIsKnown : Rule (CommonValue "attributes of access limits say what is known") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩, ⟨"29.503", "6.1.6.2.37"⟩, ⟨"29.503", "6.1.6.2.48"⟩, ⟨"29.503", "6.1.6.2.56"⟩, ⟨"29.503", "6.1.6.2.57"⟩, ⟨"29.503", "6.1.6.2.58"⟩, ⟨"29.503", "6.1.6.2.74"⟩,
    ⟨"29.503", "6.1.6.2.94"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := x.isOf accessLimitsTypes && !(knownIn accessLimitsTypes x).isEmpty
  demands x := (knownIn accessLimitsTypes x).all (givesWhatIsKnown x)
  respected := { type := "CagInfo", value := readJson "{\"allowedCagList\":[\"0000000a\"],\"cagOnlyIndicator\":true}", known := [("whether the UE may come to 5GS over CAG cells only", "true")] }
  broken := { type := "CagInfo", value := readJson "{\"allowedCagList\":[\"0000000a\"],\"cagOnlyIndicator\":true}", known := [("whether the UE may come to 5GS over CAG cells only", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAccessLimitsSayWhatIsKnown.watch : Watch attributesOfAccessLimitsSayWhatIsKnown where read := sdmValues "attributes of access limits say what is known"

/-- In the types for the limits of access in a subscription, the attributes of an object keep to what the text asks of them together (`accessLimitsBonds`). -/
abbrev attributesOfAccessLimitsKeepTheirBonds : Rule (CommonValue "attributes of access limits keep their bonds") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩, ⟨"29.503", "6.1.6.2.48"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(bondsFor accessLimitsBonds x).isEmpty
  demands x := (bondsFor accessLimitsBonds x).all (bondHolds x)
  respected := { type := "EcRestrictionDataWb", value := readJson "{\"ecModeARestricted\":true,\"ecModeBRestricted\":true}" }
  broken := { type := "EcRestrictionDataWb", value := readJson "{\"ecModeARestricted\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfAccessLimitsKeepTheirBonds.watch : Watch attributesOfAccessLimitsKeepTheirBonds where read := sdmValues "attributes of access limits keep their bonds"

/-- In the types for the limits of access in a subscription, an attribute that is there has, in each case of `accessLimitsCases`, one of the values of the row. -/
abbrev valuesOfAccessLimitsFitTheirCase : Rule (CommonValue "values of access limits fit their case") where
  sources := [⟨"29.503", "6.1.6.2.57"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(casesIn accessLimitsCases x).isEmpty
  demands x := (casesIn accessLimitsCases x).all fun c => c.values.contains (x.text c.field)
  respected := { type := "EdrxParameters", value := readJson "{\"ratType\":\"EUTRA\",\"edrxValue\":\"0101\"}" }
  broken := { type := "EdrxParameters", value := readJson "{\"edrxValue\":\"0101\",\"ratType\":\"OTHER\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfAccessLimitsFitTheirCase.watch : Watch valuesOfAccessLimitsFitTheirCase where read := sdmValues "values of access limits fit their case"

/-- The sender who wants to say something with an attribute of the types for the limits of access in a subscription writes the value that means it, or leaves the attribute out where its absence means it (`accessLimitsMeanings`). -/
abbrev valuesOfAccessLimitsAreWrittenWithTheirMeaning : Rule (CommonValue "values of access limits are written with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩, ⟨"29.503", "6.1.6.2.37"⟩, ⟨"29.503", "6.1.6.2.48"⟩, ⟨"29.503", "6.1.6.2.94"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meantIn accessLimitsMeanings x).isEmpty
  demands x := saysWhatIsWanted accessLimitsMeanings x
  respected := { type := "CagInfo", value := readJson "{\"allowedCagList\":[\"0000000a\"],\"cagOnlyIndicator\":true}", known := [("meaning of cagOnlyIndicator", "the UE may come to 5GS over CAG cells only")] }
  broken := { type := "CagInfo", value := readJson "{\"allowedCagList\":[\"0000000a\"],\"cagOnlyIndicator\":false}", known := [("meaning of cagOnlyIndicator", "the UE may come to 5GS over CAG cells only")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfAccessLimitsAreWrittenWithTheirMeaning.watch : Watch valuesOfAccessLimitsAreWrittenWithTheirMeaning where read := sdmValues "values of access limits are written with their meaning"

/-- The receiver takes from an attribute of the types for the limits of access in a subscription, or from its absence, what the table says (`accessLimitsMeanings`). -/
abbrev valuesOfAccessLimitsAreReadWithTheirMeaning : Rule (CommonConclusion "values of access limits are read with their meaning") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩, ⟨"29.503", "6.1.6.2.37"⟩, ⟨"29.503", "6.1.6.2.48"⟩, ⟨"29.503", "6.1.6.2.94"⟩]
  strength := .must
  actors := ["UDM", "AMF"]
  applies x := !(meaningsRead accessLimitsMeanings x).isEmpty
  demands x := (meaningsRead accessLimitsMeanings x).any fun m => x.result == m.says
  respected := { type := "CagInfo", value := readJson "{\"allowedCagList\":[\"0000000a\"],\"cagOnlyIndicator\":true}", field := "cagOnlyIndicator", result := "the UE may come to 5GS over CAG cells only" }
  broken := { type := "CagInfo", value := readJson "{\"allowedCagList\":[\"0000000a\"],\"cagOnlyIndicator\":true}", field := "cagOnlyIndicator", result := "the UE is not limited to CAG cells" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesOfAccessLimitsAreReadWithTheirMeaning.watch : Watch valuesOfAccessLimitsAreReadWithTheirMeaning where read := commonConclusions "values of access limits are read with their meaning"

/-- Each deed of `accessLimitsDuties` is done in its case: UDM gives the closed access groups of all networks; AMF updates the UE with the closed access groups of all networks; UDM sets the state of the closed access groups in the UE back to WAITING_FOR_ACK in the UDR; UDM sends the new AMF the closed access groups of all networks with provisioningTime; AMF takes the closed access group as allowed for good; UDM pairs ratType and edrxValue as 24.008 10.5.5.32 does; UDM pairs the operation mode with its paging time window as 24.008 10.5.5.32 does; AMF discards the value 5GC of coreNetworkTypeRestrictions of an adjacent network. -/
abbrev dutiesOnAccessLimitsAreDone : Rule (AmfDeed "duties on access limits are done") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩, ⟨"29.503", "6.1.6.2.57"⟩, ⟨"29.503", "6.1.6.2.58"⟩, ⟨"29.503", "6.1.6.2.74"⟩, ⟨"29.503", "6.1.6.2.94"⟩]
  strength := .must
  actors := ["AMF", "UDM"]
  applies x := dueIn accessLimitsDuties x
  demands x := x.done
  respected := { nfType := "UDM", deed := "gives the closed access groups of all networks", told := [("provisioningTime is there", true)], done := true }
  broken := { nfType := "UDM", deed := "gives the closed access groups of all networks", told := [("provisioningTime is there", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dutiesOnAccessLimitsAreDone.watch : Watch dutiesOnAccessLimitsAreDone where read := amfDeeds "duties on access limits are done"

/-- Each deed of `accessLimitsProhibitions` is not done in its case: AMF uses ptwValue; AMF uses extendedPtwValue. -/
abbrev prohibitionsOnAccessLimitsAreKept : Rule (AmfDeed "prohibitions on access limits are kept") where
  sources := [⟨"29.503", "6.1.6.2.58"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := dueIn accessLimitsProhibitions x
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "uses ptwValue", told := [("the operation mode is none of WB_S1, NB_S1, WB_N1 and NB_N1", true)], done := false }
  broken := { nfType := "AMF", deed := "uses ptwValue", told := [("the operation mode is none of WB_S1, NB_S1, WB_N1 and NB_N1", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prohibitionsOnAccessLimitsAreKept.watch : Watch prohibitionsOnAccessLimitsAreKept where read := amfDeeds "prohibitions on access limits are kept"

/-- Each deed of `accessLimitsAdvice` should be done in its case: UDM gives only the closed access groups that count for the serving network; UDM gives the closed access group in cagInfos. -/
abbrev adviceOnAccessLimitsIsFollowed : Rule (AmfDeed "advice on access limits is followed") where
  sources := [⟨"29.503", "6.1.6.2.36"⟩, ⟨"29.503", "6.1.6.2.94"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := dueIn accessLimitsAdvice x
  demands x := x.done
  respected := { nfType := "UDM", deed := "gives only the closed access groups that count for the serving network", told := [("provisioningTime is absent", true)], done := true }
  broken := { nfType := "UDM", deed := "gives only the closed access groups that count for the serving network", told := [("provisioningTime is absent", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceOnAccessLimitsIsFollowed.watch : Watch adviceOnAccessLimitsIsFollowed where read := amfDeeds "advice on access limits is followed"

/-- Each deed of `accessLimitsWarnings` should not be done in its case: UDM sends the closed access groups that have validity periods. -/
abbrev adviceAgainstMisuseOfAccessLimitsIsFollowed : Rule (AmfDeed "advice against misuse of access limits is followed") where
  sources := [⟨"29.503", "6.1.6.2.94"⟩]
  strength := .should
  actors := ["UDM"]
  applies x := dueIn accessLimitsWarnings x
  demands x := x.done == false
  respected := { nfType := "UDM", deed := "sends the closed access groups that have validity periods", told := [("the consumer does not support the feature Cag-Info-With-Validity-Periods", true)], done := false }
  broken := { nfType := "UDM", deed := "sends the closed access groups that have validity periods", told := [("the consumer does not support the feature Cag-Info-With-Validity-Periods", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adviceAgainstMisuseOfAccessLimitsIsFollowed.watch : Watch adviceAgainstMisuseOfAccessLimitsIsFollowed where read := amfDeeds "advice against misuse of access limits is followed"

/-- Each deed of `accessLimitsOptions` may be done in its case: UDM gives closed access groups with validity periods in cagInfos without their periods. -/
abbrev optionsOnAccessLimitsMayBeUsed : Rule (AmfDeed "options on access limits may be used") where
  sources := [⟨"29.503", "6.1.6.2.94"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := dueIn accessLimitsOptions x
  demands x := x.done
  respected := { nfType := "UDM", deed := "gives closed access groups with validity periods in cagInfos without their periods", told := [("the consumer does not support the feature Cag-Info-With-Validity-Periods", true), ("its local policies allow it", true)], done := true }
  broken := { nfType := "UDM", deed := "gives closed access groups with validity periods in cagInfos without their periods", told := [("the consumer does not support the feature Cag-Info-With-Validity-Periods", true), ("its local policies allow it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionsOnAccessLimitsMayBeUsed.watch : Watch optionsOnAccessLimitsMayBeUsed where read := amfDeeds "options on access limits may be used"

/-! ## The subject -/

def accessLimitsSubject : Subject where
  title := "5G UDM subscriber data: the limits of access in a subscription"
  members := [⟨typesOfAccessLimitsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfAccessLimitsAreGiven.watch⟩, ⟨attributesOfAccessLimitsStayInTheirCase.watch⟩,
    ⟨optionalAttributesOfAccessLimitsMayBeGiven.watch⟩, ⟨attributesOfAccessLimitsSayWhatIsKnown.watch⟩, ⟨attributesOfAccessLimitsKeepTheirBonds.watch⟩, ⟨valuesOfAccessLimitsFitTheirCase.watch⟩,
    ⟨valuesOfAccessLimitsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfAccessLimitsAreReadWithTheirMeaning.watch⟩, ⟨dutiesOnAccessLimitsAreDone.watch⟩, ⟨prohibitionsOnAccessLimitsAreKept.watch⟩,
    ⟨adviceOnAccessLimitsIsFollowed.watch⟩, ⟨adviceAgainstMisuseOfAccessLimitsIsFollowed.watch⟩, ⟨optionsOnAccessLimitsMayBeUsed.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 typesOfAccessLimitsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfAccessLimitsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfAccessLimitsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 optionalAttributesOfAccessLimitsMayBeGiven.respected ++
    SmPolicy.courseOfPolicyValue 5 attributesOfAccessLimitsSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfAccessLimitsKeepTheirBonds.respected ++
    SmPolicy.courseOfPolicyValue 7 valuesOfAccessLimitsFitTheirCase.respected ++ SmPolicy.courseOfPolicyValue 8 valuesOfAccessLimitsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 9 valuesOfAccessLimitsAreReadWithTheirMeaning.respected ++ courseOfAmfDeed 10 dutiesOnAccessLimitsAreDone.respected ++
    courseOfAmfDeed 11 prohibitionsOnAccessLimitsAreKept.respected ++ courseOfAmfDeed 12 adviceOnAccessLimitsIsFollowed.respected ++
    courseOfAmfDeed 13 adviceAgainstMisuseOfAccessLimitsIsFollowed.respected ++ courseOfAmfDeed 14 optionsOnAccessLimitsMayBeUsed.respected
  together := Or.inr (by decide +kernel)

end FiveG.Udm
