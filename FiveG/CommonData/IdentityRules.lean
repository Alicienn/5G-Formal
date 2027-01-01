import FiveG.CommonData.Readings

/-! Identities and numbers of subscribers, equipment, networks, cells and nodes: how their strings are made, and what a receiver takes from them (29.571 5.2.2, 5.3, 5.4.2, 5.4.4). -/
namespace FiveG.CommonData
open FiveG.Sbi

/-- Every object of the GUAMI and the network identity is as its table says: each mandatory attribute is there once, each other one at most once, and each has the type, the range and the number of elements of its row. The tables are in `identityTypes`. An object may have more attributes than these. -/
abbrev identityObjectsHaveTheirAttributes : Rule (CommonValue "identity objects have their attributes") where
  sources := [⟨"29.571", "5.3.4.1"⟩, ⟨"29.571", "5.3.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf identityTypes
  demands x := fitsType x.type x.value
  respected := { type := "Guami", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"amfId\":\"01a2b3\"}" }
  broken := { type := "Guami", value := readJson "{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityObjectsHaveTheirAttributes.watch : Watch identityObjectsHaveTheirAttributes where read := commonValues "identity objects have their attributes"

/-- In the GUAMI and the network identity, the attributes of an object agree with each other as the table or its note asks: one at least, one alone, both or none, one with another, or one according to the value of another (the bonds of `identityTypes`). -/
abbrev networkIdentityHasACode : Rule (CommonValue "network identity has a code") where
  sources := [⟨"29.571", "5.3.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf identityTypes && !(bondsOf x.type).isEmpty
  demands x := (bondsOf x.type).all fun b => b.holds x.value
  respected := { type := "NetworkId", value := readJson "{\"mcc\":\"262\"}" }
  broken := { type := "NetworkId", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkIdentityHasACode.watch : Watch networkIdentityHasACode where read := commonValues "network identity has a code"

/-- In the GUAMI and the network identity, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `identityTypes`). -/
abbrev identityAttributesSayWhatIsKnown : Rule (CommonValue "identity attributes say what is known") where
  sources := [⟨"29.571", "5.3.4.1"⟩, ⟨"29.571", "5.3.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isOf identityTypes && (knownRows x).any (·.wanted.isEmpty)
  demands x := ((knownRows x).filter (·.wanted.isEmpty)).all (givesWhatIsKnown x)
  respected := { type := "NetworkId", value := readJson "{\"mcc\":\"262\"}", known := [("country", "\"262\"")] }
  broken := { type := "NetworkId", value := readJson "{\"mcc\":\"263\"}", known := [("country", "\"262\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityAttributesSayWhatIsKnown.watch : Watch identityAttributesSayWhatIsKnown where read := commonValues "identity attributes say what is known"

/-- The kinds of identity that each type can carry. -/
def kindsOfIdentity : List (String × List String) := [("Supi", supiKinds), ("Gpsi", gpsiKinds), ("VarUeId", supiKinds ++ gpsiKinds), ("SupiOrSuci", supiKinds ++ ["SUCI"]), ("Pei", peiKinds), ("ExternalGroupId", ["External Group Identifier"]),
  ("NgeNbId", ngeNbKinds), ("ENbId", eNbKinds)]

/-- An identity of a known kind has the form of this kind, its beginning above all: `imsi-`, `nai-`, `gci-`, `gli-`, `msisdn-`, `extid-`, `extgroupid-`, `suci-`, `imei-`, `imeisv-`, `mac-`, `eui-`, and for a base station the name of the sort of its identity. A MAC address that cannot serve as the identity of the equipment ends with `-untrusted` (`identities`). The kind is one that the type can carry (`kindsOfIdentity`). `known`: the kind, and the identity itself. -/
abbrev identityIsWrittenWithItsKind : Rule (CommonValue "identity is written with its kind") where
  sources := [⟨"29.571", "5.2.2"⟩, ⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := kindsOfIdentity.any (·.1 == x.type) && !(x.knows "kind").isEmpty
  demands x := (x.knows "kind").all (fun k => isIdentity [k] x.text && kindsOfIdentity.any fun (t, l) => t == x.type && l.contains k) && (x.knows "identity").all fun i => standsIn i.toList x.text.toList
  respected := { type := "Pei", value := readJson "\"imei-012345678901234\"", known := [("kind", "IMEI"), ("identity", "012345678901234")] }
  broken := { type := "Pei", value := readJson "\"012345678901234\"", known := [("kind", "IMEI"), ("identity", "012345678901234")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityIsWrittenWithItsKind.watch : Watch identityIsWrittenWithItsKind where read := commonValues "identity is written with its kind"

/-- A SUPI has only lower-case letters, digits and hyphens, the characters of the convention lower-with-hyphen of 29.501 5.1.1, so that it can be part of a URI. A network specific identifier, with its at sign and its dots, cannot be written so (problem 29.571/2); the rule keeps to the sentence. -/
abbrev supiFitsInAUri : Rule (CommonValue "supi fits in a uri") where
  sources := [⟨"29.571", "5.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "Supi"
  demands x := x.text.toList.all fun c => c.isLower || c.isDigit || c == '-'
  respected := { type := "Supi", value := readJson "\"imsi-262011234567890\"" }
  broken := { type := "Supi", value := readJson "\"IMSI-262011234567890\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiFitsInAUri.watch : Watch supiFitsInAUri where read := commonValues "supi fits in a uri"

/-- The sender of an NF instance ID should write its hexadecimal letters in lower case. -/
abbrev instanceShouldBeInLowerCase : Rule (CommonValue "instance should be in lower case") where
  sources := [⟨"29.571", "5.3.2"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "NfInstanceId"
  demands x := !x.text.toList.any Char.isUpper
  respected := { type := "NfInstanceId", value := readJson "\"4ace9d34-2c69-4f99-92d5-a73a3fe8e23b\"" }
  broken := { type := "NfInstanceId", value := readJson "\"4ACE9D34-2C69-4F99-92D5-A73A3FE8E23B\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instanceShouldBeInLowerCase.watch : Watch instanceShouldBeInLowerCase where read := commonValues "instance should be in lower case"

/-- An NF accepts as an NF instance ID a UUID of any version. -/
abbrev everyUuidIsAcceptedForAnInstance : Rule (CommonConclusion "every uuid is accepted for an instance") where
  sources := [⟨"29.571", "5.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "NfInstanceId" && x.field == "accepted" && isUuid (textIn x.value "")
  demands x := x.result = "yes"
  respected := { type := "NfInstanceId", value := readJson "\"4ace9d34-2c69-1f99-92d5-a73a3fe8e23b\"", field := "accepted", result := "yes" }
  broken := { type := "NfInstanceId", value := readJson "\"4ace9d34-2c69-1f99-92d5-a73a3fe8e23b\"", field := "accepted", result := "no" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyUuidIsAcceptedForAnInstance.watch : Watch everyUuidIsAcceptedForAnInstance where read := commonConclusions "every uuid is accepted for an instance"

/-- The first part of the identity of a group is the number, in hexadecimal digits, of the service for which it is used. `known`: the number. -/
abbrev groupIdentityNamesItsService : Rule (CommonValue "group identity names its service") where
  sources := [⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "GroupId" && !(x.knows "service").isEmpty
  demands x := (x.knows "service").all fun n => hexValue ((cut '-' x.text).headD "") = n
  respected := { type := "GroupId", value := readJson "\"00000003-262-01-0a\"", known := [("service", "3")] }
  broken := { type := "GroupId", value := readJson "\"00000001-262-01-0a\"", known := [("service", "3")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupIdentityNamesItsService.watch : Watch groupIdentityNamesItsService where read := commonValues "group identity names its service"

/-- Outside the home PLMN, no identity of a group is sent whose service has a number above 1000, unless a roaming agreement allows it: these numbers are for the operator alone. -/
abbrev operatorGroupsStayAtHome : Rule (CommonValue "operator groups stay at home") where
  sources := [⟨"29.571", "5.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "GroupId" && x.holds ["the value leaves the home PLMN"] && !x.holds ["a roaming agreement allows it"]
  demands x := decide (1000 < numberOf (hexValue ((cut '-' x.text).headD ""))) = false
  respected := { type := "GroupId", value := readJson "\"00000001-262-01-0a\"", told := [("the value leaves the home PLMN", true), ("a roaming agreement allows it", false)] }
  broken := { type := "GroupId", value := readJson "\"000003e9-262-01-0a\"", told := [("the value leaves the home PLMN", true), ("a roaming agreement allows it", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operatorGroupsStayAtHome.watch : Watch operatorGroupsStayAtHome where read := commonValues "operator groups stay at home"

/-- The strings that write a number in hexadecimal digits, the highest ones first: the type, and the attribute if it is not the value itself. In `NgeNbId` and `ENbId` the number comes behind the name of its sort. -/
def hexadecimalStrings : List (String × String) := [("Tac", ""), ("AmfRegionId", ""), ("AmfSetId", ""), ("EutraCellId", ""), ("NrCellId", ""), ("N3IwfId", ""), ("WAgfId", ""), ("TngfId", ""), ("NgeNbId", ""), ("ENbId", ""), ("Snssai", "sd"), ("ExtSnssai", "sd"), ("SdRange", "start"), ("SdRange", "end"), ("N3gaLocation", "n3IwfId"), ("GNbId", "gNBValue")]
/-- What a sender calls the number to write. -/
def numberIn (field : String) : String := if field == "" then "number" else "number in " ++ field

/-- The code of a tracking area, the identity of an AMF region, of an AMF set, of a cell, of an N3IWF, W-AGF, TNGF or base station, and an SD are written in hexadecimal digits from the four highest bits to the four lowest, with zeros before them to fill the digits. `known`: the number. -/
abbrev hexadecimalStringsWriteTheirNumber : Rule (CommonValue "hexadecimal strings write their number") where
  sources := [⟨"29.571", "5.3.2"⟩, ⟨"29.571", "5.4.2"⟩, ⟨"29.571", "5.4.4.2"⟩, ⟨"29.571", "5.4.4.10"⟩, ⟨"29.571", "5.4.4.29"⟩, ⟨"29.571", "5.4.4.67"⟩, ⟨"29.571", "5.4.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := hexadecimalStrings.any fun (t, n) => t == x.type && !(x.knows (numberIn n)).isEmpty
  demands x := hexadecimalStrings.all fun (t, n) => t != x.type || (x.knows (numberIn n)).all fun k => hexValue (x.text n) == k
  respected := { type := "Tac", value := readJson "\"4305\"", known := [("number", "17157")] }
  broken := { type := "Tac", value := readJson "\"0543\"", known := [("number", "17157")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hexadecimalStringsWriteTheirNumber.watch : Watch hexadecimalStringsWriteTheirNumber where read := commonValues "hexadecimal strings write their number"

/-- The value of a gNB ID has as many digits as its length in bits needs, the first one completed with zero bits: 6 digits for 22 to 24 bits, 7 for 25 to 28, 8 for 29 to 32. Its number fits in this length. -/
abbrev gnbIdentityFillsItsDigits : Rule (CommonValue "gnb identity fills its digits") where
  sources := [⟨"29.571", "5.4.4.29"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "GNbId"
  demands x := (x.text "gNBValue").toList.length = (numberOf (x.text "bitLength") + 3) / 4 ∧ numberOf (hexValue (x.text "gNBValue")) < 2 ^ numberOf (x.text "bitLength")
  respected := { type := "GNbId", value := readJson "{\"bitLength\":22,\"gNBValue\":\"2A3F47\"}" }
  broken := { type := "GNbId", value := readJson "{\"bitLength\":22,\"gNBValue\":\"002A3F47\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gnbIdentityFillsItsDigits.watch : Watch gnbIdentityFillsItsDigits where read := commonValues "gnb identity fills its digits"

/-- How the name of an NF set or of an NF service set writes each part that a sender knows. -/
def partsOfSetNames : List (String × (String → String)) := [("set", ("set" ++ ·)), ("NF type", (· ++ "set")), ("service name", ("sn" ++ ·)), ("NF instance", ("nfi" ++ ·)), ("NID", ("nid" ++ ·)), ("MNC", fun n => "mnc" ++ threeDigits n), ("MCC", ("mcc" ++ ·))]

/-- The name of an NF set or of an NF service set has the set, the NF type in small letters or the service and the NF instance, the network identifier for an SNPN, and the country and the network to which the set belongs, with a zero before an MNC of two digits (`partsOfSetNames`). `known`: these parts. -/
abbrev setNameHasItsParts : Rule (CommonValue "set name has its parts") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["NfSetId", "NfServiceSetId"].contains x.type && partsOfSetNames.any fun (k, _) => !(x.knows k).isEmpty
  demands x := partsOfSetNames.all fun (k, write) => (x.knows k).all fun v => (cut '.' x.text).any (sameText (write v))
  respected := { type := "NfSetId", value := readJson "\"set12.pcfset.5gc.mnc012.mcc345\"", known := [("NF type", "PCF"), ("MNC", "12"), ("MCC", "345")] }
  broken := { type := "NfSetId", value := readJson "\"set12.pcfset.5gc.mnc120.mcc345\"", known := [("NF type", "PCF"), ("MNC", "12"), ("MCC", "345")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setNameHasItsParts.watch : Watch setNameHasItsParts where read := commonValues "set name has its parts"

/-- An AMF ID is made of the region in its 8 highest bits, the set in the next 10 and the pointer in the last 6. `known`: these three numbers. -/
abbrev amfIdentityHasItsThreeParts : Rule (CommonValue "amf identity has its three parts") where
  sources := [⟨"29.571", "5.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "AmfId" && ["region", "set", "pointer"].all fun k => !(x.knows k).isEmpty
  demands x := (x.knows "region").all fun r => (x.knows "set").all fun s => (x.knows "pointer").all fun p => hexValue x.text = toString (numberOf r * 65536 + numberOf s * 64 + numberOf p)
  respected := { type := "AmfId", value := readJson "\"010041\"", known := [("region", "1"), ("set", "1"), ("pointer", "1")] }
  broken := { type := "AmfId", value := readJson "\"010101\"", known := [("region", "1"), ("set", "1"), ("pointer", "1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfIdentityHasItsThreeParts.watch : Watch amfIdentityHasItsThreeParts where read := commonValues "amf identity has its three parts"

/-- A tracking area code of two octets is written with four digits and an extended one, of three octets, with six. `known`: the number of octets. -/
abbrev trackingAreaCodeHasItsLength : Rule (CommonValue "tracking area code has its length") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "Tac" && !(x.knows "octets").isEmpty
  demands x := (x.knows "octets").all fun n => x.text.toList.length = 2 * numberOf n
  respected := { type := "Tac", value := readJson "\"4305\"", known := [("octets", "2")] }
  broken := { type := "Tac", value := readJson "\"004305\"", known := [("octets", "2")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trackingAreaCodeHasItsLength.watch : Watch trackingAreaCodeHasItsLength where read := commonValues "tracking area code has its length"

/-- The two halves of the slice and service types. -/
def halvesOfSst : List (String × Nat × Nat) := [("the SST is a standardized one", 0, 127), ("the SST is one of the operator", 128, 255)]

/-- A standardized slice and service type is a number up to 127, and one that the operator defines a number from 128 to 255. -/
abbrev sstIsInItsHalf : Rule (CommonValue "sst is in its half") where
  sources := [⟨"29.571", "5.4.4.2"⟩, ⟨"29.571", "5.4.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ["Snssai", "ExtSnssai"].contains x.type && halvesOfSst.any fun (c, _, _) => x.holds [c]
  demands x := halvesOfSst.all fun (c, low, high) => !x.holds [c] || (low ≤ numberOf (x.text "sst") && numberOf (x.text "sst") ≤ high)
  respected := { type := "Snssai", value := readJson "{\"sst\":130}", told := [("the SST is one of the operator", true)] }
  broken := { type := "Snssai", value := readJson "{\"sst\":4}", told := [("the SST is one of the operator", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sstIsInItsHalf.watch : Watch sstIsInItsHalf where read := commonValues "sst is in its half"

/-- An offload identifier begins with the PLMN whose policy it names: the home PLMN for offloading in a visited one, or the PLMN that gives the policy of local offloading through an I-SMF. `known`: this PLMN, as MCC, hyphen and MNC. -/
abbrev offloadIdentifierNamesItsNetwork : Rule (CommonValue "offload identifier names its network") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "OffloadIdentifier" && !(x.knows "PLMN of the policy").isEmpty
  demands x := (x.knows "PLMN of the policy").all fun p => cut '-' p = (cut '-' x.text).take 2
  respected := { type := "OffloadIdentifier", value := readJson "\"262-01-00A17C01-v3\"", known := [("PLMN of the policy", "262-01")] }
  broken := { type := "OffloadIdentifier", value := readJson "\"208-01-00A17C01-v3\"", known := [("PLMN of the policy", "262-01")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def offloadIdentifierNamesItsNetwork.watch : Watch offloadIdentifierNamesItsNetwork where read := commonValues "offload identifier names its network"

/-- Of two versions of one offloading policy, the one with the higher number takes the place of the other. `beside`: the identifier that was there before. -/
abbrev higherVersionOfAPolicyIsKept : Rule (CommonConclusion "higher version of a policy is kept") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "OffloadIdentifier" && x.field == "version kept" && (givenFor x.beside "identifier before").any fun o => let a := offloadParts (textIn x.value ""); let b := offloadParts o; a.1 == b.1 && a.2.isSome && b.2.isSome && a.2 != b.2
  demands x := (givenFor x.beside "identifier before").all fun o => x.result = (if (offloadParts o).2.getD 0 < (offloadParts (textIn x.value "")).2.getD 0 then textIn x.value "" else o)
  respected := { type := "OffloadIdentifier", value := readJson "\"262-01-00A17C01-v3\"", field := "version kept", beside := [("identifier before", "262-01-00A17C01-v2")], result := "262-01-00A17C01-v3" }
  broken := { type := "OffloadIdentifier", value := readJson "\"262-01-00A17C01-v3\"", field := "version kept", beside := [("identifier before", "262-01-00A17C01-v2")], result := "262-01-00A17C01-v2" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def higherVersionOfAPolicyIsKept.watch : Watch higherVersionOfAPolicyIsKept where read := commonConclusions "higher version of a policy is kept"

/-- The type allocation code of a UE is the first eight digits of its IMEI or IMEISV. `known`: the digits of one of them. -/
abbrev typeAllocationCodeBeginsTheImei : Rule (CommonValue "type allocation code begins the imei") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "TypeAllocationCode" && !(x.knows "IMEI or IMEISV").isEmpty
  demands x := (x.knows "IMEI or IMEISV").all fun i => i.toList.take 8 = x.text.toList
  respected := { type := "TypeAllocationCode", value := readJson "\"01234567\"", known := [("IMEI or IMEISV", "012345678901234")] }
  broken := { type := "TypeAllocationCode", value := readJson "\"12345678\"", known := [("IMEI or IMEISV", "012345678901234")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeAllocationCodeBeginsTheImei.watch : Watch typeAllocationCodeBeginsTheImei where read := commonValues "type allocation code begins the imei"

/-- A receiver may take the zero away from an MNC of three digits that begins with it, when the country of the MCC has only networks with two digits, and go on with these two. -/
abbrev uselessZeroOfAnMncMayBeRemoved : Rule (CommonConclusion "useless zero of an mnc may be removed") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type = "Mnc" ∧ x.field = "network" ∧ (textIn x.value "").toList.length = 3 ∧ (textIn x.value "").toList.head? = some '0' ∧ ("every network of the country has two digits", "true") ∈ x.beside
  demands x := x.result.toList = (textIn x.value "").toList.drop 1
  respected := { type := "Mnc", value := readJson "\"001\"", field := "network", beside := [("every network of the country has two digits", "true")], result := "01" }
  broken := { type := "Mnc", value := readJson "\"001\"", field := "network", beside := [("every network of the country has two digits", "true")], result := "001" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uselessZeroOfAnMncMayBeRemoved.watch : Watch uselessZeroOfAnMncMayBeRemoved where read := commonConclusions "useless zero of an mnc may be removed"

/-- For a PDN connection, what is added to the identity of its bearer to make the identity of its PDU session. -/
def sessionNumberBases : List (String × Nat) := [("EPS bearer of a PDN connection through an MME or S4-SGSN", 64), ("EPS bearer of a PDN connection through an ePDG", 80), ("NSAPI of a PDN connection through a Gn-SGSN", 64)]

/-- The PDU session ID of a PDN connection is 64 more than the ID of its default EPS bearer with an MME or an S4-SGSN, 80 more with an ePDG, and 64 more than the NSAPI of its primary PDP context with a Gn-SGSN. `known`: this ID or NSAPI. -/
abbrev sessionOfAPdnConnectionHasItsNumber : Rule (CommonValue "session of a pdn connection has its number") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "PduSessionId" && sessionNumberBases.any fun (k, _) => !(x.knows k).isEmpty
  demands x := sessionNumberBases.all fun (k, b) => (x.knows k).all fun n => x.text == toString (b + numberOf n)
  respected := { type := "PduSessionId", value := readJson "85", known := [("EPS bearer of a PDN connection through an ePDG", "5")] }
  broken := { type := "PduSessionId", value := readJson "69", known := [("EPS bearer of a PDN connection through an ePDG", "5")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionOfAPdnConnectionHasItsNumber.watch : Watch sessionOfAPdnConnectionHasItsNumber where read := commonValues "session of a pdn connection has its number"

/-- When the core network allocates the PDU session ID, for a UE without N1 mode, it takes one from 64 to 95. -/
abbrev coreGivesReservedSessionNumbers : Rule (CommonValue "core gives reserved session numbers") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "PduSessionId" && x.holds ["the core allocated the ID for a UE without N1 mode"]
  demands x := 64 ≤ numberOf x.text ∧ numberOf x.text ≤ 95
  respected := { type := "PduSessionId", value := readJson "70", told := [("the core allocated the ID for a UE without N1 mode", true)] }
  broken := { type := "PduSessionId", value := readJson "5", told := [("the core allocated the ID for a UE without N1 mode", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coreGivesReservedSessionNumbers.watch : Watch coreGivesReservedSessionNumbers where read := commonValues "core gives reserved session numbers"

/-- A PDU session ID from 64 to 95 is never given outside the core network. -/
abbrev reservedSessionNumbersStayInTheCore : Rule (CommonValue "reserved session numbers stay in the core") where
  sources := [⟨"29.571", "5.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.type == "PduSessionId" && x.holds ["the value leaves the core network"]
  demands x := decide (64 ≤ numberOf x.text ∧ numberOf x.text ≤ 95) = false
  respected := { type := "PduSessionId", value := readJson "5", told := [("the value leaves the core network", true)] }
  broken := { type := "PduSessionId", value := readJson "70", told := [("the value leaves the core network", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservedSessionNumbersStayInTheCore.watch : Watch reservedSessionNumbersStayInTheCore where read := commonValues "reserved session numbers stay in the core"

end FiveG.CommonData
