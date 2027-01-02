import FiveG.SmPolicy.EnforcementWords
import FiveG.SmPolicy.Procedures

/-! The requests of the combined SMF and PGW-C to the PCF when the UE is or comes in EPC (29.512 B.3.1, B.3.2, B.3.4, B.3.5 and B.3.7). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## The creation over EPC -/

/-- What the SMF does, and when. -/
def epcUsesTheCommonProceduresTable : List CommonDuty := [
  ⟨"acts as 29.512 4.2.2.2 says", [["the SMF received a Create Session Request for a PDN connection through EPC"]]⟩,
  ⟨"acts as 29.512 4.2.3 says", [["the PCF provisions policies for a PDN connection through EPC"]]⟩,
  ⟨"acts as 29.512 4.2.4.2 says", [["the SMF received a Modify Bearer Request, a Modify Bearer Command or a Delete Bearer Command", "a policy control request trigger is met"], ["the SMF received a Modify Bearer Request, a Modify Bearer Command or a Delete Bearer Command", "an error has to be reported"], ["the PDU session moves from 5GS to EPS", "a policy control request trigger is met"]]⟩,
  ⟨"acts as 29.512 4.2.5.2 says", [["the UE deletes the PDN connection through EPC"]]⟩]

/-- For the interworking of 5GC and EPC, the operations of 4.2 apply: when a PDN connection is established through EPC, the SMF acts as 4.2.2.2 says; when the PCF provisions policies for it, as 4.2.3 says; when it is modified, or moves from 5GS to EPS, and a trigger is met or an error has to be reported, as 4.2.4.2 says; when it ends, as 4.2.5.2 says. Each time with the differences of annex B. (`epcUsesTheCommonProceduresTable`) -/
abbrev epcUsesTheCommonProcedures : Rule (PolicyDeed "epc uses the common procedures") where
  sources := [⟨"29.512", "B.3.1"⟩, ⟨"29.512", "B.3.2.0"⟩, ⟨"29.512", "B.3.3.0"⟩, ⟨"29.512", "B.3.4.0"⟩, ⟨"29.512", "B.3.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled epcUsesTheCommonProceduresTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "acts as 29.512 4.2.2.2 says", told := [("the SMF received a Create Session Request for a PDN connection through EPC", true)], done := true }
  broken := { nfType := "SMF", deed := "acts as 29.512 4.2.5.2 says", told := [("the UE deletes the PDN connection through EPC", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcUsesTheCommonProcedures.watch : Watch epcUsesTheCommonProcedures where read := policyDeeds "epc uses the common procedures"

/-- What a value has, and when. -/
def epcCreationHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the IMSI is available"], [(["supi"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the MSISDN is available"], [(["gpsi"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the APN is available"], [(["dnn"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the PDN type is available"], [(["pduSessionType"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the IMEISV is available"], [(["pei"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the IP-CAN type is available"], [(["accessType"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the RAT type is available"], [(["ratType"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the subscribed APN-AMBR is available"], [(["subsSessAmbr"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the QoS of the subscribed default EPS bearer is available"], [(["subsDefQos"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the user location information is available"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the S-NSSAI that the SMF determined is available"], [(["sliceInfo"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the required bearer usage of the default bearer is available"], [(["qosFlowUsage"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the time zone of the UE is available"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC", "the subscription of the UE allows the interworking with 5GC, and the UE does not support the NAS of 5GC"], [(["pduSessionId"], "")]⟩]
example : contentsExist epcCreationHasItsContentTable = true := by decide +kernel

/-- The request that creates the policy association for a PDN connection through EPC has, as far as they are available: the IMSI in `supi`, the MSISDN in `gpsi`, the APN in `dnn`, the PDN type in `pduSessionType`, the IMEISV in `pei`, the IP-CAN type in `accessType`, the RAT type in `ratType`, the subscribed APN-AMBR in `subsSessAmbr`, the QoS of the subscribed default bearer in `subsDefQos`, the location in `userLocationInfo`, the S-NSSAI in `sliceInfo`, the bearer usage in `qosFlowUsage` and the time zone in `ueTimeZone`; and in `pduSessionId` the identity that the SMF determined, for a UE that does not support the NAS of 5GC though its subscription allows the interworking. (`epcCreationHasItsContentTable`) -/
abbrev epcCreationHasItsContent : Rule (CommonValue "epc creation has its content") where
  sources := [⟨"29.512", "B.3.2.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn epcCreationHasItsContentTable x).isEmpty
  demands x := hasContents epcCreationHasItsContentTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true), ("the UE establishes the PDN connection through EPC", true), ("the IMSI is available", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true), ("the UE establishes the PDN connection through EPC", true), ("the subscription of the UE allows the interworking with 5GC, and the UE does not support the NAS of 5GC", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcCreationHasItsContent.watch : Watch epcCreationHasItsContent where read := valuesInMessages policyBook "epc creation has its content"

/-- What a value passes on of what its sender knows, and when. -/
def epcIdentitiesArePassedOnTable : List PolicyGift := [
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC"], "IMSI of the user", [["supi"]]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC"], "MSISDN of the user", [["gpsi"]]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC"], "APN", [["dnn"]]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC"], "IMEISV of the UE", [["pei"]]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC"], "PDU session identity that the SMF determined", [["pduSessionId"]]⟩]
example : giftsExist epcIdentitiesArePassedOnTable = true := by decide +kernel

/-- These identities are those of the PDN connection: the IMSI, the MSISDN, the APN, the IMEISV, and the PDU session identity that the SMF determined, each written as its data type says. (`epcIdentitiesArePassedOnTable`) -/
abbrev epcIdentitiesArePassedOn : Rule (CommonValue "epc identities are passed on") where
  sources := [⟨"29.512", "B.3.2.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn epcIdentitiesArePassedOnTable x).isEmpty
  demands x := passesOn epcIdentitiesArePassedOnTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000007\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true), ("the UE establishes the PDN connection through EPC", true)], known := [("IMSI of the user", "\"imsi-262010000000007\"")] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":66,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true), ("the UE establishes the PDN connection through EPC", true)], known := [("PDU session identity that the SMF determined", "65")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcIdentitiesArePassedOn.watch : Watch epcIdentitiesArePassedOn where read := valuesInMessages policyBook "epc identities are passed on"

/-- What a value has, and when. -/
def urspInEpsIsIndicatedTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [inCreation, (feature "EnEpsUrsp"), "the PDU session is established in an interworking deployment of 5GS and EPC", "the UE gave its indication on URSP provisioning in EPS"], [(["urspProvSuppInd"], "")]⟩]
example : contentsExist urspInEpsIsIndicatedTable = true := by decide +kernel

/-- With the feature EnEpsUrsp, the request that creates the policy association has in `urspProvSuppInd` the indication of the UE on the provisioning of URSP in EPS. (`urspInEpsIsIndicatedTable`) -/
abbrev urspInEpsIsIndicated : Rule (CommonValue "ursp in eps is indicated") where
  sources := [⟨"29.512", "B.3.2.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn urspInEpsIsIndicatedTable x).isEmpty
  demands x := hasContents urspInEpsIsIndicatedTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"urspProvSuppInd\":\"x\"}", told := [(inCreation, true), (feature "EnEpsUrsp", true), ("the PDU session is established in an interworking deployment of 5GS and EPC", true), ("the UE gave its indication on URSP provisioning in EPS", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true), (feature "EnEpsUrsp", true), ("the PDU session is established in an interworking deployment of 5GS and EPC", true), ("the UE gave its indication on URSP provisioning in EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urspInEpsIsIndicated.watch : Watch urspInEpsIsIndicated where read := valuesInMessages policyBook "ursp in eps is indicated"

/-! ## Where the UE is -/

/-- What a value has, and when. -/
def epcLocationHasItsPlaceTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC and E-UTRAN", "the user location information is available"], [(["userLocationInfo", "eutraLocation"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK"), "the UE establishes the PDN connection through EPC and UTRAN", "the user location information is available"], [(["userLocationInfo", "utraLocation"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK"), "the UE establishes the PDN connection through EPC and GERAN", "the user location information is available"], [(["userLocationInfo", "geraLocation"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC and an ePDG", "the user location information is available"], [(["userLocationInfo", "n3gaLocation"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC and E-UTRAN", "the address of the S-GW is available"], [(["servNfId", "anGwAddr"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK"), "the UE establishes the PDN connection through EPC and UTRAN", "the address of the SGSN is available"], [(["servNfId", "sgsnAddr"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK"), "the UE establishes the PDN connection through EPC and GERAN", "the address of the SGSN is available"], [(["servNfId", "sgsnAddr"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC and an ePDG", "the identity of the ePDG is available"], [(["servNfId", "anGwAddr"], "")]⟩]
example : contentsExist epcLocationHasItsPlaceTable = true := by decide +kernel

/-- The request that creates the policy association has, if available, the location in `userLocationInfo` and the serving node in `servNfId`: for E-UTRAN `eutraLocation` and the S-GW in `anGwAddr`; with the feature 2G3GIWK, for UTRAN `utraLocation` and for GERAN `geraLocation`, with the SGSN in `sgsnAddr`; for an ePDG `n3gaLocation` and the ePDG in `anGwAddr`. (`epcLocationHasItsPlaceTable`) -/
abbrev epcLocationHasItsPlace : Rule (CommonValue "epc location has its place") where
  sources := [⟨"29.512", "B.3.2.1"⟩, ⟨"29.512", "B.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn epcLocationHasItsPlaceTable x).isEmpty
  demands x := hasContents epcLocationHasItsPlaceTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"userLocationInfo\":{\"eutraLocation\":{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ecgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"eutraCellId\":\"0000001\"}}}}", told := [(inCreation, true), ("the UE establishes the PDN connection through EPC and E-UTRAN", true), ("the user location information is available", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true), ("the UE establishes the PDN connection through EPC and an ePDG", true), ("the identity of the ePDG is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcLocationHasItsPlace.watch : Watch epcLocationHasItsPlace where read := valuesInMessages policyBook "epc location has its place"

/-- What a value has, and when. -/
def untrustedLocationHasItsPartsTable : List PolicyContent := [
  ⟨"SmPolicyContextData", ["it gives the location of a UE that is served by an ePDG"], [(["userLocationInfo", "n3gaLocation", "ueIpv4Addr"], ""), (["userLocationInfo", "n3gaLocation", "ueIpv6Addr"], "")]⟩,
  ⟨"SmPolicyContextData", ["it gives the location of a UE that is served by an ePDG", "the port number of the UE is available"], [(["userLocationInfo", "n3gaLocation", "portNumber"], "")]⟩,
  ⟨"SmPolicyContextData", ["it gives the location of a UE that is served by an ePDG", "the transport protocol of the UE is available"], [(["userLocationInfo", "n3gaLocation", "protocol"], "")]⟩,
  ⟨"SmPolicyContextData", ["it gives the location of a UE that is served by an ePDG", (feature "WLAN_Location"), "the WLAN location information is available"], [(["userLocationInfo", "n3gaLocation", "twapId"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it gives the location of a UE that is served by an ePDG"], [(["userLocationInfo", "n3gaLocation", "ueIpv4Addr"], ""), (["userLocationInfo", "n3gaLocation", "ueIpv6Addr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it gives the location of a UE that is served by an ePDG", "the port number of the UE is available"], [(["userLocationInfo", "n3gaLocation", "portNumber"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it gives the location of a UE that is served by an ePDG", "the transport protocol of the UE is available"], [(["userLocationInfo", "n3gaLocation", "protocol"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["it gives the location of a UE that is served by an ePDG", (feature "WLAN_Location"), "the WLAN location information is available"], [(["userLocationInfo", "n3gaLocation", "twapId"], "")]⟩]
example : contentsExist untrustedLocationHasItsPartsTable = true := by decide +kernel

/-- `n3gaLocation` for a UE behind an ePDG has the address of the UE, IPv4 or IPv6, and if available the port in `portNumber` and the protocol in `protocol`; with the feature WLAN_Location also the location of the WLAN in `twapId`, if available. (`untrustedLocationHasItsPartsTable`) -/
abbrev untrustedLocationHasItsParts : Rule (CommonValue "untrusted location has its parts") where
  sources := [⟨"29.512", "B.3.2.1"⟩, ⟨"29.512", "B.3.4.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn untrustedLocationHasItsPartsTable x).isEmpty
  demands x := hasContents untrustedLocationHasItsPartsTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"userLocationInfo\":{\"n3gaLocation\":{\"ueIpv4Addr\":\"x\"}}}", told := [("it gives the location of a UE that is served by an ePDG", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("it gives the location of a UE that is served by an ePDG", true), (feature "WLAN_Location", true), ("the WLAN location information is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def untrustedLocationHasItsParts.watch : Watch untrustedLocationHasItsParts where read := valuesInMessages policyBook "untrusted location has its parts"

/-- What a value has, and when. -/
def epcAccessHasItsTypeTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC and E-UTRAN", "the access type information is available"], [(["accessType"], "3GPP_ACCESS")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC and E-UTRAN", "the access type information is available"], [(["ratType"], "EUTRA")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK"), (notSo "the SGSN distinguishes HSPA EVOLUTION from UTRAN"), "the UE establishes the PDN connection through EPC and UTRAN", "the access type information is available"], [(["accessType"], "3GPP_ACCESS")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK"), (notSo "the SGSN distinguishes HSPA EVOLUTION from UTRAN"), "the UE establishes the PDN connection through EPC and UTRAN", "the access type information is available"], [(["ratType"], "UTRA")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK_2"), "the SGSN identifies the access as HSPA EVOLUTION", "the UE establishes the PDN connection through EPC and UTRAN", "the access type information is available"], [(["accessType"], "3GPP_ACCESS")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK_2"), "the SGSN identifies the access as HSPA EVOLUTION", "the UE establishes the PDN connection through EPC and UTRAN", "the access type information is available"], [(["ratType"], "HSPA_EVOLUTION")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK"), "the UE establishes the PDN connection through EPC and GERAN", "the access type information is available"], [(["accessType"], "3GPP_ACCESS")]⟩,
  ⟨"SmPolicyContextData", [inCreation, (feature "2G3GIWK"), "the UE establishes the PDN connection through EPC and GERAN", "the access type information is available"], [(["ratType"], "GERA")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC and an ePDG", "the access type information is available"], [(["accessType"], "NON_3GPP_ACCESS")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "the UE establishes the PDN connection through EPC and an ePDG", "the access type information is available"], [(["ratType"], "WLAN"), (["ratType"], "VIRTUAL")]⟩]
example : contentsExist epcAccessHasItsTypeTable = true := by decide +kernel

/-- If available, this request has the access type 3GPP_ACCESS, with the RAT type EUTRA for E-UTRAN; with the feature 2G3GIWK, UTRA for UTRAN when the SGSN cannot tell HSPA Evolution apart, and GERA for GERAN; with 2G3GIWK_2, HSPA_EVOLUTION when the SGSN identifies it. For an ePDG, it has NON_3GPP_ACCESS, with WLAN or VIRTUAL. (`epcAccessHasItsTypeTable`) -/
abbrev epcAccessHasItsType : Rule (CommonValue "epc access has its type") where
  sources := [⟨"29.512", "B.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn epcAccessHasItsTypeTable x).isEmpty
  demands x := hasContents epcAccessHasItsTypeTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"accessType\":\"3GPP_ACCESS\",\"ratType\":\"EUTRA\"}", told := [(inCreation, true), ("the UE establishes the PDN connection through EPC and E-UTRAN", true), ("the access type information is available", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true), ("the UE establishes the PDN connection through EPC and an ePDG", true), ("the access type information is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcAccessHasItsType.watch : Watch epcAccessHasItsType where read := valuesInMessages policyBook "epc access has its type"

/-- What a value has, and when. -/
def newEpcAccessHasItsTypeTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), "the new access after the handover is EPC and E-UTRAN"], [(["accessType"], "3GPP_ACCESS")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), "the new access after the handover is EPC and E-UTRAN"], [(["ratType"], "EUTRA")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the new access after the handover is EPC and UTRAN"], [(["accessType"], "3GPP_ACCESS")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the new access after the handover is EPC and UTRAN"], [(["ratType"], "UTRA")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the new access after the handover is EPC and GERAN"], [(["accessType"], "3GPP_ACCESS")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the new access after the handover is EPC and GERAN"], [(["ratType"], "GERA")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), "the new access after the handover is EPC and an ePDG"], [(["accessType"], "NON_3GPP_ACCESS")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), "the new access after the handover is EPC and an ePDG"], [(["ratType"], "WLAN"), (["ratType"], "VIRTUAL")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AC_TY_CH" "repPolicyCtrlReqTriggers"), "the new access after the handover is EPC and an ePDG"], [(["servNfId", "anGwAddr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "RAT_TY_CH" "repPolicyCtrlReqTriggers"), "the new RAT type after the handover is E-UTRA"], [(["ratType"], "EUTRA")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "RAT_TY_CH" "repPolicyCtrlReqTriggers"), "the new RAT type after the handover is WLAN"], [(["ratType"], "WLAN"), (["ratType"], "VIRTUAL")]⟩]
example : contentsExist newEpcAccessHasItsTypeTable = true := by decide +kernel

/-- When AC_TY_CH is met by a handover, the update has the new access type and RAT type: 3GPP_ACCESS with EUTRA for E-UTRAN and, with 2G3GIWK, with UTRA for UTRAN and GERA for GERAN; NON_3GPP_ACCESS with WLAN or VIRTUAL for an ePDG, whose address is in `anGwAddr` of `servNfId`. When RAT_TY_CH is met, the update has the RAT type: EUTRA for E-UTRA, WLAN or VIRTUAL for a WLAN. (`newEpcAccessHasItsTypeTable`) -/
abbrev newEpcAccessHasItsType : Rule (CommonValue "new epc access has its type") where
  sources := [⟨"29.512", "B.3.4.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn newEpcAccessHasItsTypeTable x).isEmpty
  demands x := hasContents newEpcAccessHasItsTypeTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"AC_TY_CH\"],\"accessType\":\"3GPP_ACCESS\",\"ratType\":\"EUTRA\"}", told := [("the new access after the handover is EPC and E-UTRAN", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"RAT_TY_CH\"]}", told := [("the new RAT type after the handover is WLAN", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEpcAccessHasItsType.watch : Watch newEpcAccessHasItsType where read := valuesInMessages policyBook "new epc access has its type"

/-- What a value has, and when. -/
def locationAfterTheHandoverHasItsPlaceTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(lists "SAREA_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from GERAN or UTRAN to E-UTRAN in EPC"], [(["userLocationInfo", "eutraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCELL_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from GERAN or UTRAN to E-UTRAN in EPC"], [(["userLocationInfo", "eutraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SAREA_CH" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to E-UTRAN in EPC"], [(["userLocationInfo", "eutraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCELL_CH" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to E-UTRAN in EPC"], [(["userLocationInfo", "eutraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SAREA_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from E-UTRAN to UTRAN in EPC"], [(["userLocationInfo", "utraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCELL_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from E-UTRAN to UTRAN in EPC"], [(["userLocationInfo", "utraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SAREA_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from E-UTRAN to GERAN in EPC"], [(["userLocationInfo", "geraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCELL_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from E-UTRAN to GERAN in EPC"], [(["userLocationInfo", "geraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SAREA_CH" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to the non-3GPP access of EPC", "the access is untrusted"], [(["userLocationInfo", "n3gaLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCNN_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from GERAN or UTRAN to E-UTRAN in EPC"], [(["servNfId", "anGwAddr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCNN_CH" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to E-UTRAN in EPC"], [(["servNfId", "anGwAddr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCNN_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from E-UTRAN to UTRAN in EPC"], [(["servNfId", "sgsnAddr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCNN_CH" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from E-UTRAN to GERAN in EPC"], [(["servNfId", "sgsnAddr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "SCNN_CH" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to the non-3GPP access of EPC"], [(["servNfId", "anGwAddr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AN_INFO" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from GERAN or UTRAN to E-UTRAN in EPC", "the PCF asked for the user location", "the user location information was provided to the SMF"], [(["userLocationInfo", "eutraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AN_INFO" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to E-UTRAN in EPC", "the PCF asked for the user location", "the user location information was provided to the SMF"], [(["userLocationInfo", "eutraLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AN_INFO" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to the non-3GPP access of EPC", "the PCF asked for the user location", "the user location information was provided to the SMF"], [(["userLocationInfo", "n3gaLocation"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AN_INFO" "repPolicyCtrlReqTriggers"), (feature "2G3GIWK"), "the UE moved from GERAN or UTRAN to E-UTRAN in EPC", "the PCF asked for the user location", "the user location information was provided to the SMF", "the time when the location was last known is available"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AN_INFO" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to E-UTRAN in EPC", "the PCF asked for the user location", "the user location information was provided to the SMF", "the time when the location was last known is available"], [(["userLocationInfoTime"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(lists "AN_INFO" "repPolicyCtrlReqTriggers"), "the UE moved from 5GS to the non-3GPP access of EPC", "the PCF asked for the user location", "the user location information was provided to the SMF", "the time when the location was last known is available"], [(["userLocationInfoTime"], "")]⟩]
example : contentsExist locationAfterTheHandoverHasItsPlaceTable = true := by decide +kernel

/-- After a handover, the update has with the triggers that are met: for SAREA_CH or SCELL_CH the location, in `eutraLocation` after a move to E-UTRAN from GERAN or UTRAN, with 2G3GIWK, or from 5GS; with 2G3GIWK in `utraLocation` or `geraLocation` after a move to these; for SAREA_CH after a move from 5GS to untrusted non-3GPP access of EPC in `n3gaLocation`. For SCNN_CH, it has the S-GW or the ePDG in `anGwAddr`, or the SGSN in `sgsnAddr`. For AN_INFO, when the PCF asked for the location and the SMF received it, it has the location in `eutraLocation` or `n3gaLocation`, and if available the time when it was last known in `userLocationInfoTime`. (`locationAfterTheHandoverHasItsPlaceTable`) -/
abbrev locationAfterTheHandoverHasItsPlace : Rule (CommonValue "location after the handover has its place") where
  sources := [⟨"29.512", "B.3.4.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn locationAfterTheHandoverHasItsPlaceTable x).isEmpty
  demands x := hasContents locationAfterTheHandoverHasItsPlaceTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"SAREA_CH\"],\"userLocationInfo\":{\"eutraLocation\":{\"tai\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"tac\":\"4305\"},\"ecgi\":{\"plmnId\":{\"mcc\":\"262\",\"mnc\":\"01\"},\"eutraCellId\":\"0000001\"}}}}", told := [(feature "2G3GIWK", true), ("the UE moved from GERAN or UTRAN to E-UTRAN in EPC", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"AN_INFO\"]}", told := [("the UE moved from 5GS to the non-3GPP access of EPC", true), ("the PCF asked for the user location", true), ("the user location information was provided to the SMF", true), ("the time when the location was last known is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationAfterTheHandoverHasItsPlace.watch : Watch locationAfterTheHandoverHasItsPlace where read := valuesInMessages policyBook "location after the handover has its place"

/-! ## The update over EPC -/

/-- What a value has, and when. -/
def epcUpdateHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", "the IP-CAN type is available"], [(["accessType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", "the RAT type is available"], [(["ratType"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", "the subscribed APN-AMBR is available"], [(["subsSessAmbr"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", "the QoS of the subscribed default EPS bearer is available"], [(["subsDefQos"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", "the user location information is available"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", "the UE policy container is available"], [(["uePolCont"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", "the UE starts a request for the modification of resources", "the Bearer Resource Command has the required bearer usage"], [(["qosFlowUsage"], "")]⟩]
example : contentsExist epcUpdateHasItsContentTable = true := by decide +kernel

/-- The update for a PDN connection that is modified in EPC, or that moved there from 5GS, has as far as they are available: the IP-CAN type in `accessType`, the RAT type in `ratType`, the subscribed APN-AMBR in `subsSessAmbr`, the QoS of the subscribed default bearer in `subsDefQos`, the location in `userLocationInfo`, the UE policy container in `uePolCont`; and when the UE asks for a modification of resources with the usage of the bearer, this usage in `qosFlowUsage`. (`epcUpdateHasItsContentTable`) -/
abbrev epcUpdateHasItsContent : Rule (CommonValue "epc update has its content") where
  sources := [⟨"29.512", "B.3.4.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn epcUpdateHasItsContentTable x).isEmpty
  demands x := hasContents epcUpdateHasItsContentTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"accessType\":\"3GPP_ACCESS\"}", told := [("the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", true), ("the IP-CAN type is available", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("the update is for a PDN connection that is modified in EPC or moved from 5GS to EPS", true), ("the UE starts a request for the modification of resources", true), ("the Bearer Resource Command has the required bearer usage", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcUpdateHasItsContent.watch : Watch epcUpdateHasItsContent where read := valuesInMessages policyBook "epc update has its content"

/-- What the SMF does, and when. -/
def eutranHasNoSessionModificationByTheUeTable : List CommonDuty := [
  ⟨"rejects the modification of the PDU session", [["the PDN connection is established through E-UTRAN in EPC", "the UE asks for a modification of resources by a modification of the PDU session"]]⟩]

/-- Over E-UTRAN in EPC, the SMF rejects a modification of the PDU session by which the UE asks for a modification of resources. The trigger RES_MO_RE is not supported for it. The requests of the UE for bearer resources have their own clause, B.3.4.10. (`eutranHasNoSessionModificationByTheUeTable`) -/
abbrev eutranHasNoSessionModificationByTheUe : Rule (PolicyDeed "eutran has no session modification by the ue") where
  sources := [⟨"29.512", "B.3.4.0"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled eutranHasNoSessionModificationByTheUeTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "rejects the modification of the PDU session", told := [("the PDN connection is established through E-UTRAN in EPC", true), ("the UE asks for a modification of resources by a modification of the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "rejects the modification of the PDU session", told := [("the PDN connection is established through E-UTRAN in EPC", true), ("the UE asks for a modification of resources by a modification of the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eutranHasNoSessionModificationByTheUe.watch : Watch eutranHasNoSessionModificationByTheUe where read := policyDeeds "eutran has no session modification by the ue"

/-- What a value has, and when. -/
def returnTo5gsGivesTheFilterNumberTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", ["the UE moved from E-UTRAN in EPC to 5GS", "the UE gave its number of supported packet filters for signalled QoS rules"], [(["repPolicyCtrlReqTriggers"], "NUM_OF_PACKET_FILTER")]⟩,
  ⟨"SmPolicyUpdateContextData", ["the UE moved from E-UTRAN in EPC to 5GS", "the UE gave its number of supported packet filters for signalled QoS rules"], [(["numOfPackFilter"], "")]⟩]
example : contentsExist returnTo5gsGivesTheFilterNumberTable = true := by decide +kernel

/-- When the UE moved from E-UTRAN in EPC to 5GS and gave its number of supported packet filters for signalled QoS rules, the update has the trigger NUM_OF_PACKET_FILTER and this number in `numOfPackFilter`. (`returnTo5gsGivesTheFilterNumberTable`) -/
abbrev returnTo5gsGivesTheFilterNumber : Rule (CommonValue "return to 5gs gives the filter number") where
  sources := [⟨"29.512", "B.3.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn returnTo5gsGivesTheFilterNumberTable x).isEmpty
  demands x := hasContents returnTo5gsGivesTheFilterNumberTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"NUM_OF_PACKET_FILTER\"],\"numOfPackFilter\":16}", told := [("the UE moved from E-UTRAN in EPC to 5GS", true), ("the UE gave its number of supported packet filters for signalled QoS rules", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [("the UE moved from E-UTRAN in EPC to 5GS", true), ("the UE gave its number of supported packet filters for signalled QoS rules", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnTo5gsGivesTheFilterNumber.watch : Watch returnTo5gsGivesTheFilterNumber where read := valuesInMessages policyBook "return to 5gs gives the filter number"

/-- What the PCF does, and when. -/
def filterNumberIsRespectedTable : List CommonDuty := [
  ⟨"acts as 29.512 4.2.6.2.16 says", [["the SMF reported NUM_OF_PACKET_FILTER"]]⟩,
  ⟨"acts as 29.512 4.2.2.17 says", [[(feature "ATSSS"), "the SMF reported MA_PDU"]]⟩]

/-- On this report, the PCF acts as 4.2.6.2.16 says. On the report of an MA PDU session after a move to 5GS, it acts as 4.2.2.17 says. (`filterNumberIsRespectedTable`) -/
abbrev filterNumberIsRespected : Rule (PolicyDeed "filter number is respected") where
  sources := [⟨"29.512", "B.3.4.1"⟩, ⟨"29.512", "B.3.4.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled filterNumberIsRespectedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "acts as 29.512 4.2.6.2.16 says", told := [("the SMF reported NUM_OF_PACKET_FILTER", true)], done := true }
  broken := { nfType := "PCF", deed := "acts as 29.512 4.2.2.17 says", told := [(feature "ATSSS", true), ("the SMF reported MA_PDU", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterNumberIsRespected.watch : Watch filterNumberIsRespected where read := policyDeeds "filter number is respected"

/-- What a value has, and when. -/
def returnTo5gsGivesTheMultiAccessTable : List PolicyContent := [
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), (notSo "the UE and the network support an MA PDU session with the 3GPP access in EPC"), "the UE moved from E-UTRAN in EPC to 5GS", "the UE gave an MA PDU request or upgrade indication and its ATSSS capability"], [(["repPolicyCtrlReqTriggers"], "MA_PDU")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), (notSo "the UE and the network support an MA PDU session with the 3GPP access in EPC"), "the UE moved from E-UTRAN in EPC to 5GS", "the UE gave an MA PDU request or upgrade indication and its ATSSS capability"], [(["maPduInd"], "")]⟩,
  ⟨"SmPolicyUpdateContextData", [(feature "ATSSS"), (notSo "the UE and the network support an MA PDU session with the 3GPP access in EPC"), "the UE moved from E-UTRAN in EPC to 5GS", "the UE gave an MA PDU request or upgrade indication and its ATSSS capability"], [(["atsssCapab"], ""), (["atsssCapabs"], "")]⟩]
example : contentsExist returnTo5gsGivesTheMultiAccessTable = true := by decide +kernel

/-- When the UE or the network does not support an MA PDU session with the 3GPP access in EPC, and the UE moved from E-UTRAN in EPC to 5GS and gave there an indication for an MA PDU session and its ATSSS capability, the update has, with the feature ATSSS, the trigger MA_PDU, the indication in `maPduInd` and the capabilities in `atsssCapab` or `atsssCapabs`. (`returnTo5gsGivesTheMultiAccessTable`) -/
abbrev returnTo5gsGivesTheMultiAccess : Rule (CommonValue "return to 5gs gives the multi access") where
  sources := [⟨"29.512", "B.3.4.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn returnTo5gsGivesTheMultiAccessTable x).isEmpty
  demands x := hasContents returnTo5gsGivesTheMultiAccessTable x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPolicyCtrlReqTriggers\":[\"MA_PDU\"],\"maPduInd\":\"MA_PDU_REQUEST\",\"atsssCapab\":\"MPTCP_ATSSS_LL\"}", told := [(feature "ATSSS", true), ("the UE and the network support an MA PDU session with the 3GPP access in EPC", false), ("the UE moved from E-UTRAN in EPC to 5GS", true), ("the UE gave an MA PDU request or upgrade indication and its ATSSS capability", true)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{}", told := [(feature "ATSSS", true), ("the UE and the network support an MA PDU session with the 3GPP access in EPC", false), ("the UE moved from E-UTRAN in EPC to 5GS", true), ("the UE gave an MA PDU request or upgrade indication and its ATSSS capability", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnTo5gsGivesTheMultiAccess.watch : Watch returnTo5gsGivesTheMultiAccess where read := valuesInMessages policyBook "return to 5gs gives the multi access"

/-! ## Presence, charging and release -/

/-- What the SMF does, and when. -/
def presenceInEpcIsReportedTable : List CommonDuty := [
  ⟨"provides the presence reporting area information to the PCF as 29.512 4.2.4.16 says", [[(feature "PRA"), "the UE is connected through E-UTRAN in EPC", "the SMF received presence reporting area information as 29.274 says"], [(feature "ePRA"), "the UE is connected through E-UTRAN in EPC", "the SMF received presence reporting area information as 29.274 says"]]⟩,
  ⟨"starts the procedures of 29.274 for the presence reporting areas of the PDN connection", [[(feature "PRA"), "the UE is connected through E-UTRAN in EPC", "the PCF started or ended the reports on presence reporting areas"], [(feature "ePRA"), "the UE is connected through E-UTRAN in EPC", "the PCF started or ended the reports on presence reporting areas"]]⟩]

/-- With the feature PRA or ePRA, the SMF gives the presence of a UE in E-UTRAN that it learned from EPC to the PCF, as 4.2.4.16 says, and starts the procedures of 29.274 to obtain or to end these reports. (`presenceInEpcIsReportedTable`) -/
abbrev presenceInEpcIsReported : Rule (PolicyDeed "presence in epc is reported") where
  sources := [⟨"29.512", "B.3.4.4"⟩, ⟨"29.512", "B.3.6.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled presenceInEpcIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "provides the presence reporting area information to the PCF as 29.512 4.2.4.16 says", told := [(feature "PRA", true), ("the UE is connected through E-UTRAN in EPC", true), ("the SMF received presence reporting area information as 29.274 says", true)], done := true }
  broken := { nfType := "SMF", deed := "starts the procedures of 29.274 for the presence reporting areas of the PDN connection", told := [(feature "ePRA", true), ("the UE is connected through E-UTRAN in EPC", true), ("the PCF started or ended the reports on presence reporting areas", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceInEpcIsReported.watch : Watch presenceInEpcIsReported where read := policyDeeds "presence in epc is reported"

/-- What the PCF does, and when. -/
def presenceIsAskedForInEpcTable : List CommonDuty := [
  ⟨"provides the presence reporting areas as 29.512 4.2.6.5.6 says", [[(feature "PRA"), "the PCF wants reports on presence reporting areas"], [(feature "ePRA"), "the PCF wants reports on presence reporting areas"]]⟩]

/-- With the feature PRA or ePRA, the PCF provides the SMF with the presence reporting areas as 4.2.6.5.6 says. (`presenceIsAskedForInEpcTable`) -/
abbrev presenceIsAskedForInEpc : Rule (PolicyDeed "presence is asked for in epc") where
  sources := [⟨"29.512", "B.3.6.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled presenceIsAskedForInEpcTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides the presence reporting areas as 29.512 4.2.6.5.6 says", told := [(feature "PRA", true), ("the PCF wants reports on presence reporting areas", true)], done := true }
  broken := { nfType := "PCF", deed := "provides the presence reporting areas as 29.512 4.2.6.5.6 says", told := [(feature "ePRA", true), ("the PCF wants reports on presence reporting areas", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def presenceIsAskedForInEpc.watch : Watch presenceIsAskedForInEpc where read := policyDeeds "presence is asked for in epc"

/-- When the MME gives presence information with a set of predefined areas and with an area of this set, the SMF gives the PCF only the single area in `praId`. `set of presence reporting areas`, `single presence reporting area`: what the MME gave. -/
abbrev onlyTheSingleAreaIsReported : Rule (CommonValue "only the single area is reported") where
  sources := [⟨"29.512", "B.3.4.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "SmPolicyUpdateContextData" && !(x.knows "set of presence reporting areas").isEmpty && !(x.knows "single presence reporting area").isEmpty
  demands x := let l := (valuesThrough ["repPraInfos", "*", "praId"] x.value).map plainText; (x.knows "single presence reporting area").all (fun k => l.contains (plainText (readJson k))) && (x.knows "set of presence reporting areas").all fun k => !l.contains (plainText (readJson k))
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPraInfos\":{\"a1\":{\"praId\":\"a1\",\"presenceState\":\"IN_AREA\"}}}", told := [], known := [("set of presence reporting areas", "\"set1\""), ("single presence reporting area", "\"a1\"")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"repPraInfos\":{\"set1\":{\"praId\":\"set1\",\"presenceState\":\"IN_AREA\"},\"a1\":{\"praId\":\"a1\",\"presenceState\":\"IN_AREA\"}}}", told := [], known := [("set of presence reporting areas", "\"set1\""), ("single presence reporting area", "\"a1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheSingleAreaIsReported.watch : Watch onlyTheSingleAreaIsReported where read := valuesInMessages policyBook "only the single area is reported"

/-- What the SMF may do, and when. -/
def chargingIdentifierMayComeWithTheCreationTable : List CommonDuty := [
  ⟨"provides the access network charging identifier of the PDU session with the creation as 29.512 4.2.2.11 says", [[]]⟩,
  ⟨"provides the access network charging identifier of the default EPS bearer with the creation", [["each EPS bearer or QoS flow has its own charging identifier"]]⟩]

/-- With the creation, the SMF may give the access network charging identifier of the PDU session, as 4.2.2.11 says, or that of the default EPS bearer with the indication that each bearer or QoS flow has its own. (`chargingIdentifierMayComeWithTheCreationTable`) -/
abbrev chargingIdentifierMayComeWithTheCreation : Rule (PolicyDeed "charging identifier may come with the creation") where
  sources := [⟨"29.512", "B.3.2.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled chargingIdentifierMayComeWithTheCreationTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "provides the access network charging identifier of the PDU session with the creation as 29.512 4.2.2.11 says", told := [], done := true }
  broken := { nfType := "SMF", deed := "provides the access network charging identifier of the default EPS bearer with the creation", told := [("each EPS bearer or QoS flow has its own charging identifier", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def chargingIdentifierMayComeWithTheCreation.watch : Watch chargingIdentifierMayComeWithTheCreation where read := policyDeeds "charging identifier may come with the creation"

/-- What is not in a value, and when. -/
def separateIdentifiersHaveNoSessionScopeTable : List PolicyContent := [
  ⟨"AccNetChId", ["each EPS bearer or QoS flow has its own charging identifier"], [(["sessionChScope"], "true")]⟩]
example : contentsExist separateIdentifiersHaveNoSessionScopeTable = true := by decide +kernel

/-- When each bearer or QoS flow has its own charging identifier, `sessionChScope` is false or absent. (`separateIdentifiersHaveNoSessionScopeTable`) -/
abbrev separateIdentifiersHaveNoSessionScope : Rule (CommonValue "separate identifiers have no session scope") where
  sources := [⟨"29.512", "B.3.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn separateIdentifiersHaveNoSessionScopeTable x).isEmpty
  demands x := lacksContents separateIdentifiersHaveNoSessionScopeTable x
  respected := { type := "AccNetChId", value := readJson "{}", told := [("each EPS bearer or QoS flow has its own charging identifier", true)] }
  broken := { type := "AccNetChId", value := readJson "{\"sessionChScope\":true}", told := [("each EPS bearer or QoS flow has its own charging identifier", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def separateIdentifiersHaveNoSessionScope.watch : Watch separateIdentifiersHaveNoSessionScope where read := valuesInMessages policyBook "separate identifiers have no session scope"

/-- What a value has, and when. -/
def separateIdentifiersHaveTheirAddressTable : List PolicyContent := [
  ⟨"SmPolicyContextData", [inCreation, "it gives the access network charging identifier of the PDU session"], [(["accNetChId"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "it gives the access network charging identifier of the PDU session"], [(["chargEntityAddr"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "it gives the access network charging identifier of the default EPS bearer"], [(["accNetChId"], "")]⟩,
  ⟨"SmPolicyContextData", [inCreation, "it gives the access network charging identifier of the default EPS bearer"], [(["chargEntityAddr"], "")]⟩]
example : contentsExist separateIdentifiersHaveTheirAddressTable = true := by decide +kernel

/-- In both cases, the creation has the value of the identifier in `accNetChId` and the address of the node that charges in `chargEntityAddr`, as 4.2.2.11 says. (`separateIdentifiersHaveTheirAddressTable`) -/
abbrev separateIdentifiersHaveTheirAddress : Rule (CommonValue "separate identifiers have their address") where
  sources := [⟨"29.512", "B.3.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn separateIdentifiersHaveTheirAddressTable x).isEmpty
  demands x := hasContents separateIdentifiersHaveTheirAddressTable x
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1},\"accNetChId\":\"x\",\"chargEntityAddr\":\"x\"}", told := [(inCreation, true), ("it gives the access network charging identifier of the PDU session", true)] }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", told := [(inCreation, true), ("it gives the access network charging identifier of the default EPS bearer", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def separateIdentifiersHaveTheirAddress.watch : Watch separateIdentifiersHaveTheirAddress where read := valuesInMessages policyBook "separate identifiers have their address"

/-- What a value has, and when. -/
def separateIdentifiersHaveTheirRulesTable : List PolicyContent := [
  ⟨"AccNetChId", ["each EPS bearer or QoS flow has its own charging identifier", inUpdate], [(["refPccRuleIds"], "")]⟩]
example : contentsExist separateIdentifiersHaveTheirRulesTable = true := by decide +kernel

/-- In a report of charging identifiers, as 4.2.4.13 says, each `AccNetChId` has in `refPccRuleIds` all the PCC rules to which it belongs, when the SMF assigns an identifier to each bearer or QoS flow. (`separateIdentifiersHaveTheirRulesTable`) -/
abbrev separateIdentifiersHaveTheirRules : Rule (CommonValue "separate identifiers have their rules") where
  sources := [⟨"29.512", "B.3.4.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn separateIdentifiersHaveTheirRulesTable x).isEmpty
  demands x := hasContents separateIdentifiersHaveTheirRulesTable x
  respected := { type := "AccNetChId", value := readJson "{\"refPccRuleIds\":[\"r1\"]}", told := [("each EPS bearer or QoS flow has its own charging identifier", true), (inUpdate, true)] }
  broken := { type := "AccNetChId", value := readJson "{}", told := [("each EPS bearer or QoS flow has its own charging identifier", true), (inUpdate, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def separateIdentifiersHaveTheirRules.watch : Watch separateIdentifiersHaveTheirRules where read := valuesInMessages policyBook "separate identifiers have their rules"

/-- What a value passes on of what its sender knows, and when. -/
def separateIdentifiersHaveAllTheirRulesTable : List PolicyGift := [
  ⟨"AccNetChId", ["each EPS bearer or QoS flow has its own charging identifier", inUpdate], "PCC rule to which the charging identifier belongs", [["refPccRuleIds"]]⟩]
example : giftsExist separateIdentifiersHaveAllTheirRulesTable = true := by decide +kernel

/-- These are all the PCC rules to which the charging identifier belongs. (`separateIdentifiersHaveAllTheirRulesTable`) -/
abbrev separateIdentifiersHaveAllTheirRules : Rule (CommonValue "separate identifiers have all their rules") where
  sources := [⟨"29.512", "B.3.4.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn separateIdentifiersHaveAllTheirRulesTable x).isEmpty
  demands x := passesOn separateIdentifiersHaveAllTheirRulesTable x
  respected := { type := "AccNetChId", value := readJson "{\"refPccRuleIds\":[\"r1\"]}", told := [("each EPS bearer or QoS flow has its own charging identifier", true), (inUpdate, true)], known := [("PCC rule to which the charging identifier belongs", "\"r1\"")] }
  broken := { type := "AccNetChId", value := readJson "{\"refPccRuleIds\":[\"r9\"]}", told := [("each EPS bearer or QoS flow has its own charging identifier", true), (inUpdate, true)], known := [("PCC rule to which the charging identifier belongs", "\"r1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def separateIdentifiersHaveAllTheirRules.watch : Watch separateIdentifiersHaveAllTheirRules where read := valuesInMessages policyBook "separate identifiers have all their rules"

/-- What the SMF does, and when. -/
def epsCausesAreReportedTable : List CommonDuty := [
  ⟨"reports the RAN or NAS release cause as 29.512 4.2.4.7, 4.2.4.12 and 4.2.4.15 say", [[(feature "RAN-NAS-Cause"), "the PDN connection is established through EPC", "the SMF received a release cause of EPS for PCC rules"]]⟩,
  ⟨"reports the RAN or NAS release cause with the termination of the policy association", [[(feature "RAN-NAS-Cause"), "the PDN connection is established through EPC", "the SMF received a release cause of EPS for the PDN connection"]]⟩]

/-- With the feature RAN-NAS-Cause, the SMF reports the release causes of the RAN and the NAS of EPS as 4.2.4.7, 4.2.4.12 and 4.2.4.15 say, and at the end of the policy association as the clause on deletion says. (`epsCausesAreReportedTable`) -/
abbrev epsCausesAreReported : Rule (PolicyDeed "eps causes are reported") where
  sources := [⟨"29.512", "B.3.4.8"⟩, ⟨"29.512", "B.3.5.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled epsCausesAreReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the RAN or NAS release cause as 29.512 4.2.4.7, 4.2.4.12 and 4.2.4.15 say", told := [(feature "RAN-NAS-Cause", true), ("the PDN connection is established through EPC", true), ("the SMF received a release cause of EPS for PCC rules", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the RAN or NAS release cause with the termination of the policy association", told := [(feature "RAN-NAS-Cause", true), ("the PDN connection is established through EPC", true), ("the SMF received a release cause of EPS for the PDN connection", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsCausesAreReported.watch : Watch epsCausesAreReported where read := policyDeeds "eps causes are reported"

/-- What a value has, and when. -/
def epsCausesHaveTheirPlaceTable : List PolicyContent := [
  ⟨"RanNasRelCause", [(feature "RAN-NAS-Cause"), "the PDN connection is established through EPC", "it gives a cause received from EPS"], [(["epsCause"], "")]⟩]
example : contentsExist epsCausesHaveTheirPlaceTable = true := by decide +kernel

/-- Such a cause is in `epsCause`. (`epsCausesHaveTheirPlaceTable`) -/
abbrev epsCausesHaveTheirPlace : Rule (CommonValue "eps causes have their place") where
  sources := [⟨"29.512", "B.3.4.8"⟩, ⟨"29.512", "B.3.5.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn epsCausesHaveTheirPlaceTable x).isEmpty
  demands x := hasContents epsCausesHaveTheirPlaceTable x
  respected := { type := "RanNasRelCause", value := readJson "{\"epsCause\":\"AQ==\"}", told := [(feature "RAN-NAS-Cause", true), ("the PDN connection is established through EPC", true), ("it gives a cause received from EPS", true)] }
  broken := { type := "RanNasRelCause", value := readJson "{}", told := [(feature "RAN-NAS-Cause", true), ("the PDN connection is established through EPC", true), ("it gives a cause received from EPS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epsCausesHaveTheirPlace.watch : Watch epsCausesHaveTheirPlace where read := valuesInMessages policyBook "eps causes have their place"

/-- What a value has, and when. -/
def epcDeletionHasItsContentTable : List PolicyContent := [
  ⟨"SmPolicyDeleteData", [inDeletion, "the UE deletes the PDN connection through EPC", "the Delete Session Request has user location information"], [(["userLocationInfo"], "")]⟩,
  ⟨"SmPolicyDeleteData", [inDeletion, "the UE deletes the PDN connection through EPC", "the Delete Session Request has a UE time zone"], [(["ueTimeZone"], "")]⟩,
  ⟨"SmPolicyDeleteData", [inDeletion, "the UE deletes the PDN connection through EPC", "the Delete Session Request has a serving network"], [(["servingNetwork"], "")]⟩,
  ⟨"SmPolicyDeleteData", [inDeletion, "the UE deletes the PDN connection through EPC", "the Delete Session Request has a release cause of the RAN or the NAS"], [(["ranNasRelCauses"], "")]⟩]
example : contentsExist epcDeletionHasItsContentTable = true := by decide +kernel

/-- The request that ends the policy association of a PDN connection deleted through EPC has the information elements of the Delete Session Request for which it has attributes. (`epcDeletionHasItsContentTable`) -/
abbrev epcDeletionHasItsContent : Rule (CommonValue "epc deletion has its content") where
  sources := [⟨"29.512", "B.3.5.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(contentsIn epcDeletionHasItsContentTable x).isEmpty
  demands x := hasContents epcDeletionHasItsContentTable x
  respected := { type := "SmPolicyDeleteData", value := readJson "{\"userLocationInfo\":{\"n3gaLocation\":{\"ueIpv4Addr\":\"192.0.2.9\"}}}", told := [(inDeletion, true), ("the UE deletes the PDN connection through EPC", true), ("the Delete Session Request has user location information", true)] }
  broken := { type := "SmPolicyDeleteData", value := readJson "{}", told := [(inDeletion, true), ("the UE deletes the PDN connection through EPC", true), ("the Delete Session Request has a release cause of the RAN or the NAS", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcDeletionHasItsContent.watch : Watch epcDeletionHasItsContent where read := valuesInMessages policyBook "epc deletion has its content"

/-! ## The time of the request -/

/-- The headers that pass on the times of the originating entity (29.274 13.2 and 13.3), each with what the SMF received. -/
def timeHeaders : List (String × String) := [("3gpp-sbi-origination-timestamp", "origination timestamp of the PDN connection"), ("3gpp-sbi-sender-timestamp", "origination timestamp to detect a timeout"), ("3gpp-sbi-max-rsp-time", "maximum wait time of the originating entity")]

/-- When the UE is in EPC and the SMF received these times at the establishment of the PDN connection, its request to create the policy association has them in headers: the origination time in 3gpp-Sbi-Origination-Timestamp; and when it came with a maximum wait time, the origination time in 3gpp-Sbi-Sender-Timestamp and the wait time in 3gpp-Sbi-Max-Rsp-Time (`timeHeaders`). The times known are written as the headers write them. -/
abbrev epcTimesArePassedOn : Rule (PolicySent "epc times are passed on") where
  sources := [⟨"29.512", "B.3.7.1"⟩, ⟨"29.512", "B.3.7.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.asksFor [.create] && x.byNf && timeHeaders.any fun (_, k) => !(x.known k).isEmpty
  demands x := timeHeaders.all fun (h, k) => (x.known k).all fun v => x.header h == some v
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT"), ("3gpp-sbi-sender-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT"), ("3gpp-sbi-max-rsp-time", "10000")] [.known "origination timestamp of the PDN connection" "Sun, 04 Aug 2019 08:49:37.845 GMT", .known "origination timestamp to detect a timeout" "Sun, 04 Aug 2019 08:49:37.845 GMT", .known "maximum wait time of the originating entity" "10000"] }
  broken := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT")] [.known "origination timestamp of the PDN connection" "Sun, 04 Aug 2019 08:49:37.845 GMT", .known "origination timestamp to detect a timeout" "Sun, 04 Aug 2019 08:49:37.845 GMT", .known "maximum wait time of the originating entity" "10000"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcTimesArePassedOn.watch : Watch epcTimesArePassedOn where read := policyMessages "epc times are passed on"

/-- What the PCF does, and when. -/
def epcTimesAreCheckedTable : List CommonDuty := [
  ⟨"handles the request as 29.512 4.2.7 says", [["the request for a PDN connection in EPC has the header 3gpp-Sbi-Origination-Timestamp"]]⟩,
  ⟨"handles the request as 29.500 6.11.2 says", [["the request for a PDN connection in EPC has the headers 3gpp-Sbi-Sender-Timestamp and 3gpp-Sbi-Max-Rsp-Time"]]⟩]

/-- On such a request, the PCF acts as 4.2.7 says for a request that collides with an existing policy association, and as 29.500 6.11.2 says for a request that timed out. (`epcTimesAreCheckedTable`) -/
abbrev epcTimesAreChecked : Rule (PolicyDeed "epc times are checked") where
  sources := [⟨"29.512", "B.3.7.1"⟩, ⟨"29.512", "B.3.7.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled epcTimesAreCheckedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "handles the request as 29.512 4.2.7 says", told := [("the request for a PDN connection in EPC has the header 3gpp-Sbi-Origination-Timestamp", true)], done := true }
  broken := { nfType := "PCF", deed := "handles the request as 29.500 6.11.2 says", told := [("the request for a PDN connection in EPC has the headers 3gpp-Sbi-Sender-Timestamp and 3gpp-Sbi-Max-Rsp-Time", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epcTimesAreChecked.watch : Watch epcTimesAreChecked where read := policyDeeds "epc times are checked"

end FiveG.SmPolicy
