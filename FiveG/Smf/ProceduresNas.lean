import FiveG.Smf.ProceduresServices

/-! The procedures that serve all the operations: the service itself, N1 SM information between the UE and the anchor SMF, requests that come late, and the location of the UE (29.502 5.2.1 and 5.2.3). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.Nrf (textAt)
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds)

/-! ## The service and network sharing -/

/-- The functions of the service. -/
def sessionServiceHasItsFunctionsDuties : List StepDuty := [
  { deed := "creates, modifies and deletes the SM contexts of PDU sessions", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "lets the SM contexts of PDU sessions be retrieved", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "creates, modifies and deletes PDU sessions between a V-SMF and an H-SMF", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "creates, modifies and deletes PDU sessions between an I-SMF and an SMF", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "takes the mobile originated data of a PDU session that came over NAS", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "takes the mobile originated data of a PDU session that are anchored in the NEF", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "takes the mobile terminated data of a PDU session that are anchored in the NEF", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "associates policy and charging rules with PDU sessions and binds them to flows", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "creates, modifies and releases user plane sessions over N4 with the UPF", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "processes the user plane events of the UPF and applies the policy and charging rules that correspond", cases := [["it offers the PDU session service for its part in the PDU session"]] }]
/-- Through its PDU session service the SMF creates, modifies, deletes and gives SM contexts, and PDU sessions between a V-SMF and an H-SMF or between an I-SMF and an SMF; takes mobile originated data, and mobile terminated data of the NEF; ties policy and charging rules to PDU sessions and flows; runs user plane sessions in the UPF over N4; and treats the events of the UPF with these rules. -/
abbrev sessionServiceHasItsFunctions : Rule (AmfDeed "session service has its functions") where
  sources := [⟨"29.502", "5.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionServiceHasItsFunctionsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "creates, modifies and deletes the SM contexts of PDU sessions", told := [("it offers the PDU session service for its part in the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "processes the user plane events of the UPF and applies the policy and charging rules that correspond", told := [("it offers the PDU session service for its part in the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionServiceHasItsFunctions.watch : Watch sessionServiceHasItsFunctions where read := amfDeeds "session service has its functions"

/-- The operations of the service. -/
def sessionServiceHasItsOperationsDuties : List StepDuty := [
  { deed := "supports the operation Create SM Context", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Update SM Context", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Release SM Context", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Notify SM Context Status", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Retrieve SM Context", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Create", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Update", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Release", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Notify Status", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Retrieve", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Send MO Data", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Transfer MO Data", cases := [["it offers the PDU session service for its part in the PDU session"]] },
  { deed := "supports the operation Transfer MT Data", cases := [["it offers the PDU session service for its part in the PDU session"]] }]
/-- The service has the operations that its table lists. -/
abbrev sessionServiceHasItsOperations : Rule (AmfDeed "session service has its operations") where
  sources := [⟨"29.502", "5.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sessionServiceHasItsOperationsDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "supports the operation Create SM Context", told := [("it offers the PDU session service for its part in the PDU session", true)], done := true }
  broken := { nfType := "SMF", deed := "supports the operation Transfer MT Data", told := [("it offers the PDU session service for its part in the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionServiceHasItsOperations.watch : Watch sessionServiceHasItsOperations where read := amfDeeds "session service has its operations"

/-- The part of each SMF. -/
def sharedNetworksActAsHomeRoutedDuties : List StepDuty := [
  { deed := "acts as the H-SMF for the requirements on home-routed PDU sessions", cases := [["the PDU session is in a deployment with indirect network sharing", "it is the anchor SMF in the network of the participating operator"]], fails := ["the text says otherwise for this requirement"] },
  { deed := "acts as the V-SMF for the requirements on home-routed PDU sessions", cases := [["the PDU session is in a deployment with indirect network sharing", "it is the SMF in the network of the hosting operator"]], fails := ["the text says otherwise for this requirement"] }]
/-- What is asked for home-routed PDU sessions also holds with indirect network sharing, unless the text says otherwise: the anchor SMF in the network of the participating operator acts as the H-SMF, and the SMF in the network of the hosting operator as the V-SMF. -/
abbrev sharedNetworksActAsHomeRouted : Rule (AmfDeed "shared networks act as home routed") where
  sources := [⟨"29.502", "5.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x sharedNetworksActAsHomeRoutedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "acts as the H-SMF for the requirements on home-routed PDU sessions", told := [("the PDU session is in a deployment with indirect network sharing", true), ("it is the anchor SMF in the network of the participating operator", true), ("the text says otherwise for this requirement", false)], done := true }
  broken := { nfType := "SMF", deed := "acts as the V-SMF for the requirements on home-routed PDU sessions", told := [("the PDU session is in a deployment with indirect network sharing", true), ("it is the SMF in the network of the hosting operator", true), ("the text says otherwise for this requirement", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedNetworksActAsHomeRouted.watch : Watch sharedNetworksActAsHomeRouted where read := amfDeeds "shared networks act as home routed"

/-! ## N1 SM information between the UE and the anchor SMF -/

/-- What the V-SMF or the I-SMF does. -/
def visitedSidePassesN1OnDuties : List StepDuty := [
  { deed := "transfers this N1 SM information to the anchor SMF in n1SmInfoFromUe", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the UE sent N1 SM information that the V-SMF or the I-SMF only needs to forward"]] },
  { deed := "transfers this N1 SM information to the anchor SMF in unknownN1SmInfo", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the UE sent N1 SM information that the V-SMF or the I-SMF does not comprehend"]] },
  { deed := "encodes the N1 SM information elements that it forwards as 24.501 says, with their type field, and their length field for a TLV or a TLV-E", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the UE sent N1 SM information that the V-SMF or the I-SMF only needs to forward"], ["it is the V-SMF or the I-SMF of the PDU session", "the UE sent N1 SM information that the V-SMF or the I-SMF does not comprehend"]] }]
/-- The V-SMF passes on to the H-SMF, in `n1SmInfoFromUe`, the N1 SM information of the UE that it only has to forward: known information elements, and those with an unknown value that is not reserved. It passes on in `unknownN1SmInfo` what it does not comprehend: unknown information elements, and known ones that it should interpret and whose value it does not know and is not reserved. Each has its type field, and its length field for a TLV or a TLV-E, as 24.501 encodes it. An I-SMF does the same towards the SMF. -/
abbrev visitedSidePassesN1On : Rule (AmfDeed "visited side passes n1 on") where
  sources := [⟨"29.502", "5.2.3.1.1"⟩, ⟨"29.502", "5.2.3.1.2"⟩, ⟨"29.502", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x visitedSidePassesN1OnDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "transfers this N1 SM information to the anchor SMF in n1SmInfoFromUe", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the UE sent N1 SM information that the V-SMF or the I-SMF only needs to forward", true)], done := true }
  broken := { nfType := "SMF", deed := "encodes the N1 SM information elements that it forwards as 24.501 says, with their type field, and their length field for a TLV or a TLV-E", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the UE sent N1 SM information that the V-SMF or the I-SMF only needs to forward", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSidePassesN1On.watch : Watch visitedSidePassesN1On where read := amfDeeds "visited side passes n1 on"

/-- The attribute of each kind of information. -/
def n1InformationHasItsAttributeRows : List StepContent := [
  { ops := [.createSession, .updateSession], turn := .request, cases := [["the request carries N1 SM information of the UE that the sender only forwards"]], has := [([["n1SmInfoFromUe"]], [])] },
  { ops := [.createSession, .updateSession], turn := .request, cases := [["the request carries N1 SM information of the UE that the sender does not comprehend"]], has := [([["unknownN1SmInfo"]], [])] },
  { ops := [.updateVisited], turn := .request, cases := [["the request carries N1 SM information for the UE that the receiver need not interpret"]], has := [([["n1SmInfoToUe"]], [])] },
  { ops := [.createSession], turn := .code 201, cases := [["the answer carries N1 SM information for the UE that the receiver need not interpret"]], has := [([["n1SmInfoToUe"]], [])] },
  { ops := [.updateSession], turn := .code 200, cases := [["the answer carries N1 SM information for the UE that the receiver need not interpret"]], has := [([["n1SmInfoToUe"]], [])] }]
/-- A request that carries N1 SM information of the UE to the anchor SMF has it in `n1SmInfoFromUe` when the V-SMF or the I-SMF only forwards it, and in `unknownN1SmInfo` when it does not comprehend it. What the anchor SMF has for the UE and the V-SMF or the I-SMF need not interpret is in `n1SmInfoToUe`. -/
abbrev n1InformationHasItsAttribute : Rule (AmfSent "n1 information has its attribute") where
  sources := [⟨"29.502", "5.2.3.1.2"⟩, ⟨"29.502", "5.2.3.2.1"⟩, ⟨"29.502", "5.2.3.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(stepsOf x n1InformationHasItsAttributeRows).isEmpty
  demands x := (stepsOf x n1InformationHasItsAttributeRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"n1SmInfoFromUe\":{\"contentId\":\"x\"}}", told := [("the request carries N1 SM information of the UE that the sender only forwards", true)] }
  broken := { sent := sessionAnswer .updateSession 200, told := [("the answer carries N1 SM information for the UE that the receiver need not interpret", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n1InformationHasItsAttribute.watch : Watch n1InformationHasItsAttribute where read := amfMessages "n1 information has its attribute"

/-- What the V-SMF or the I-SMF does. -/
def visitedSideBuildsTheNasMessageDuties : List StepDuty := [
  { deed := "parses all the N1 SM information elements of n1SmInfoToUe", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it received n1SmInfoToUe from the anchor SMF"]] },
  { deed := "constructs the NAS SM message to the UE as 24.501 says", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it received n1SmInfoToUe from the anchor SMF"]] },
  { deed := "appends the unknown N1 SM information elements at the end of the NAS SM message to the UE", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it received n1SmInfoToUe from the anchor SMF", "n1SmInfoToUe has N1 SM information elements that it does not know"]] },
  { deed := "comprehends the N1 SM information elements that it need not interpret and that come before the last interpreted one in the message, and can encode them at their place", cases := [["it is the V-SMF or the I-SMF of the PDU session", "its version of the NAS specification has such elements"]] }]
/-- The V-SMF that gets `n1SmInfoToUe` reads all its N1 SM information elements and builds with them the NAS SM message for the UE, as 24.501 says, with the elements that it does not know at the end. It comprehends, and can encode at their right place, all the elements of its version of the NAS specification that it need not interpret and that come before the last interpreted one that it implements in the message. An I-SMF does the same. -/
abbrev visitedSideBuildsTheNasMessage : Rule (AmfDeed "visited side builds the nas message") where
  sources := [⟨"29.502", "5.2.3.1.2"⟩, ⟨"29.502", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x visitedSideBuildsTheNasMessageDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "parses all the N1 SM information elements of n1SmInfoToUe", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("it received n1SmInfoToUe from the anchor SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "comprehends the N1 SM information elements that it need not interpret and that come before the last interpreted one in the message, and can encode them at their place", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("its version of the NAS specification has such elements", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSideBuildsTheNasMessage.watch : Watch visitedSideBuildsTheNasMessage where read := amfDeeds "visited side builds the nas message"

/-- What the anchor SMF does. -/
def anchorTreatsUnknownN1Duties : List StepDuty := [
  { deed := "processes the N1 SM information element of unknownN1SmInfo", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it received unknownN1SmInfo from the V-SMF or the I-SMF", "the V-SMF or the I-SMF need not interpret the information element"]] },
  { deed := "drops the N1 SM information element of unknownN1SmInfo", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it received unknownN1SmInfo from the V-SMF or the I-SMF", "the V-SMF or the I-SMF has to interpret the information element"]] },
  { deed := "transfers this N1 SM information to the V-SMF or the I-SMF in n1SmInfoToUe", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it has N1 SM information for the UE that the V-SMF or the I-SMF need not interpret"]] },
  { deed := "encodes the N1 SM information elements of n1SmInfoToUe as 24.501 says, with their type field, and their length field for a TLV or a TLV-E", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it has N1 SM information for the UE that the V-SMF or the I-SMF need not interpret"]] },
  { deed := "puts the N1 SM information elements of n1SmInfoToUe in the order of 24.501", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it has N1 SM information for the UE that the V-SMF or the I-SMF need not interpret"]] }]
/-- The H-SMF that gets `unknownN1SmInfo` processes the N1 SM information elements that the V-SMF need not interpret, and drops the others. It gives the N1 SM information for the UE that the V-SMF need not interpret in `n1SmInfoToUe`, in the order of 24.501, each element with its type field, and its length field for a TLV or a TLV-E. An SMF with an I-SMF does the same. -/
abbrev anchorTreatsUnknownN1 : Rule (AmfDeed "anchor treats unknown n1") where
  sources := [⟨"29.502", "5.2.3.1.3"⟩, ⟨"29.502", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorTreatsUnknownN1Duties
  demands x := x.done
  respected := { nfType := "SMF", deed := "processes the N1 SM information element of unknownN1SmInfo", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it received unknownN1SmInfo from the V-SMF or the I-SMF", true), ("the V-SMF or the I-SMF need not interpret the information element", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the N1 SM information elements of n1SmInfoToUe in the order of 24.501", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it has N1 SM information for the UE that the V-SMF or the I-SMF need not interpret", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorTreatsUnknownN1.watch : Watch anchorTreatsUnknownN1 where read := amfDeeds "anchor treats unknown n1"

/-- What the anchor SMF does not do. -/
def anchorDoesNotUseWhatItShouldDropDuties : List StepDuty := [
  { deed := "processes the N1 SM information element of unknownN1SmInfo", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it received unknownN1SmInfo from the V-SMF or the I-SMF", "the V-SMF or the I-SMF has to interpret the information element"]] }]
/-- The H-SMF does not process an element of `unknownN1SmInfo` that the V-SMF has to interpret, even if it comprehends it. -/
abbrev anchorDoesNotUseWhatItShouldDrop : Rule (AmfDeed "anchor does not use what it should drop") where
  sources := [⟨"29.502", "5.2.3.1.3"⟩, ⟨"29.502", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x anchorDoesNotUseWhatItShouldDropDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "processes the N1 SM information element of unknownN1SmInfo", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it received unknownN1SmInfo from the V-SMF or the I-SMF", true), ("the V-SMF or the I-SMF has to interpret the information element", true)], done := false }
  broken := { nfType := "SMF", deed := "processes the N1 SM information element of unknownN1SmInfo", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it received unknownN1SmInfo from the V-SMF or the I-SMF", true), ("the V-SMF or the I-SMF has to interpret the information element", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorDoesNotUseWhatItShouldDrop.watch : Watch anchorDoesNotUseWhatItShouldDrop where read := amfDeeds "anchor does not use what it should drop"

/-- What should be possible. -/
def newN1InformationShouldNotMatterDuties : List StepDuty := [
  { deed := "handles N1 SM information that it only transfers without impact of its extension in a later release", cases := [["it is the V-SMF or the I-SMF of the PDU session", "a later release of the NAS specification extended N1 SM information that is only transferred"]] },
  { deed := "supports a new SM feature that needs the anchor SMF alone without impact on the V-SMF or the I-SMF", cases := [["it is the H-SMF, or the SMF behind an I-SMF", "it complies with a later release of the NAS specification than the V-SMF or the I-SMF"]] }]
/-- Later extensions of the N1 SM information that only goes through should not have any effect on the V-SMF. A new SM feature that needs the support of the H-SMF alone should be possible without one on the V-SMF, when the H-SMF follows a later release. -/
abbrev newN1InformationShouldNotMatter : Rule (AmfDeed "new n1 information should not matter") where
  sources := [⟨"29.502", "5.2.3.1.1"⟩, ⟨"29.502", "5.2.3.2.1"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x newN1InformationShouldNotMatterDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "handles N1 SM information that it only transfers without impact of its extension in a later release", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("a later release of the NAS specification extended N1 SM information that is only transferred", true)], done := true }
  broken := { nfType := "SMF", deed := "supports a new SM feature that needs the anchor SMF alone without impact on the V-SMF or the I-SMF", told := [("it is the H-SMF, or the SMF behind an I-SMF", true), ("it complies with a later release of the NAS specification than the V-SMF or the I-SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newN1InformationShouldNotMatter.watch : Watch newN1InformationShouldNotMatter where read := amfDeeds "new n1 information should not matter"

/-! ## Requests that come late -/

/-- Which request has the header. -/
def creationHasItsOriginationTimeRows : List StepContent := [
  { ops := [.createContext], turn := .request, cases := [["the handling of late requests is supported, and enabled by the policy of the operator"]], has := [([["(header)", "3gpp-sbi-origination-timestamp"]], [])] },
  { ops := [.createSession], turn := .request, cases := [["the handling of late requests is supported, and enabled by the policy of the operator", "the AMF gave the origination time stamp"]], has := [([["(header)", "3gpp-sbi-origination-timestamp"]], [])] }]
/-- When this procedure is supported and the policy of the operator enables it, a Create SM Context has the time at which the AMF started it in the header 3gpp-Sbi-Origination-Timestamp. The Create of the V-SMF or the I-SMF has this header when the AMF gave it. -/
abbrev creationHasItsOriginationTime : Rule (AmfSent "creation has its origination time") where
  sources := [⟨"29.502", "5.2.3.3.1.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x creationHasItsOriginationTimeRows).isEmpty
  demands x := (stepsOf x creationHasItsOriginationTimeRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\"}" (headers := [("3gpp-sbi-origination-timestamp", "http://smf2.example.com/x/7")]), told := [("the handling of late requests is supported, and enabled by the policy of the operator", true)] }
  broken := { sent := sessionAsk .createSession "{\"anType\":\"3GPP_ACCESS\",\"dnn\":\"internet\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"}}", told := [("the handling of late requests is supported, and enabled by the policy of the operator", true), ("the AMF gave the origination time stamp", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def creationHasItsOriginationTime.watch : Watch creationHasItsOriginationTime where read := amfMessages "creation has its origination time"

/-- What each side does. -/
def originationTimeIsForwardedDuties : List StepDuty := [
  { deed := "is synchronized with NTP", cases := [["it is the AMF", "it originates requests to create SM contexts"]] },
  { deed := "forwards the origination time stamp of the AMF to the anchor SMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "the handling of late requests is supported, and enabled by the policy of the operator", "the AMF gave the origination time stamp"]] }]
/-- The AMFs of a network are synchronized with NTP. The V-SMF or the I-SMF forwards the time stamp that it got from the AMF as it is. -/
abbrev originationTimeIsForwarded : Rule (AmfDeed "origination time is forwarded") where
  sources := [⟨"29.502", "5.2.3.3.1.1"⟩, ⟨"29.502", "5.2.3.3.1.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x originationTimeIsForwardedDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "is synchronized with NTP", told := [("it is the AMF", true), ("it originates requests to create SM contexts", true)], done := true }
  broken := { nfType := "AMF", deed := "forwards the origination time stamp of the AMF to the anchor SMF", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("the handling of late requests is supported, and enabled by the policy of the operator", true), ("the AMF gave the origination time stamp", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def originationTimeIsForwarded.watch : Watch originationTimeIsForwarded where read := amfDeeds "origination time is forwarded"

/-- When the request is accepted. -/
def laterRequestIsAcceptedDuties : List StepDuty := [
  { deed := "takes the request as more recent than the existing PDU session and accepts it", cases := [["it is the SMF", "the handling of late requests is supported, and enabled by the policy of the operator", "the request collides with an existing SM context or PDU session context", "both the request and the existing PDU session have an origination time stamp", "the origination time stamp of the request is more recent than the stored one"], ["it is the SMF", "the handling of late requests is supported, and enabled by the policy of the operator", "the request collides with an existing SM context or PDU session context", "no origination time stamp was given for the request or for the existing PDU session"]] }]
/-- The SMF takes a request that collides with an existing context as the more recent one, and accepts it, when its time stamp is more recent than the stored one, or when one of the two PDU sessions has no time stamp. -/
abbrev laterRequestIsAccepted : Rule (AmfDeed "later request is accepted") where
  sources := [⟨"29.502", "5.2.3.3.1.1"⟩, ⟨"29.502", "5.2.3.3.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x laterRequestIsAcceptedDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "takes the request as more recent than the existing PDU session and accepts it", told := [("it is the SMF", true), ("the handling of late requests is supported, and enabled by the policy of the operator", true), ("the request collides with an existing SM context or PDU session context", true), ("both the request and the existing PDU session have an origination time stamp", true), ("the origination time stamp of the request is more recent than the stored one", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the request as more recent than the existing PDU session and accepts it", told := [("it is the SMF", true), ("the handling of late requests is supported, and enabled by the policy of the operator", true), ("the request collides with an existing SM context or PDU session context", true), ("both the request and the existing PDU session have an origination time stamp", true), ("the origination time stamp of the request is more recent than the stored one", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterRequestIsAccepted.watch : Watch laterRequestIsAccepted where read := amfDeeds "later request is accepted"

/-- When the request is not accepted. -/
def lateRequestIsNotAcceptedDuties : List StepDuty := [
  { deed := "takes the request as more recent than the existing PDU session and accepts it", cases := [["it is the SMF", "the handling of late requests is supported, and enabled by the policy of the operator", "the request collides with an existing SM context or PDU session context", "both the request and the existing PDU session have an origination time stamp"]], fails := ["the origination time stamp of the request is more recent than the stored one"] }]
/-- The SMF does not accept such a request when both have a time stamp and the one of the request is not more recent. -/
abbrev lateRequestIsNotAccepted : Rule (AmfDeed "late request is not accepted") where
  sources := [⟨"29.502", "5.2.3.3.1.1"⟩, ⟨"29.502", "5.2.3.3.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x lateRequestIsNotAcceptedDuties
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "takes the request as more recent than the existing PDU session and accepts it", told := [("it is the SMF", true), ("the handling of late requests is supported, and enabled by the policy of the operator", true), ("the request collides with an existing SM context or PDU session context", true), ("both the request and the existing PDU session have an origination time stamp", true), ("the origination time stamp of the request is more recent than the stored one", false)], done := false }
  broken := { nfType := "SMF", deed := "takes the request as more recent than the existing PDU session and accepts it", told := [("it is the SMF", true), ("the handling of late requests is supported, and enabled by the policy of the operator", true), ("the request collides with an existing SM context or PDU session context", true), ("both the request and the existing PDU session have an origination time stamp", true), ("the origination time stamp of the request is more recent than the stored one", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateRequestIsNotAccepted.watch : Watch lateRequestIsNotAccepted where read := amfDeeds "late request is not accepted"

/-- The refusals, each with its case. -/
def lateRequestIsRefusedCases : List StepRefusal := [
  { ops := [.createContext, .createSession], cases := [["the handling of late requests is supported, and enabled by the policy of the operator", "the request collides with an existing SM context or PDU session context", "the origination time stamp of the request is less recent than the stored one"]], code := 403, causes := ["LATE_OVERLAPPING_REQUEST"] }]
/-- The SMF refuses a request whose time stamp is less recent than the one of the existing PDU session with 403 and the application error LATE_OVERLAPPING_REQUEST. -/
abbrev lateRequestIsRefused : Rule (AmfSent "late request is refused") where
  sources := [⟨"29.502", "5.2.3.3.1.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(refusalsFor x lateRequestIsRefusedCases).isEmpty
  demands x := (refusalsFor x lateRequestIsRefusedCases).any (refusesSo x)
  respected := { sent := sessionAnswer .createContext 403 "{\"error\":{\"cause\":\"LATE_OVERLAPPING_REQUEST\"}}" (headers := [("content-type", "application/json")]), told := [("the handling of late requests is supported, and enabled by the policy of the operator", true), ("the request collides with an existing SM context or PDU session context", true), ("the origination time stamp of the request is less recent than the stored one", true)] }
  broken := { sent := sessionAnswer .createContext 500 "{\"error\":{\"cause\":\"SYSTEM_FAILURE\"}}" (headers := [("content-type", "application/json")]), told := [("the handling of late requests is supported, and enabled by the policy of the operator", true), ("the request collides with an existing SM context or PDU session context", true), ("the origination time stamp of the request is less recent than the stored one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lateRequestIsRefused.watch : Watch lateRequestIsRefused where read := amfMessages "late request is refused"

/-- A request may have the headers 3gpp-Sbi-Origination-Timestamp and 3gpp-Sbi-Max-Rsp-Time, and 3gpp-Sbi-Sender-Timestamp with them or not. -/
abbrev timedRequestMayHaveItsHeaders : Rule (AmfSent "timed request may have its headers") where
  sources := [⟨"29.502", "5.2.3.3.2.1"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := x.byNf && x.isRequest && (opIn x).isSome
  demands x := ["3gpp-sbi-origination-timestamp", "3gpp-sbi-max-rsp-time"].all x.sent.hasHeader
  respected := { sent := sessionAsk .createContext "{}" (headers := [("3gpp-sbi-origination-timestamp", "Sun, 04 Aug 2019 08:49:37.845 GMT"), ("3gpp-sbi-max-rsp-time", "10000")]) }
  broken := { sent := sessionAsk .createContext "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timedRequestMayHaveItsHeaders.watch : Watch timedRequestMayHaveItsHeaders where read := amfMessages "timed request may have its headers"

/-- What the sender does. -/
def responseTimeIsCountedDuties : List StepDuty := [
  { deed := "counts 3gpp-Sbi-Max-Rsp-Time in milliseconds from the sender time stamp", cases := [["its request has 3gpp-Sbi-Max-Rsp-Time", "its request has 3gpp-Sbi-Sender-Timestamp"]] },
  { deed := "counts 3gpp-Sbi-Max-Rsp-Time in milliseconds from the origination time stamp", cases := [["its request has 3gpp-Sbi-Max-Rsp-Time", "its request has 3gpp-Sbi-Origination-Timestamp", "its request has no 3gpp-Sbi-Sender-Timestamp"]] },
  { deed := "sets 3gpp-Sbi-Max-Rsp-Time to less than the one that it received from the AMF", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it gives a sender time stamp and a maximum response time of its own in its request", "the AMF gave a maximum response time"]] },
  { deed := "applies the procedure of 29.500 6.11.2 for requests that timed out at the client", cases := [["it sends or receives a request with 3gpp-Sbi-Max-Rsp-Time"]] }]
/-- The maximum response time is the number of milliseconds since the time in 3gpp-Sbi-Sender-Timestamp when the request has this header, and since the one in 3gpp-Sbi-Origination-Timestamp otherwise. A V-SMF or an I-SMF that gives its own gives a smaller one than it got from the AMF. Requests that timed out at their client are handled as 29.500 6.11.2 says. -/
abbrev responseTimeIsCounted : Rule (AmfDeed "response time is counted") where
  sources := [⟨"29.502", "5.2.3.3.2.1"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := ["AMF", "SMF"].contains x.nfType && isStep x responseTimeIsCountedDuties
  demands x := x.done
  respected := { nfType := "AMF", deed := "counts 3gpp-Sbi-Max-Rsp-Time in milliseconds from the sender time stamp", told := [("its request has 3gpp-Sbi-Max-Rsp-Time", true), ("its request has 3gpp-Sbi-Sender-Timestamp", true)], done := true }
  broken := { nfType := "AMF", deed := "applies the procedure of 29.500 6.11.2 for requests that timed out at the client", told := [("it sends or receives a request with 3gpp-Sbi-Max-Rsp-Time", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseTimeIsCounted.watch : Watch responseTimeIsCounted where read := amfDeeds "response time is counted"

/-- What the V-SMF or the I-SMF may do. -/
def intermediateMayTimeItsRequestDuties : List StepDuty := [
  { deed := "puts the time of sending in 3gpp-Sbi-Sender-Timestamp, with the corresponding 3gpp-Sbi-Max-Rsp-Time", cases := [["it is the V-SMF or the I-SMF of the PDU session", "it sends a request to the anchor SMF"]] }]
/-- A V-SMF or an I-SMF may put 3gpp-Sbi-Sender-Timestamp in its request, with the time at which it sends it, and the 3gpp-Sbi-Max-Rsp-Time that goes with it. -/
abbrev intermediateMayTimeItsRequest : Rule (AmfDeed "intermediate may time its request") where
  sources := [⟨"29.502", "5.2.3.3.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := ["SMF"].contains x.nfType && isStep x intermediateMayTimeItsRequestDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "puts the time of sending in 3gpp-Sbi-Sender-Timestamp, with the corresponding 3gpp-Sbi-Max-Rsp-Time", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("it sends a request to the anchor SMF", true)], done := true }
  broken := { nfType := "SMF", deed := "puts the time of sending in 3gpp-Sbi-Sender-Timestamp, with the corresponding 3gpp-Sbi-Max-Rsp-Time", told := [("it is the V-SMF or the I-SMF of the PDU session", true), ("it sends a request to the anchor SMF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateMayTimeItsRequest.watch : Watch intermediateMayTimeItsRequest where read := amfDeeds "intermediate may time its request"

/-! ## The location of the UE -/

/-- The parts of a location in each access. -/
def locationHasItsPartsRows : List StepContent := [
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, shows := [(["ueLocation", "nrLocation"], "")], has := [([["ueLocation", "nrLocation", "tai"]], []), ([["ueLocation", "nrLocation", "ncgi"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, shows := [(["ueLocation", "eutraLocation"], "")], has := [([["ueLocation", "eutraLocation", "tai"]], []), ([["ueLocation", "eutraLocation", "ecgi"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "n3gppTai"]], []), ([["ueLocation", "n3gaLocation", "ueIpv4Addr"], ["ueLocation", "n3gaLocation", "ueIpv6Addr"], ["ueLocation", "n3gaLocation", "tnapId"], ["ueLocation", "n3gaLocation", "twapId"], ["ueLocation", "n3gaLocation", "gli"], ["ueLocation", "n3gaLocation", "hfcNodeId"], ["ueLocation", "n3gaLocation", "gci"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, cases := [["the non-3GPP access is an untrusted one"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "ueIpv4Addr"], ["ueLocation", "n3gaLocation", "ueIpv6Addr"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, cases := [["the non-3GPP access is an untrusted one", "a NAT was detected"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "portNumber"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, cases := [["the non-3GPP access is a trusted one"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "tnapId"], ["ueLocation", "n3gaLocation", "twapId"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, cases := [["the access is a wireline one"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "gli"], ["ueLocation", "n3gaLocation", "hfcNodeId"], ["ueLocation", "n3gaLocation", "gci"]], [])] },
  { ops := [.updateVisited], turn := .code 200, shows := [(["ueLocation", "nrLocation"], "")], has := [([["ueLocation", "nrLocation", "tai"]], []), ([["ueLocation", "nrLocation", "ncgi"]], [])] },
  { ops := [.updateVisited], turn := .code 200, shows := [(["ueLocation", "eutraLocation"], "")], has := [([["ueLocation", "eutraLocation", "tai"]], []), ([["ueLocation", "eutraLocation", "ecgi"]], [])] },
  { ops := [.updateVisited], turn := .code 200, shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "n3gppTai"]], []), ([["ueLocation", "n3gaLocation", "ueIpv4Addr"], ["ueLocation", "n3gaLocation", "ueIpv6Addr"], ["ueLocation", "n3gaLocation", "tnapId"], ["ueLocation", "n3gaLocation", "twapId"], ["ueLocation", "n3gaLocation", "gli"], ["ueLocation", "n3gaLocation", "hfcNodeId"], ["ueLocation", "n3gaLocation", "gci"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the non-3GPP access is an untrusted one"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "ueIpv4Addr"], ["ueLocation", "n3gaLocation", "ueIpv6Addr"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the non-3GPP access is an untrusted one", "a NAT was detected"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "portNumber"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the non-3GPP access is a trusted one"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "tnapId"], ["ueLocation", "n3gaLocation", "twapId"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the access is a wireline one"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "gli"], ["ueLocation", "n3gaLocation", "hfcNodeId"], ["ueLocation", "n3gaLocation", "gci"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, shows := [(["addUeLocation", "nrLocation"], "")], has := [([["addUeLocation", "nrLocation", "tai"]], []), ([["addUeLocation", "nrLocation", "ncgi"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, shows := [(["addUeLocation", "eutraLocation"], "")], has := [([["addUeLocation", "eutraLocation", "tai"]], []), ([["addUeLocation", "eutraLocation", "ecgi"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "n3gppTai"]], []), ([["addUeLocation", "n3gaLocation", "ueIpv4Addr"], ["addUeLocation", "n3gaLocation", "ueIpv6Addr"], ["addUeLocation", "n3gaLocation", "tnapId"], ["addUeLocation", "n3gaLocation", "twapId"], ["addUeLocation", "n3gaLocation", "gli"], ["addUeLocation", "n3gaLocation", "hfcNodeId"], ["addUeLocation", "n3gaLocation", "gci"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, cases := [["the non-3GPP access is an untrusted one"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "ueIpv4Addr"], ["addUeLocation", "n3gaLocation", "ueIpv6Addr"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, cases := [["the non-3GPP access is an untrusted one", "a NAT was detected"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "portNumber"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, cases := [["the non-3GPP access is a trusted one"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "tnapId"], ["addUeLocation", "n3gaLocation", "twapId"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, cases := [["the access is a wireline one"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "gli"], ["addUeLocation", "n3gaLocation", "hfcNodeId"], ["addUeLocation", "n3gaLocation", "gci"]], [])] },
  { ops := [.updateVisited], turn := .code 200, shows := [(["addUeLocation", "nrLocation"], "")], has := [([["addUeLocation", "nrLocation", "tai"]], []), ([["addUeLocation", "nrLocation", "ncgi"]], [])] },
  { ops := [.updateVisited], turn := .code 200, shows := [(["addUeLocation", "eutraLocation"], "")], has := [([["addUeLocation", "eutraLocation", "tai"]], []), ([["addUeLocation", "eutraLocation", "ecgi"]], [])] },
  { ops := [.updateVisited], turn := .code 200, shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "n3gppTai"]], []), ([["addUeLocation", "n3gaLocation", "ueIpv4Addr"], ["addUeLocation", "n3gaLocation", "ueIpv6Addr"], ["addUeLocation", "n3gaLocation", "tnapId"], ["addUeLocation", "n3gaLocation", "twapId"], ["addUeLocation", "n3gaLocation", "gli"], ["addUeLocation", "n3gaLocation", "hfcNodeId"], ["addUeLocation", "n3gaLocation", "gci"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the non-3GPP access is an untrusted one"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "ueIpv4Addr"], ["addUeLocation", "n3gaLocation", "ueIpv6Addr"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the non-3GPP access is an untrusted one", "a NAT was detected"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "portNumber"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the non-3GPP access is a trusted one"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "tnapId"], ["addUeLocation", "n3gaLocation", "twapId"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the access is a wireline one"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "gli"], ["addUeLocation", "n3gaLocation", "hfcNodeId"], ["addUeLocation", "n3gaLocation", "gci"]], [])] }]
/-- A location of the UE that is told to the SMF has, over NR, the TAI and the NCGI; over E-UTRA, the TAI and the ECGI; over untrusted non-3GPP access, the TAI and the local IP address of the UE, with its port behind a NAT; over trusted non-3GPP access, the TAI and the identity of the TNAP or of the TWAP; over wireline access, the TAI with the GLI, the HFC node identity or the GCI. -/
abbrev locationHasItsParts : Rule (AmfSent "location has its parts") where
  sources := [⟨"29.502", "5.2.3.4"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x locationHasItsPartsRows).isEmpty
  demands x := (stepsOf x locationHasItsPartsRows).all (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"ueLocation\":{\"nrLocation\":{\"ncgi\":{\"nrCellId\":\"000000001\",\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"}},\"tai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0001\"}}}}" }
  broken := { sent := sessionAnswer .updateVisited 200 "{\"addUeLocation\":{\"n3gaLocation\":{\"n3gppTai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0001\"}}}}", told := [("the access is a wireline one", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationHasItsParts.watch : Watch locationHasItsParts where read := amfMessages "location has its parts"

/-- The options of a location. -/
def locationMayHaveMoreRows : List StepContent := [
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, cases := [["the non-3GPP access is an untrusted one", "the identity of the N3IWF is available"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "n3IwfId"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession, .sendMoData, .transferMoData], turn := .request, cases := [["the access is a wireline one", "the type of the line is available"]], shows := [(["ueLocation", "n3gaLocation", "gli"], "")], has := [([["ueLocation", "n3gaLocation", "w5gbanLineType"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the non-3GPP access is an untrusted one", "the identity of the N3IWF is available"]], shows := [(["ueLocation", "n3gaLocation"], "")], has := [([["ueLocation", "n3gaLocation", "n3IwfId"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the access is a wireline one", "the type of the line is available"]], shows := [(["ueLocation", "n3gaLocation", "gli"], "")], has := [([["ueLocation", "n3gaLocation", "w5gbanLineType"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, cases := [["the non-3GPP access is an untrusted one", "the identity of the N3IWF is available"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "n3IwfId"]], [])] },
  { ops := [.createContext, .updateContext, .releaseContext, .createSession, .updateSession, .releaseSession], turn := .request, cases := [["the access is a wireline one", "the type of the line is available"]], shows := [(["addUeLocation", "n3gaLocation", "gli"], "")], has := [([["addUeLocation", "n3gaLocation", "w5gbanLineType"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the non-3GPP access is an untrusted one", "the identity of the N3IWF is available"]], shows := [(["addUeLocation", "n3gaLocation"], "")], has := [([["addUeLocation", "n3gaLocation", "n3IwfId"]], [])] },
  { ops := [.updateVisited], turn := .code 200, cases := [["the access is a wireline one", "the type of the line is available"]], shows := [(["addUeLocation", "n3gaLocation", "gli"], "")], has := [([["addUeLocation", "n3gaLocation", "w5gbanLineType"]], [])] }]
/-- The location may also have the identity of the N3IWF over untrusted non-3GPP access, and the type of the line with a GLI over wireline access, when they are available. -/
abbrev locationMayHaveMore : Rule (AmfSent "location may have more") where
  sources := [⟨"29.502", "5.2.3.4"⟩]
  strength := .may
  actors := ["AMF", "SMF"]
  applies x := !(stepsOf x locationMayHaveMoreRows).isEmpty
  demands x := (stepsOf x locationMayHaveMoreRows).any (hasAllOf x)
  respected := { sent := sessionAsk .createContext "{\"anType\":\"3GPP_ACCESS\",\"servingNetwork\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"servingNfId\":\"7c1b2c3d-2222-4bc1-b9da-47c9c5d14c02\",\"smContextStatusUri\":\"http://smf2.example.com/x/7\",\"ueLocation\":{\"n3gaLocation\":{\"n3gppTai\":{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0001\"},\"n3IwfId\":\"x\",\"ueIpv4Addr\":\"198.51.100.7\"}}}", told := [("the non-3GPP access is an untrusted one", true), ("the identity of the N3IWF is available", true)] }
  broken := { sent := sessionAnswer .updateVisited 200 "{\"addUeLocation\":{\"n3gaLocation\":{\"gli\":\"x\"}}}", told := [("the access is a wireline one", true), ("the type of the line is available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationMayHaveMore.watch : Watch locationMayHaveMore where read := amfMessages "location may have more"

end FiveG.Smf
