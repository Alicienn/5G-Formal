import FiveG.Ausf.Types
import FiveG.Nssf.SelectionRequests

/-! What the requests and answers of the protection of the steering of roaming and of the UE parameters update hold, and to which AUSF a consumer of the UDM sends them (29.509 5.2.2.3, 5.3, 5.4, 6.2, 6.3). -/
namespace FiveG.Ausf
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt isTrue)

/-! ## Which AUSF -/

/-- The NF to which the request goes, when the consumer sends it directly to a network function. -/
def directTarget {a : String} (x : AusfSent a) : Option SbiNode := x.sent.next.bind fun n => if n.kind == .nf then some n else none

/-- The consumer sends the request to clear a security context, and the requests for SoR and UPU protection, to the AUSF that authenticated the UE; a request for UPU protection also to the one that stores the latest KAUSF of the UE. Judged when the consumer sends the request to the AUSF directly. -/
abbrev requestGoesToTheAusfOfTheUe : Rule (AusfSent "AUSF of the UE") where
  sources := [⟨"29.509", "5.2.2.3.1"⟩, ⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.deregister, .protectSor, .protectUpu] = true ∧ (directTarget x).isSome = true ∧ (x.known "AUSF that authenticated the UE" ≠ [] ∨ x.opIn [.protectUpu] = true ∧ x.known "AUSF with the latest KAUSF" ≠ [])
  demands x := ∀ n ∈ directTarget x, (∀ i ∈ x.known "AUSF that authenticated the UE", n.instanceId = i) ∧ (x.opIn [.protectUpu] = true → ∀ i ∈ x.known "AUSF with the latest KAUSF", n.instanceId = i)
  respected := { sent := ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\"}" [.known "AUSF that authenticated the UE" anAusf.instanceId] }
  broken := { sent := ausfAsk .deregister "{\"supi\":\"imsi-123450000000001\"}" [.known "AUSF that authenticated the UE" "7c1d2e3f-2222-4bc1-b9da-47c9c5d14b02"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestGoesToTheAusfOfTheUe.watch : Watch requestGoesToTheAusfOfTheUe where read := ausfMessages "AUSF of the UE"

/-! ## Steering of roaming -/

/-- A request for SoR protection has no steering container when the list of preferred PLMNs with access technologies in the USIM does not have to change. -/
abbrev noContainerWithoutChange : Rule (AusfSent "steering container without change") where
  sources := [⟨"29.509", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectSor] = true ∧ x.is .noChangeNeeded = true
  demands x := x.json.has "steeringContainer" = false
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":false}", told := [(.noChangeNeeded, true)] }
  broken := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"steeringContainer\":\"AQID\"}", told := [(.noChangeNeeded, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noContainerWithoutChange.watch : Watch noContainerWithoutChange where read := ausfMessages "steering container without change"

/-- A request for SoR protection may then be without transparent container either. -/
abbrev transparentSteeringMayBeLeftOut : Rule (AusfSent "transparent container without change") where
  sources := [⟨"29.509", "6.2.6.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectSor] = true ∧ x.is .noChangeNeeded = true
  demands x := x.json.has "sorTransparentInfo" = false
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"sorHeader\":\"AQ==\"}", told := [(.noChangeNeeded, true)] }
  broken := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"sorHeader\":\"AQ==\",\"sorTransparentInfo\":\"AQID\"}", told := [(.noChangeNeeded, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transparentSteeringMayBeLeftOut.watch : Watch transparentSteeringMayBeLeftOut where read := ausfMessages "transparent container without change"

/-- A request for SoR protection has the SoR Header when the AUSF supports receiving the information of SoR as transparent containers. -/
abbrev headerForTransparentContainers : Rule (AusfSent "SoR Header") where
  sources := [⟨"29.509", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectSor] = true ∧ x.is .ausfSupportsTransparent = true
  demands x := x.json.has "sorHeader" = true
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"sorHeader\":\"AQ==\"}", told := [(.ausfSupportsTransparent, true)] }
  broken := { sent := ausfAsk .protectSor "{\"ackInd\":false}", told := [(.ausfSupportsTransparent, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerForTransparentContainers.watch : Watch headerForTransparentContainers where read := ausfMessages "SoR Header"

/-- The transparent container of the request: `sorTransparentInfo` for SoR, `upuTransparentInfo` for UPU. -/
def transparentOf {a : String} (x : AusfSent a) : String := if x.opIn [.protectUpu] then "upuTransparentInfo" else "sorTransparentInfo"

/-- A request for SoR or UPU protection may have the transparent container when the AUSF supports receiving it. -/
abbrev transparentInfoMayBeSent : Rule (AusfSent "transparent container allowed") where
  sources := [⟨"29.509", "6.2.6.2.2"⟩, ⟨"29.509", "6.3.6.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectSor, .protectUpu] = true ∧ x.is .ausfSupportsTransparent = true
  demands x := x.json.has (transparentOf x) = true
  respected := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"secPacket\":\"AQID\"}],\"upuAckInd\":false,\"upuTransparentInfo\":\"AQID\"}", told := [(.ausfSupportsTransparent, true)] }
  broken := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"secPacket\":\"AQID\"}],\"upuAckInd\":false}", told := [(.ausfSupportsTransparent, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transparentInfoMayBeSent.watch : Watch transparentInfoMayBeSent where read := ausfMessages "transparent container allowed"

/-- A request for SoR or UPU protection has no transparent container when the AUSF does not support receiving it: the feature sorTransparentSupport, or upuTransparentSupport, tells this support. -/
abbrev transparentInfoNeedsTheSupport : Rule (AusfSent "transparent container refused") where
  sources := [⟨"29.509", "6.2.6.2.2"⟩, ⟨"29.509", "6.2.9"⟩, ⟨"29.509", "6.3.6.2.2"⟩, ⟨"29.509", "6.3.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectSor, .protectUpu] = true ∧ x.isNot .ausfSupportsTransparent = true
  demands x := x.json.has (transparentOf x) = false
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"steeringContainer\":\"AQID\"}", told := [(.ausfSupportsTransparent, false)] }
  broken := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"sorTransparentInfo\":\"AQID\"}", told := [(.ausfSupportsTransparent, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transparentInfoNeedsTheSupport.watch : Watch transparentInfoNeedsTheSupport where read := ausfMessages "transparent container refused"

/-- The preferred PLMNs of a steering container given as a list, in their order. -/
def steeringPlmns (j : Json) : List String := (elementsAt j "steeringContainer").map fun s => ((s.values "plmnId").headD .null) |> Nssf.networkOf

/-- A steering container given as a list has the preferred PLMNs in the order of their priority: the first is the one of the highest priority, the last the one of the lowest. -/
abbrev steeringListIsInPriorityOrder : Rule (AusfSent "order of the steering list") where
  sources := [⟨"29.509", "6.2.6.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectSor] = true ∧ steeringPlmns x.json ≠ [] ∧ x.known "preferred PLMN" ≠ []
  demands x := steeringPlmns x.json = x.known "preferred PLMN"
  respected := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"steeringContainer\":[{\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"}},{\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"02\"}}]}" [.known "preferred PLMN" "999-01", .known "preferred PLMN" "999-02"] }
  broken := { sent := ausfAsk .protectSor "{\"ackInd\":false,\"steeringContainer\":[{\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"02\"}},{\"plmnId\":{\"mcc\":\"999\",\"mnc\":\"01\"}}]}" [.known "preferred PLMN" "999-01", .known "preferred PLMN" "999-02"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringListIsInPriorityOrder.watch : Watch steeringListIsInPriorityOrder where read := ausfMessages "order of the steering list"

/-! ## The material of the protection -/

/-- The request asked for the acknowledgement of the UE. -/
def ackAsked {a : String} (x : AusfSent a) : Bool := isTrue x.askedJson "ackInd" || isTrue x.askedJson "upuAckInd"

/-- When the request asked for the acknowledgement of the UE, the answer 200 has the expected MAC of the UE: SoR-XMAC-IUE in `sorXmacIue`, or UPU-XMAC-IUE in `upuXmacIue`. -/
abbrev expectedMacWhenAckAsked : Rule (AusfSent "expected MAC of the UE") where
  sources := [⟨"29.509", "5.3.1"⟩, ⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.2.3.2.4.1"⟩, ⟨"29.509", "6.2.6.2.3"⟩, ⟨"29.509", "6.2.6.3.2"⟩,
    ⟨"29.509", "6.3.3.2.4.1"⟩, ⟨"29.509", "6.3.6.2.3"⟩, ⟨"29.509", "6.3.6.3.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.protectSor, .protectUpu] 200 = true ∧ ackAsked x = true
  demands x := x.json.has (if x.opIn [.protectUpu] then "upuXmacIue" else "sorXmacIue") = true
  respected := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":true}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterSor\":\"0001\",\"sorXmacIue\":\"0123456789abcdef0123456789abcdef\"}" }
  broken := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":true}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterSor\":\"0001\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expectedMacWhenAckAsked.watch : Watch expectedMacWhenAckAsked where read := ausfMessages "expected MAC of the UE"

/-! ## UE parameters update -/

/-- The data of the update in the request. -/
def upuItems (j : Json) : List Json := elementsAt j "upuDataList"

/-- A request for UPU protection has a secured packet with the Routing indicator when this indicator has to be updated, and the Default Configured NSSAI when it has to be updated. -/
abbrev updateCarriesWhatChanges : Rule (AusfSent "content of an update") where
  sources := [⟨"29.509", "6.3.6.2.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectUpu] = true ∧ (x.is .routingIndicatorToUpdate = true ∨ x.is .defaultNssaiToUpdate = true)
  demands x := (x.is .routingIndicatorToUpdate = true → (upuItems x.json).any (·.has "secPacket") = true) ∧ (x.is .defaultNssaiToUpdate = true → (upuItems x.json).any (·.has "defaultConfNssai") = true)
  respected := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"defaultConfNssai\":[{\"sst\":1}]}],\"upuAckInd\":false}", told := [(.defaultNssaiToUpdate, true)] }
  broken := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"secPacket\":\"AQID\"}],\"upuAckInd\":false}", told := [(.defaultNssaiToUpdate, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateCarriesWhatChanges.watch : Watch updateCarriesWhatChanges where read := ausfMessages "content of an update"

/-- The S-NSSAIs of the Default Configured NSSAI in the request. -/
def defaultSlices {a : String} (x : AusfSent a) : List String := (upuItems x.json).flatMap fun d => (elementsAt d "defaultConfNssai").map Nssf.snssaiKey

/-- Each S-NSSAI of the Default Configured NSSAI of an update is one of the single NSSAIs or of the default single NSSAIs of the subscription. -/
abbrev defaultNssaiIsSubscribed : Rule (AusfSent "Default Configured NSSAI in the subscription") where
  sources := [⟨"29.509", "6.3.6.2.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectUpu] = true ∧ defaultSlices x ≠ [] ∧ (x.known "single NSSAI of the subscription" ≠ [] ∨ x.known "default single NSSAI of the subscription" ≠ [])
  demands x := ∀ s ∈ defaultSlices x, s ∈ x.known "single NSSAI of the subscription" ∨ s ∈ x.known "default single NSSAI of the subscription"
  respected := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"defaultConfNssai\":[{\"sst\":1}]}],\"upuAckInd\":false}" [.known "single NSSAI of the subscription" "1"] }
  broken := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"defaultConfNssai\":[{\"sst\":2}]}],\"upuAckInd\":false}" [.known "single NSSAI of the subscription" "1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultNssaiIsSubscribed.watch : Watch defaultNssaiIsSubscribed where read := ausfMessages "Default Configured NSSAI in the subscription"

/-- Each S-NSSAI of the Default Configured NSSAI of an update is one of the default single NSSAIs of the subscription. -/
abbrev defaultNssaiIsOfTheDefaults : Rule (AusfSent "Default Configured NSSAI of the defaults") where
  sources := [⟨"29.509", "6.3.6.2.4"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.asksFor [.protectUpu] = true ∧ defaultSlices x ≠ [] ∧ x.known "default single NSSAI of the subscription" ≠ []
  demands x := ∀ s ∈ defaultSlices x, s ∈ x.known "default single NSSAI of the subscription"
  respected := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"defaultConfNssai\":[{\"sst\":1}]}],\"upuAckInd\":false}" [.known "default single NSSAI of the subscription" "1"] }
  broken := { sent := ausfAsk .protectUpu "{\"upuDataList\":[{\"defaultConfNssai\":[{\"sst\":1},{\"sst\":2}]}],\"upuAckInd\":false}" [.known "default single NSSAI of the subscription" "1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultNssaiIsOfTheDefaults.watch : Watch defaultNssaiIsOfTheDefaults where read := ausfMessages "Default Configured NSSAI of the defaults"

end FiveG.Ausf
