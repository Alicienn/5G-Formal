import FiveG.Ausf.Node

/-! What the nodes around the AUSF do beside the content of their messages: which operation serves what, what the AUSF retrieves and keeps, when a context is cleared, how the protections are computed, and what the APIs leave to other clauses (29.509 5, 6.1, 6.2, 6.3). -/
namespace FiveG.Ausf
open FiveG.Sbi

/-! ## Services, scenarios and operations -/

/-- An AUSF offers the three services Nausf_UEAuthentication, Nausf_SoRProtection and Nausf_UPUProtection. -/
abbrev ausfOffersItsServices : Rule (AusfDecided .offersService) where
  sources := [⟨"29.509", "5.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.about ∈ ["Nausf_UEAuthentication", "Nausf_SoRProtection", "Nausf_UPUProtection"]
  demands x := x.done = true
  respected := { nfType := "AUSF", about := "Nausf_UEAuthentication", done := true }
  broken := { nfType := "AUSF", about := "Nausf_UPUProtection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfOffersItsServices.watch : Watch ausfOffersItsServices where read := ausfDecided .offersService

/-- The scenarios of SNPN in which the AUSF gives its services, as 23.501 5.30.2 describes them. -/
def snpnScenarios : List String := ["SNPN without roaming", "access with credentials of a Credentials Holder with an AAA server", "access with credentials of a Credentials Holder with AUSF and UDM",
  "onboarding without Default Credentials Server", "onboarding with a Default Credentials Server with an AAA server", "onboarding with a Default Credentials Server with AUSF and UDM"]

/-- The AUSF gives its services in the scenarios of SNPN of the list (`snpnScenarios`): an SNPN that does not support roaming; access to an SNPN with the credentials of a Credentials Holder that uses an AAA server, or an AUSF and a UDM; onboarding of UEs without Default Credentials Server, or with one that uses an AAA server, or an AUSF and a UDM. -/
abbrev ausfServesSnpnScenarios : Rule (AusfDecided .servesScenario) where
  sources := [⟨"29.509", "5.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.about ∈ snpnScenarios
  demands x := x.done = true
  respected := { nfType := "AUSF", about := "SNPN without roaming", done := true }
  broken := { nfType := "AUSF", about := "onboarding without Default Credentials Server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfServesSnpnScenarios.watch : Watch ausfServesSnpnScenarios where read := ausfDecided .servesScenario

/-- What the operations of the AUSF services are for, as `usesOperation` names them, and which NF does it; `nfType` is empty for any consumer. The operation is the word before the colon.
From: 29.509 5.2.2.1, 29.509 5.2.2.2.1, 29.509 5.3.2.2.1, 29.509 5.4.2.2.1
Differs: FiveG.Nssf.OperationPurpose, the purposes of the operations of another service -/
structure AusfPurpose where
  purpose : String
  nfType : String := ""
deriving DecidableEq

def ausfPurposes : List AusfPurpose := [
  ⟨"Authenticate: authentication of a UE", "AMF"⟩, ⟨"Authenticate: authentication of a UE for NSWO", "NSWOF"⟩, ⟨"Authenticate: removal of the authentication result in the UDM", "AMF"⟩,
  ⟨"Authenticate: authentication of an FN-RG registered via a W-AGF", "AMF"⟩, ⟨"Deregister: clearing of a security context", ""⟩, ⟨"ProseAuthenticate: authentication of a 5G ProSe Remote UE or End UE", "AMF"⟩,
  ⟨"Protect: steering of the UE in a VPLMN during registration", ""⟩, ⟨"Protect: steering of the UE in a VPLMN after registration", ""⟩, ⟨"Protect: UE parameters update", ""⟩]
/-- The row is for this node. -/
def ausfServesHere (x : AusfDecided .usesOperation) : Bool := ausfPurposes.any fun r => r.purpose == x.about && (r.nfType == "" || r.nfType == x.nfType)

/-- For each purpose of the operations of the AUSF services, the node uses the operation that is for it (`ausfPurposes`). Authenticate: an AMF, to authenticate a UE, to have the AUSF remove the result of the authentication in the UDM, and for an FN-RG that registers via a W-AGF; an NSWOF, to authenticate a UE for NSWO. Deregister: a consumer such as the UDM, to have a security context cleared. ProseAuthenticate: an AMF, for a 5G ProSe Remote UE or End UE. Protect of SoRProtection: a consumer such as the UDM, for the steering of the UE in a VPLMN during and after registration. Protect of UPUProtection: for the UE parameters update. -/
abbrev ausfOperationsServeTheirPurpose : Rule (AusfDecided .usesOperation) where
  sources := [⟨"29.509", "5.2.1"⟩, ⟨"29.509", "5.2.2.1"⟩, ⟨"29.509", "5.2.2.2.1"⟩, ⟨"29.509", "5.2.2.2.3.1"⟩, ⟨"29.509", "5.2.2.3.1"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "5.3.1"⟩, ⟨"29.509", "5.3.2.1"⟩,
    ⟨"29.509", "5.3.2.2.1"⟩, ⟨"29.509", "5.4.1"⟩, ⟨"29.509", "5.4.2.1"⟩, ⟨"29.509", "5.4.2.2.1"⟩, ⟨"29.509", "6.1.3.2.4.2.1"⟩, ⟨"29.509", "6.2.3.2.4.2.1"⟩, ⟨"29.509", "6.3.3.2.4.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ ausfServesHere x = true ∧ x.is .needsIt = true
  demands x := x.done = true
  respected := { nfType := "NSWOF", about := "Authenticate: authentication of a UE for NSWO", told := [(.needsIt, true)], done := true }
  broken := { nfType := "UDM", about := "Protect: UE parameters update", told := [(.needsIt, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfOperationsServeTheirPurpose.watch : Watch ausfOperationsServeTheirPurpose where read := ausfDecided .usesOperation

/-! ## Authentication -/

/-- What the AUSF retrieves, from where, and the request that gives the occasion: for a UE, or a 5G ProSe UE with its SUCI, the authentication data and method from the UDM; for a 5G ProSe UE with a CP-PRUK ID, the CP-PRUK from the PAnF; for an FN-RG, its SUPI and the indication that it needs no authentication, from the UDM. -/
def retrievals : List (String × AusfCondition) := [("authentication data and method from the UDM", .ueAuthenticationAsked), ("authentication data and method from the UDM", .proseWithSuci),
  ("CP-PRUK from the PAnF", .proseWithPrukId), ("SUPI and indication of no authentication from the UDM", .fnRgRegistration)]

/-- The AUSF retrieves what it needs for the request that it received (`retrievals`): the authentication method and data of the UE from the UDM, when asked to authenticate a UE or a 5G ProSe UE with its SUCI; the CP-PRUK from the PAnF, when the request gives a CP-PRUK ID; the SUPI and the indication that no authentication is needed from the UDM, for an FN-RG. -/
abbrev ausfRetrievesWhatItNeeds : Rule (AusfDecided .retrievesData) where
  sources := [⟨"29.509", "5.2.2.2.1"⟩, ⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ (retrievals.any fun r => r.1 == x.about && x.is r.2) = true
  demands x := x.done = true
  respected := { nfType := "AUSF", about := "CP-PRUK from the PAnF", told := [(.proseWithPrukId, true)], done := true }
  broken := { nfType := "AUSF", about := "SUPI and indication of no authentication from the UDM", told := [(.fnRgRegistration, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfRetrievesWhatItNeeds.watch : Watch ausfRetrievesWhatItNeeds where read := ausfDecided .retrievesData

/-- For an FN-RG that registers via a W-AGF, the AUSF does not authenticate it. -/
abbrev fnRgIsNotAuthenticated : Rule (AusfDecided .authenticatesUe) where
  sources := [⟨"29.509", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.is .fnRgRegistration = true
  demands x := x.done = false
  respected := { nfType := "AUSF", told := [(.fnRgRegistration, true)], done := false }
  broken := { nfType := "AUSF", told := [(.fnRgRegistration, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fnRgIsNotAuthenticated.watch : Watch fnRgIsNotAuthenticated where read := ausfDecided .authenticatesUe

def ausfSubresources : List String := ["5g-aka-confirmation", "eap-session", "prose-auth"]

/-- When it answers with success the start of an authentication of a UE or of a 5G ProSe UE with its SUCI, the AUSF creates the subresource of the method: "5g-aka-confirmation" for 5G AKA, "eap-session" for an EAP-based method, "prose-auth" for a 5G ProSe UE. -/
abbrev subresourceIsCreated : Rule (AusfDecided .createsSubresource) where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.3.1"⟩, ⟨"29.509", "6.1.3.4.1"⟩, ⟨"29.509", "6.1.3.7.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.about ∈ ausfSubresources ∧ x.is .succeeded = true ∧ x.isNot .subresourceExists = true
  demands x := x.done = true
  respected := { nfType := "AUSF", about := "eap-session", told := [(.succeeded, true), (.subresourceExists, false)], done := true }
  broken := { nfType := "AUSF", about := "prose-auth", told := [(.succeeded, true), (.subresourceExists, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subresourceIsCreated.watch : Watch subresourceIsCreated where read := ausfDecided .createsSubresource

/-- There is only one subresource of a kind per UE, and per serving network for the authentications of a UE: the AUSF does not create a second one while one exists. -/
abbrev oneSubresourcePerUe : Rule (AusfDecided .createsSubresource) where
  sources := [⟨"29.509", "5.2.2.2.2"⟩, ⟨"29.509", "5.2.2.2.3.2"⟩, ⟨"29.509", "5.2.2.4.1"⟩, ⟨"29.509", "6.1.3.3.2"⟩, ⟨"29.509", "6.1.3.4.2"⟩, ⟨"29.509", "6.1.3.7.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.about ∈ ausfSubresources ∧ x.is .subresourceExists = true
  demands x := x.done = false
  respected := { nfType := "AUSF", about := "5g-aka-confirmation", told := [(.subresourceExists, true)], done := false }
  broken := { nfType := "AUSF", about := "5g-aka-confirmation", told := [(.subresourceExists, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSubresourcePerUe.watch : Watch oneSubresourcePerUe where read := ausfDecided .createsSubresource

/-- The AUSF does not keep "5g-aka-confirmation" after it has read its content, nor "eap-session" and "prose-auth" after their EAP exchanges. -/
abbrev subresourceIsNotKept : Rule (AusfDecided .keepsSubresource) where
  sources := [⟨"29.509", "6.1.3.3.1"⟩, ⟨"29.509", "6.1.3.4.1"⟩, ⟨"29.509", "6.1.3.7.1"⟩]
  strength := .should
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.about ∈ ausfSubresources ∧ x.is .subresourceUsed = true
  demands x := x.done = false
  respected := { nfType := "AUSF", about := "eap-session", told := [(.subresourceUsed, true)], done := false }
  broken := { nfType := "AUSF", about := "5g-aka-confirmation", told := [(.subresourceUsed, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subresourceIsNotKept.watch : Watch subresourceIsNotKept where read := ausfDecided .keepsSubresource

/-- The subresources whose removal each case asks for: after the purge of the data of the subscriber or a failed NAS security mode control, the one of the UE; after a failed authentication of a 5G ProSe UE, "prose-auth". -/
def removalDue (x : AusfDecided .removesResult) : Bool :=
  ((x.is .purgedAfterDeregistration || x.is .securityModeFailed) && (x.about == "5g-aka-confirmation" || x.about == "eap-session")) || (x.is .proseAuthenticationFailed && x.about == "prose-auth")

/-- The AMF asks the AUSF, with a DELETE of the subresource, to have the result of the authentication removed in the UDM: with "5g-aka-confirmation" or "eap-session" when it purges the data of the subscriber after the UE deregistered, or when the NAS security mode control fails after a successful authentication in the registration; with "prose-auth" when the authentication of a 5G ProSe Remote UE or End UE fails. -/
abbrev amfRemovesTheResult : Rule (AusfDecided .removesResult) where
  sources := [⟨"29.509", "5.2.2.2.1"⟩, ⟨"29.509", "5.2.2.2.5"⟩, ⟨"29.509", "5.2.2.2.6"⟩, ⟨"29.509", "5.2.2.4.2"⟩, ⟨"29.509", "6.1.3.3.3.2"⟩, ⟨"29.509", "6.1.3.4.3.2"⟩, ⟨"29.509", "6.1.3.7.3.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.kind = .nf ∧ x.nfType = "AMF" ∧ removalDue x = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "prose-auth", told := [(.proseAuthenticationFailed, true)], done := true }
  broken := { nfType := "AMF", about := "eap-session", told := [(.securityModeFailed, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfRemovesTheResult.watch : Watch amfRemovesTheResult where read := ausfDecided .removesResult

/-- After it accepted the DELETE of the result of an authentication, the AUSF sends a DELETE to the UDM to remove the result of the authentication of the UE. -/
abbrev ausfRemovesTheResultAtTheUdm : Rule (AusfDecided .removesResultAtUdm) where
  sources := [⟨"29.509", "5.2.2.2.5"⟩, ⟨"29.509", "5.2.2.2.6"⟩, ⟨"29.509", "5.2.2.4.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.is .removalAccepted = true
  demands x := x.done = true
  respected := { nfType := "AUSF", told := [(.removalAccepted, true)], done := true }
  broken := { nfType := "AUSF", told := [(.removalAccepted, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfRemovesTheResultAtTheUdm.watch : Watch ausfRemovesTheResultAtTheUdm where read := ausfDecided .removesResultAtUdm

/-- When the UE was authenticated again, in the same or in another serving network, through another AUSF instance, the consumer such as the UDM asks the old AUSF to clear the stale security context, so that only the latest KAUSF stays in the network. -/
abbrev staleContextIsCleared : Rule (AusfDecided .requestsContextDeletion) where
  sources := [⟨"29.509", "5.2.2.3.1"⟩, ⟨"29.509", "6.1.3.2.4.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byAusf = false ∧ x.is .authenticatedViaAnotherAusf = true ∧ x.is .holdsLatestKausf = false
  demands x := x.done = true
  respected := { nfType := "UDM", told := [(.authenticatedViaAnotherAusf, true)], done := true }
  broken := { nfType := "UDM", told := [(.authenticatedViaAnotherAusf, true), (.holdsLatestKausf, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staleContextIsCleared.watch : Watch staleContextIsCleared where read := ausfDecided .requestsContextDeletion

/-- The UDM may also ask to clear the context when the UE is no longer registered over any access type or serving network. -/
abbrev contextMayBeClearedAfterDeregistration : Rule (AusfDecided .requestsContextDeletion) where
  sources := [⟨"29.509", "5.2.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.nfType = "UDM" ∧ x.is .noLongerRegistered = true ∧ ¬(x.is .holdsLatestKausf = true ∧ x.is .connectedElsewhere = true)
  demands x := x.done = true
  respected := { nfType := "UDM", told := [(.noLongerRegistered, true)], done := true }
  broken := { nfType := "UDM", told := [(.noLongerRegistered, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextMayBeClearedAfterDeregistration.watch : Watch contextMayBeClearedAfterDeregistration where read := ausfDecided .requestsContextDeletion

/-- When the UE is also connected through another serving network, the consumer does not have a context cleared that holds the latest KAUSF of the UE. -/
abbrev latestKausfIsNotCleared : Rule (AusfDecided .requestsContextDeletion) where
  sources := [⟨"29.509", "5.2.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byAusf = false ∧ x.is .holdsLatestKausf = true ∧ x.is .connectedElsewhere = true
  demands x := x.done = false
  respected := { nfType := "UDM", told := [(.holdsLatestKausf, true), (.connectedElsewhere, true)], done := false }
  broken := { nfType := "UDM", told := [(.holdsLatestKausf, true), (.connectedElsewhere, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def latestKausfIsNotCleared.watch : Watch latestKausfIsNotCleared where read := ausfDecided .requestsContextDeletion

/-- The AUSF may authenticate with EAP-TLS in a private network, as annex B describes the stage 3, and for N5GC devices behind cable RGs in private networks or with wireline access; with EAP-TTLS when the UE accesses an SNPN with the credentials of a Credentials Holder that has an AAA server. The cases where the annex that the method needs is not supported are left to `eapMethodsNeedTheirAnnex`. -/
abbrev otherEapMethodsMayBeUsed : Rule (AusfDecided .usesEapMethod) where
  sources := [⟨"29.509", "5.2.2.2.3.3"⟩, ⟨"29.509", "5.2.2.2.3.4"⟩, ⟨"29.509", "6.1.6.3.3"⟩]
  strength := .may
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ (x.about = "EAP-TLS" ∧ (x.is .privateNetwork = true ∨ x.is .n5gcOrWireline = true) ∧ x.isNot .annexBSupported = false ∨
    x.about = "EAP-TTLS" ∧ x.is .credentialsHolderWithAaa = true ∧ x.isNot .annexUSupported = false)
  demands x := x.done = true
  respected := { nfType := "AUSF", about := "EAP-TTLS", told := [(.credentialsHolderWithAaa, true)], done := true }
  broken := { nfType := "AUSF", about := "EAP-TLS", told := [(.privateNetwork, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherEapMethodsMayBeUsed.watch : Watch otherEapMethodsMayBeUsed where read := ausfDecided .usesEapMethod

/-- The AUSF does not use EAP-TLS when annex B of 29.509 is not supported, nor EAP-TTLS when annex U of 33.501 is not supported: the values of AuthType for these methods are kept to these cases. -/
abbrev eapMethodsNeedTheirAnnex : Rule (AusfDecided .usesEapMethod) where
  sources := [⟨"29.509", "6.1.6.3.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ (x.about = "EAP-TLS" ∧ x.isNot .annexBSupported = true ∨ x.about = "EAP-TTLS" ∧ x.isNot .annexUSupported = true)
  demands x := x.done = false
  respected := { nfType := "AUSF", about := "EAP-TLS", told := [(.annexBSupported, false)], done := false }
  broken := { nfType := "AUSF", about := "EAP-TTLS", told := [(.annexUSupported, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapMethodsNeedTheirAnnex.watch : Watch eapMethodsNeedTheirAnnex where read := ausfDecided .usesEapMethod

/-! ## Protection -/

/-- For SoR protection, the AUSF takes the SoR Header as one of the inputs of SoR-MAC-IAUSF; when the request has none, it builds the SoR Header from what the request holds, encoded as 24.501 9.11.3.51 says. -/
abbrev sorHeaderIsUsed : Rule (AusfDecided .handlesSorHeader) where
  sources := [⟨"29.509", "5.3.2.2.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ (x.about = "input of the MAC" ∨ x.about = "built from the request" ∧ x.is .sorHeaderAbsent = true)
  demands x := x.done = true
  respected := { nfType := "AUSF", about := "built from the request", told := [(.sorHeaderAbsent, true)], done := true }
  broken := { nfType := "AUSF", about := "input of the MAC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorHeaderIsUsed.watch : Watch sorHeaderIsUsed where read := ausfDecided .handlesSorHeader

/-- When the counter of SoR or UPU protection tied to the KAUSF of the UE is about to wrap around, the AUSF suspends this protection for the UE until a new KAUSF is generated. -/
abbrev protectionWaitsForANewKausf : Rule (AusfDecided .protectsForUe) where
  sources := [⟨"29.509", "6.2.7.3"⟩, ⟨"29.509", "6.3.7.3"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.about ∈ ["SoR", "UPU"] ∧ x.is .counterAboutToWrap = true ∧ x.isNot .newKausf = true
  demands x := x.done = false
  respected := { nfType := "AUSF", about := "UPU", told := [(.counterAboutToWrap, true), (.newKausf, false)], done := false }
  broken := { nfType := "AUSF", about := "SoR", told := [(.counterAboutToWrap, true), (.newKausf, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectionWaitsForANewKausf.watch : Watch protectionWaitsForANewKausf where read := ausfDecided .protectsForUe

/-- A UDM that has a routing ID to update puts it into a secured packet with the services of the Nspaf, of 29.544, and conveys this packet to the AUSF. -/
abbrev routingIdGoesThroughNspaf : Rule (AusfDecided .usesNspaf) where
  sources := [⟨"29.509", "6.3.6.2.4"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.kind = .nf ∧ x.nfType = "UDM" ∧ x.is .routingIdReceived = true
  demands x := x.done = true
  respected := { nfType := "UDM", told := [(.routingIdReceived, true)], done := true }
  broken := { nfType := "UDM", told := [(.routingIdReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingIdGoesThroughNspaf.watch : Watch routingIdGoesThroughNspaf where read := ausfDecided .usesNspaf

/-- When a request for UPU protection has `upuTransparentInfo`, the AUSF ignores `upuDataList`. -/
abbrev transparentInfoReplacesTheList : Rule (AusfDecided .readsUpuDataList) where
  sources := [⟨"29.509", "6.3.6.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.byAusf = true ∧ x.is .transparentInfoPresent = true
  demands x := x.done = false
  respected := { nfType := "AUSF", told := [(.transparentInfoPresent, true)], done := false }
  broken := { nfType := "AUSF", told := [(.transparentInfoPresent, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transparentInfoReplacesTheList.watch : Watch transparentInfoReplacesTheList where read := ausfDecided .readsUpuDataList

/-- The absence of `accessTechList` in an element of a steering list means that all access technologies are equally preferred in its PLMN. -/
abbrev absentTechnologiesAreAllPreferred : Rule (AusfDecided .readsAbsence) where
  sources := [⟨"29.509", "6.2.6.2.4"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.kind = .nf ∧ x.about = "accessTechList"
  demands x := x.done = true
  respected := { nfType := "AUSF", about := "accessTechList", done := true }
  broken := { nfType := "AUSF", about := "accessTechList", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentTechnologiesAreAllPreferred.watch : Watch absentTechnologiesAreAllPreferred where read := ausfDecided .readsAbsence

/-- An answer 501 with UNSUPPORTED_PROTECTION_SCHEME to the start of an authentication is not kept in a cache. -/
abbrev unsupportedSchemeIsNotCached : Rule (AusfDecided .cachesAnswer) where
  sources := [⟨"29.509", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "501 to the start of an authentication"
  demands x := x.done = false
  respected := { nfType := "AMF", about := "501 to the start of an authentication", done := false }
  broken := { kind := .scp, about := "501 to the start of an authentication", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedSchemeIsNotCached.watch : Watch unsupportedSchemeIsNotCached where read := ausfDecided .cachesAnswer

/-! ## What the APIs leave to other clauses -/

/-- The clauses to which the three APIs send, as `followsClause` names them: structure of the URIs (29.501 4.4.1), HTTP/2 (29.500 5), standard headers (29.500 5.2.2), custom headers (29.500 5.2.3), JSON (29.500 5.4), error handling (29.500 5.2.4), protocol errors (29.500 5.2.7 and 5.2.7.2), negotiation of features (29.500 6.6), and, for the AMF, the mapping of the answers of the AUSF to 5GMM causes (29.524 4.2.2). -/
def ausfCommonClauses : List String := ["29.501 4.4.1", "29.500 5", "29.500 5.2.2", "29.500 5.2.3", "29.500 5.4", "29.500 5.2.4", "29.500 5.2.7", "29.500 5.2.7.2", "29.500 6.6"]

/-- The nodes of the APIs of the AUSF follow the clauses to which these send (`ausfCommonClauses`): the structure of URIs, HTTP/2, the standard and custom headers, JSON, the handling of errors and of protocol errors, and the negotiation of features. The AMF maps the answers of the AUSF to 5GMM causes as 29.524 4.2.2 says. -/
abbrev ausfCommonClausesAreFollowed : Rule (AusfDecided .followsClause) where
  sources := [⟨"29.509", "6.1.1"⟩, ⟨"29.509", "6.1.2.1"⟩, ⟨"29.509", "6.1.2.2.1"⟩, ⟨"29.509", "6.1.2.2.2"⟩, ⟨"29.509", "6.1.2.3.1"⟩, ⟨"29.509", "6.1.7.1"⟩, ⟨"29.509", "6.1.7.2"⟩, ⟨"29.509", "6.1.9"⟩,
    ⟨"29.509", "6.2.1"⟩, ⟨"29.509", "6.2.2.1"⟩, ⟨"29.509", "6.2.2.2.1"⟩, ⟨"29.509", "6.2.2.2.2"⟩, ⟨"29.509", "6.2.2.3.1"⟩, ⟨"29.509", "6.2.7.1"⟩, ⟨"29.509", "6.2.7.2"⟩, ⟨"29.509", "6.2.9"⟩,
    ⟨"29.509", "6.3.1"⟩, ⟨"29.509", "6.3.2.1"⟩, ⟨"29.509", "6.3.2.2.1"⟩, ⟨"29.509", "6.3.2.2.2"⟩, ⟨"29.509", "6.3.2.3.1"⟩, ⟨"29.509", "6.3.7.1"⟩, ⟨"29.509", "6.3.7.2"⟩, ⟨"29.509", "6.3.9"⟩]
  strength := .must
  actors := ["NF service consumer", "AUSF"]
  applies x := x.kind = .nf ∧ (x.about ∈ ausfCommonClauses ∨ x.about = "29.524 4.2.2" ∧ x.nfType = "AMF")
  demands x := x.done = true
  respected := { nfType := "AMF", about := "29.524 4.2.2", done := true }
  broken := { nfType := "AUSF", about := "29.500 5.2.3", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfCommonClausesAreFollowed.watch : Watch ausfCommonClausesAreFollowed where read := ausfDecided .followsClause

/-- The content types of each API, as `supportsContentType` names them: JSON and Problem Details for the three, and the 3GPP hypermedia format for UEAuthentication. -/
def ausfContentTypes : List String := ["nausf-auth application/json", "nausf-auth application/problem+json", "nausf-auth application/3gppHal+json", "nausf-sorprotection application/json",
  "nausf-sorprotection application/problem+json", "nausf-upuprotection application/json", "nausf-upuprotection application/problem+json"]

/-- The nodes of an API of the AUSF support its content types (`ausfContentTypes`): JSON and Problem Details for the three APIs, and the 3GPP hypermedia format for UEAuthentication. -/
abbrev ausfContentTypesAreSupported : Rule (AusfDecided .supportsContentType) where
  sources := [⟨"29.509", "6.1.2.2.2"⟩, ⟨"29.509", "6.2.2.2.2"⟩, ⟨"29.509", "6.3.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "AUSF"]
  applies x := x.kind = .nf ∧ x.about ∈ ausfContentTypes
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nausf-auth application/3gppHal+json", done := true }
  broken := { nfType := "AUSF", about := "nausf-upuprotection application/problem+json", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfContentTypesAreSupported.watch : Watch ausfContentTypesAreSupported where read := ausfDecided .supportsContentType

/-- If OAuth 2.0 is used, a consumer obtains an access token from the NRF, with the Access Token Request service of 29.510 5.4.2.2, before it uses an API of the AUSF. -/
abbrev ausfTokenIsObtainedFirst : Rule (AusfDecided .obtainsTokenFirst) where
  sources := [⟨"29.509", "6.1.8"⟩, ⟨"29.509", "6.2.8"⟩, ⟨"29.509", "6.3.8"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.about ∈ ["nausf-auth", "nausf-sorprotection", "nausf-upuprotection"] ∧ x.is .oauthUsed = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nausf-auth", told := [(.oauthUsed, true)], done := true }
  broken := { nfType := "UDM", about := "nausf-upuprotection", told := [(.oauthUsed, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfTokenIsObtainedFirst.watch : Watch ausfTokenIsObtainedFirst where read := ausfDecided .obtainsTokenFirst

/-- The access to an API of the AUSF may be authorized with OAuth 2.0, with the grant of client credentials, the NRF being the authorization server. -/
abbrev ausfAccessMayUseOauth : Rule (AusfDecided .usesOauth) where
  sources := [⟨"29.509", "6.1.8"⟩, ⟨"29.509", "6.2.8"⟩, ⟨"29.509", "6.3.8"⟩]
  strength := .may
  actors := ["NF service consumer", "AUSF"]
  applies x := x.kind = .nf ∧ x.about ∈ ["nausf-auth", "nausf-sorprotection", "nausf-upuprotection"]
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nausf-auth", done := true }
  broken := { nfType := "UDM", about := "nausf-sorprotection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfAccessMayUseOauth.watch : Watch ausfAccessMayUseOauth where read := ausfDecided .usesOauth

/-! ## Features -/

def ausfRedirectionFeatures : List String := ["nausf-auth ES3XX", "nausf-sorprotection ES3XX", "nausf-upuprotection ES3XX"]
def ausfTransparentFeatures : List String := ["nausf-sorprotection sorTransparentSupport", "nausf-upuprotection upuTransparentSupport"]

/-- The nodes of the three APIs support the mandatory feature ES3XX, the extended handling of redirections. -/
abbrev ausfExtendedRedirectionIsSupported : Rule (AusfDecided .supportsFeature) where
  sources := [⟨"29.509", "6.1.9"⟩, ⟨"29.509", "6.2.9"⟩, ⟨"29.509", "6.3.9"⟩]
  strength := .must
  actors := ["NF service consumer", "AUSF"]
  applies x := x.kind = .nf ∧ x.about ∈ ausfRedirectionFeatures
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nausf-auth ES3XX", done := true }
  broken := { nfType := "UDM", about := "nausf-sorprotection ES3XX", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfExtendedRedirectionIsSupported.watch : Watch ausfExtendedRedirectionIsSupported where read := ausfDecided .supportsFeature

/-- A node may support the optional features sorTransparentSupport of SoRProtection and upuTransparentSupport of UPUProtection. -/
abbrev transparentFeaturesAreOptional : Rule (AusfDecided .supportsFeature) where
  sources := [⟨"29.509", "6.2.9"⟩, ⟨"29.509", "6.3.9"⟩]
  strength := .may
  actors := ["NF service consumer", "AUSF"]
  applies x := x.kind = .nf ∧ x.about ∈ ausfTransparentFeatures
  demands x := x.done = true
  respected := { nfType := "AUSF", about := "nausf-upuprotection upuTransparentSupport", done := true }
  broken := { nfType := "AUSF", about := "nausf-sorprotection sorTransparentSupport", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transparentFeaturesAreOptional.watch : Watch transparentFeaturesAreOptional where read := ausfDecided .supportsFeature

/-- What a feature consists of is for this node: for ES3XX, the consumer; for sorTransparentSupport and upuTransparentSupport, the AUSF, which registers the feature in the NRF when it supports receiving the transparent containers. -/
def ausfFeatureConcerns (x : AusfDecided .actsOnFeature) : Bool := if x.about ∈ ausfRedirectionFeatures then !x.byAusf else x.about ∈ ausfTransparentFeatures && x.byAusf

/-- A node that supports a feature carries it out (`ausfFeatureConcerns`). A consumer, ES3XX: it handles 307 and 308 for every operation of the service. The AUSF, sorTransparentSupport or upuTransparentSupport: it registers in the NRF that it supports receiving the information of SoR or of UPU as transparent containers, instead of single attributes. -/
abbrev ausfFeatureIsCarriedOut : Rule (AusfDecided .actsOnFeature) where
  sources := [⟨"29.509", "6.1.9"⟩, ⟨"29.509", "6.2.9"⟩, ⟨"29.509", "6.3.9"⟩]
  strength := .must
  actors := ["NF service consumer", "AUSF"]
  applies x := x.kind = .nf ∧ ausfFeatureConcerns x = true ∧ x.is .featureSupported = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nausf-auth ES3XX", told := [(.featureSupported, true)], done := true }
  broken := { nfType := "AUSF", about := "nausf-upuprotection upuTransparentSupport", told := [(.featureSupported, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfFeatureIsCarriedOut.watch : Watch ausfFeatureIsCarriedOut where read := ausfDecided .actsOnFeature

/-- A consumer that does not support ES3XX handles redirections as in Release 15 only, not with the extended handling. -/
abbrev ausfOldRedirectionWithoutTheFeature : Rule (AusfDecided .actsOnFeature) where
  sources := [⟨"29.509", "6.1.9"⟩, ⟨"29.509", "6.2.9"⟩, ⟨"29.509", "6.3.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byAusf = false ∧ x.about ∈ ausfRedirectionFeatures ∧ x.isNot .featureSupported = true
  demands x := x.done = false
  respected := { nfType := "UDM", about := "nausf-upuprotection ES3XX", told := [(.featureSupported, false)], done := false }
  broken := { nfType := "AMF", about := "nausf-auth ES3XX", told := [(.featureSupported, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfOldRedirectionWithoutTheFeature.watch : Watch ausfOldRedirectionWithoutTheFeature where read := ausfDecided .actsOnFeature

end FiveG.Ausf
