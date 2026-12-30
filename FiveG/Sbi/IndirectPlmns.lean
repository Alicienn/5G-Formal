import FiveG.Sbi.IndirectAuthorization

/-! Indirect communication between PLMNs (29.500 6.10.12). -/
namespace FiveG.Sbi

/-! ## Between the SCPs and SEPPs of two PLMNs -/

/-- A request that the SCP of the source PLMN sends to its SEPP. -/
def scpToSepp (x : SbiSent) : Bool := x.throughScp && x.from_ .scp && x.nextIs .sepp && x.holds .betweenPlmns && !x.holds .inTargetPlmn
/-- A request that the SEPP of the target PLMN received from the peer SEPP and sends into its PLMN. -/
def intoThePlmn (x : SbiSent) : Bool := x.isRequest && x.from_ .sepp && x.holds .receivedFromPeerSepp && x.next.isSome
/-- The request received has the address of the target. -/
def hadTarget (x : SbiSent) : Bool := (x.receivedHeader "3gpp-sbi-target-apiroot").isSome || x.holds .addressOfTargetGiven
def hadScpRoot (x : SbiSent) : Bool := (x.receivedHeader "3gpp-sbi-scp-apiroot").isSome
def hadFactors (x : SbiSent) : Bool := x.carried.any fun l => l.any fun h => isDiscovery h.1 || h.1 == "3gpp-sbi-routing-binding"
def rootedAtHop (x : SbiSent) : Bool := (x.knows "apiRoot of the next hop").all fun r => isRootedAt x r

def farScp : String := "https://scp1.5gc.mnc001.mcc999.3gppnetwork.org"
def crossing (sender next : SbiNode) (authority : String) (headers received : List (String × String)) (facts : List SbiFact) : SbiSent := routed sender next authority nssai headers (.holds .betweenPlmns true :: facts) (some received)
def seppHop (headers received : List (String × String)) (facts : List SbiFact := []) : SbiSent := crossing aSepp farSepp "sepp.5gc.mnc001.mcc999.3gppnetwork.org" headers received ([.known "target network" "999-01", .known "apiRoot of the next hop" "https://sepp.5gc.mnc001.mcc999.3gppnetwork.org"] ++ facts)
def arriving (next : SbiNode) (authority : String) (headers received : List (String × String)) (facts : List SbiFact := []) : SbiSent := crossing aSepp next authority headers received (.holds .receivedFromPeerSepp true :: facts)

/-! ## Rules on messages -/

/-- If the address of an SCP in the target domain is available, the SCP of the source PLMN gives its apiRoot in 3gpp-Sbi-Scp-apiRoot in the request that it forwards to the SEPP, whether a target NF instance has been selected or not. -/
abbrev targetScpIsGivenToTheSepp : Rule (About "SCP of the target PLMN") where
  sources := [⟨"29.500", "6.10.12.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := scpToSepp x.sent = true ∧ x.known "apiRoot of the SCP in the target PLMN" ≠ []
  demands x := x.sent.header "3gpp-sbi-scp-apiroot" ∈ (x.known "apiRoot of the SCP in the target PLMN").map some
  respected := { sent := crossing anScp aSepp "sepp1.example.com" [("3gpp-sbi-scp-apiroot", farScp)] [] [.known "apiRoot of the SCP in the target PLMN" farScp] }
  broken := { sent := crossing anScp aSepp "sepp1.example.com" [] [] [.known "apiRoot of the SCP in the target PLMN" farScp] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetScpIsGivenToTheSepp.watch : Watch targetScpIsGivenToTheSepp where read := about "SCP of the target PLMN"

/-- If the source PLMN has selected no target NF instance, the request that its SCP sends to the SEPP has no 3gpp-Sbi-Target-apiRoot, and the request URI has the apiRoot of the SEPP. -/
abbrev unselectedTargetIsNotGiven : Rule (About "request to the SEPP without target") where
  sources := [⟨"29.500", "6.10.12.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := scpToSepp x.sent = true ∧ x.isNot .targetSelected = true
  demands x := x.sent.hasHeader "3gpp-sbi-target-apiroot" = false ∧ rootedAtHop x.sent = true
  respected := { sent := crossing anScp aSepp "sepp1.example.com" [] [] [.holds .targetSelected false, .known "apiRoot of the next hop" "https://sepp1.example.com"] }
  broken := { sent := crossing anScp aSepp "udm1.example.com" [] [] [.holds .targetSelected false, .known "apiRoot of the next hop" "https://sepp1.example.com"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unselectedTargetIsNotGiven.watch : Watch unselectedTargetIsNotGiven where read := about "request to the SEPP without target"

/-- If a request has no address of the target NF instance, neither in 3gpp-Sbi-Target-apiRoot nor in a telescopic FQDN, the SEPP of the client sends it, with PRINS inside the protected message or with TLS, with the apiRoot of the other SEPP in its URI, without 3gpp-Sbi-Target-apiRoot, and with 3gpp-Sbi-Scp-apiRoot if it had received it. -/
abbrev unaddressedRequestBetweenSepps : Rule (About "request between SEPPs without target") where
  sources := [⟨"29.500", "6.10.12.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := betweenSepps x = true ∧ x.sent.relayed = true ∧ x.isNot .addressOfTargetGiven = true ∧ (x.is .prinsBetweenSepps = true ∨ x.is .tlsBetweenSepps = true)
  demands x := rootedAtHop x.sent = true ∧ x.sent.hasHeader "3gpp-sbi-target-apiroot" = false ∧ x.sent.header "3gpp-sbi-scp-apiroot" = x.sent.receivedHeader "3gpp-sbi-scp-apiroot"
  respected := { sent := seppHop [("3gpp-sbi-scp-apiroot", farScp)] [("3gpp-sbi-scp-apiroot", farScp)] [.holds .addressOfTargetGiven false, .holds .tlsBetweenSepps true] }
  broken := { sent := seppHop [] [("3gpp-sbi-scp-apiroot", farScp)] [.holds .addressOfTargetGiven false, .holds .prinsBetweenSepps true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unaddressedRequestBetweenSepps.watch : Watch unaddressedRequestBetweenSepps where read := about "request between SEPPs without target"

/-- A request with 3gpp-Sbi-Scp-apiRoot is sent by the SEPP of the target PLMN to the SCP that this header indicates, or to another SCP if it is not reachable. The SEPP removes the header, sets the apiRoot of the request URI to that of the SCP, and forwards 3gpp-Sbi-Target-apiRoot if it received it. -/
abbrev indicatedScpReceivesTheRequest : Rule (About "request for the indicated SCP") where
  sources := [⟨"29.500", "6.10.12.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := intoThePlmn x.sent = true ∧ hadScpRoot x.sent = true
  demands x := x.sent.nextIs .scp = true ∧ x.sent.hasHeader "3gpp-sbi-scp-apiroot" = false ∧ x.sent.header "3gpp-sbi-target-apiroot" = x.sent.receivedHeader "3gpp-sbi-target-apiroot" ∧ rootedAtHop x.sent = true ∧ (¬ x.is .scpNotReachable = true → ∀ r ∈ x.sent.receivedHeader "3gpp-sbi-scp-apiroot", isRootedAt x.sent r = true)
  respected := { sent := arriving anScp "scp1.5gc.mnc001.mcc999.3gppnetwork.org" [("3gpp-sbi-target-apiroot", farRoot)] [("3gpp-sbi-scp-apiroot", farScp), ("3gpp-sbi-target-apiroot", farRoot)] }
  broken := { sent := arriving anScp "scp1.example.com" [] [("3gpp-sbi-scp-apiroot", farScp)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatedScpReceivesTheRequest.watch : Watch indicatedScpReceivesTheRequest where read := about "request for the indicated SCP"

/-- A request with neither 3gpp-Sbi-Scp-apiRoot nor the apiRoot of the target is sent by the SEPP of the target PLMN to an SCP of its domain, with the apiRoot of this SCP in its URI, and without 3gpp-Sbi-Target-apiRoot. -/
abbrev unaddressedRequestGoesToAnScp : Rule (About "request without target or SCP") where
  sources := [⟨"29.500", "6.10.12.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := intoThePlmn x.sent = true ∧ hadScpRoot x.sent = false ∧ x.isNot .addressOfTargetGiven = true
  demands x := x.sent.nextIs .scp = true ∧ rootedAtHop x.sent = true ∧ x.sent.hasHeader "3gpp-sbi-target-apiroot" = false
  respected := { sent := arriving anScp "scp1.example.com" udmFactors udmFactors [.holds .addressOfTargetGiven false, .known "apiRoot of the next hop" "https://scp1.example.com"] }
  broken := { sent := arriving aUdm "udm1.example.com" udmFactors udmFactors [.holds .addressOfTargetGiven false] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unaddressedRequestGoesToAnScp.watch : Watch unaddressedRequestGoesToAnScp where read := about "request without target or SCP"

/-- A request without 3gpp-Sbi-Scp-apiRoot that has the apiRoot of the target and a discovery header or 3gpp-Sbi-Routing-Binding is sent by the SEPP of the target PLMN to an SCP of its domain, so that this can reselect the target. -/
abbrev reselectableRequestGoesToAnScp : Rule (About "addressed request at the SEPP") where
  sources := [⟨"29.500", "6.10.12.3.4"⟩]
  strength := .should
  actors := ["SEPP"]
  applies x := intoThePlmn x.sent = true ∧ hadScpRoot x.sent = false ∧ hadTarget x.sent = true ∧ hadFactors x.sent = true
  demands x := x.sent.nextIs .scp = true
  respected := { sent := arriving anScp "scp1.example.com" (("3gpp-sbi-target-apiroot", farRoot) :: udmFactors) (("3gpp-sbi-target-apiroot", farRoot) :: udmFactors) }
  broken := { sent := arriving aUdm "udm1.example.com" udmFactors (("3gpp-sbi-target-apiroot", farRoot) :: udmFactors) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectableRequestGoesToAnScp.watch : Watch reselectableRequestGoesToAnScp where read := about "addressed request at the SEPP"

/-- The SEPP may also send to an SCP a request that has the apiRoot of the target, but neither 3gpp-Sbi-Scp-apiRoot nor a discovery header nor 3gpp-Sbi-Routing-Binding. -/
abbrev addressedRequestMayGoToAnScp : Rule (About "addressed request at the SEPP") where
  sources := [⟨"29.500", "6.10.12.3.4"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := intoThePlmn x.sent = true ∧ hadScpRoot x.sent = false ∧ hadTarget x.sent = true ∧ hadFactors x.sent = false
  demands x := x.sent.nextIs .scp = true
  respected := { sent := arriving anScp "scp1.example.com" [("3gpp-sbi-target-apiroot", farRoot)] [("3gpp-sbi-target-apiroot", farRoot)] }
  broken := { sent := arriving aUdm "udm1.example.com" [] [("3gpp-sbi-target-apiroot", farRoot)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressedRequestMayGoToAnScp.watch : Watch addressedRequestMayGoToAnScp where read := about "addressed request at the SEPP"

/-- When the SEPP of the target PLMN sends such a request to an SCP, the request URI has the apiRoot of the SCP, and 3gpp-Sbi-Target-apiRoot gives that of the target. -/
abbrev targetGoesWithTheRequest : Rule (About "addressed request that goes to an SCP") where
  sources := [⟨"29.500", "6.10.12.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := intoThePlmn x.sent = true ∧ hadScpRoot x.sent = false ∧ hadTarget x.sent = true ∧ x.sent.nextIs .scp = true
  demands x := rootedAtHop x.sent = true ∧ x.sent.hasHeader "3gpp-sbi-target-apiroot" = true ∧ ∀ r ∈ x.sent.receivedHeader "3gpp-sbi-target-apiroot", x.sent.header "3gpp-sbi-target-apiroot" = some r
  respected := { sent := arriving anScp "scp1.example.com" [("3gpp-sbi-target-apiroot", farRoot)] [("3gpp-sbi-target-apiroot", farRoot)] [.known "apiRoot of the next hop" "https://scp1.example.com"] }
  broken := { sent := arriving anScp "scp1.example.com" [] [("3gpp-sbi-target-apiroot", farRoot)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetGoesWithTheRequest.watch : Watch targetGoesWithTheRequest where read := about "addressed request that goes to an SCP"

/-- With delegated discovery, the SCP of the source PLMN forwards towards the target PLMN the Authorization, 3gpp-Sbi-Access-Scope and 3gpp-Sbi-Other-Access-Scopes headers that it received. -/
abbrev authorizationCrossesTheScp : Rule (About "authorization between PLMNs") where
  sources := [⟨"29.500", "6.10.12.4.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := leavesThePlmn x.sent = true ∧ x.kind = .scp ∧ delegated x.sent = true ∧ x.sent.isServiceRequest = true ∧ ∃ h ∈ ["authorization", "3gpp-sbi-access-scope", "3gpp-sbi-other-access-scopes"], (x.sent.receivedHeader h).isSome = true
  demands x := ∀ h ∈ ["authorization", "3gpp-sbi-access-scope", "3gpp-sbi-other-access-scopes"], (x.sent.receivedHeader h).isSome = true → x.sent.header h = x.sent.receivedHeader h
  respected := { sent := crossing anScp aSepp "sepp1.example.com" [("3gpp-sbi-access-scope", "nudm-sdm")] [("3gpp-sbi-access-scope", "nudm-sdm")] [.communication .delegated] }
  broken := { sent := crossing anScp aSepp "sepp1.example.com" [] [("3gpp-sbi-access-scope", "nudm-sdm")] [.communication .delegated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizationCrossesTheScp.watch : Watch authorizationCrossesTheScp where read := about "authorization between PLMNs"

/-! ## Decisions -/

/-- Between PLMNs without delegated discovery, if the source PLMN selected an NF (service) instance, an SCP in the target PLMN may reselect the target within the same NF (service) set. -/
abbrev targetScpMayReselectInTheSet : Rule (Decided .reselectsWithinTheSet) where
  sources := [⟨"29.500", "6.10.12.2.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .betweenPlmns = true ∧ x.is .inTargetPlmn = true ∧ x.isNot .delegatedDiscovery = true ∧ x.is .targetSelected = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.betweenPlmns, true), (.inTargetPlmn, true), (.delegatedDiscovery, false), (.targetSelected, true)], done := true }
  broken := { kind := .scp, circumstances := [(.betweenPlmns, true), (.inTargetPlmn, true), (.delegatedDiscovery, false), (.targetSelected, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetScpMayReselectInTheSet.watch : Watch targetScpMayReselectInTheSet where read := decided .reselectsWithinTheSet

/-- The requirements of 6.10.5 apply to indirect communication without delegated discovery between PLMNs. -/
abbrev selectionRulesApplyAcrossPlmns : Rule (Decided .followsSelectionWithoutDelegation) where
  sources := [⟨"29.500", "6.10.12.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .betweenPlmns = true ∧ x.isNot .delegatedDiscovery = true
  demands x := x.done = true
  respected := { circumstances := [(.betweenPlmns, true), (.delegatedDiscovery, false)], done := true }
  broken := { circumstances := [(.betweenPlmns, true), (.delegatedDiscovery, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionRulesApplyAcrossPlmns.watch : Watch selectionRulesApplyAcrossPlmns where read := decided .followsSelectionWithoutDelegation

/-- The requirements of 6.10.11.2 apply to indirect communication with delegated discovery between PLMNs. -/
abbrev authorizationRulesApplyAcrossPlmns : Rule (Decided .followsAuthorizationWithDelegation) where
  sources := [⟨"29.500", "6.10.12.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .betweenPlmns = true ∧ x.is .delegatedDiscovery = true
  demands x := x.done = true
  respected := { circumstances := [(.betweenPlmns, true), (.delegatedDiscovery, true)], done := true }
  broken := { circumstances := [(.betweenPlmns, true), (.delegatedDiscovery, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizationRulesApplyAcrossPlmns.watch : Watch authorizationRulesApplyAcrossPlmns where read := decided .followsAuthorizationWithDelegation

/-- Within the source PLMN, a request to another PLMN is routed between the NF and the SCP as 6.10.2 and 6.10.2A say. -/
abbrev sourcePlmnRoutesAsUsual : Rule (Decided .routesAsWithAnScp) where
  sources := [⟨"29.500", "6.10.12.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .betweenPlmns = true ∧ x.isNot .inTargetPlmn = true
  demands x := x.done = true
  respected := { circumstances := [(.betweenPlmns, true), (.inTargetPlmn, false)], done := true }
  broken := { circumstances := [(.betweenPlmns, true), (.inTargetPlmn, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourcePlmnRoutesAsUsual.watch : Watch sourcePlmnRoutesAsUsual where read := decided .routesAsWithAnScp

/-- A request without selected target is routed as from an SCP to a next hop SCP: from the SCP of the source PLMN to its SEPP, which has the role of the next hop SCP; and from the SEPP of the target PLMN, if 3gpp-Sbi-Scp-apiRoot is not there either, to an SCP of its domain, the SEPP having the role of the SCP. -/
abbrev relaysActAsScpAndNextScp : Rule (Decided .routesAsBetweenScps) where
  sources := [⟨"29.500", "6.10.12.3.2"⟩, ⟨"29.500", "6.10.12.3.4"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := x.kind = .scp ∧ x.is .betweenPlmns = true ∧ x.isNot .inTargetPlmn = true ∧ x.isNot .targetSelected = true ∨ x.kind = .sepp ∧ x.is .receivedFromPeerSepp = true ∧ x.isNot .scpApiRootReceived = true ∧ x.isNot .addressOfTargetGiven = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.receivedFromPeerSepp, true), (.scpApiRootReceived, false), (.addressOfTargetGiven, false)], done := true }
  broken := { kind := .sepp, circumstances := [(.receivedFromPeerSepp, true), (.scpApiRootReceived, false), (.addressOfTargetGiven, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysActAsScpAndNextScp.watch : Watch relaysActAsScpAndNextScp where read := decided .routesAsBetweenScps

/-- If the source PLMN has already chosen the target NF instance, its SCP sends the request on to its SEPP following the routing across PLMNs of 6.1.4.3. -/
abbrev selectedTargetGoesAsAcrossPlmns : Rule (Decided .routesAsAcrossPlmns) where
  sources := [⟨"29.500", "6.10.12.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .betweenPlmns = true ∧ x.isNot .inTargetPlmn = true ∧ x.is .targetSelected = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.betweenPlmns, true), (.inTargetPlmn, false), (.targetSelected, true)], done := true }
  broken := { kind := .scp, circumstances := [(.betweenPlmns, true), (.inTargetPlmn, false), (.targetSelected, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedTargetGoesAsAcrossPlmns.watch : Watch selectedTargetGoesAsAcrossPlmns where read := decided .routesAsAcrossPlmns

/-- If the source PLMN has selected no target NF instance, its SCP determines the SEPP with the PLMN ID or SNPN ID in 3gpp-Sbi-Discovery-target-plmn-list or 3gpp-Sbi-Discovery-target-snpn. -/
abbrev seppFitsTheTargetNetwork : Rule (Decided .choosesSeppByTargetNetwork) where
  sources := [⟨"29.500", "6.10.12.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .betweenPlmns = true ∧ x.isNot .inTargetPlmn = true ∧ x.isNot .targetSelected = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.betweenPlmns, true), (.inTargetPlmn, false), (.targetSelected, false)], done := true }
  broken := { kind := .scp, circumstances := [(.betweenPlmns, true), (.inTargetPlmn, false), (.targetSelected, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppFitsTheTargetNetwork.watch : Watch seppFitsTheTargetNetwork where read := decided .choosesSeppByTargetNetwork

/-- If the SCP that 3gpp-Sbi-Scp-apiRoot indicates is not reachable, the SEPP of the target PLMN selects another SCP of the target domain. -/
abbrev otherScpIsTaken : Rule (Decided .selectsAlternativeScp) where
  sources := [⟨"29.500", "6.10.12.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .receivedFromPeerSepp = true ∧ x.is .scpApiRootReceived = true ∧ x.is .scpNotReachable = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.receivedFromPeerSepp, true), (.scpApiRootReceived, true), (.scpNotReachable, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.receivedFromPeerSepp, true), (.scpApiRootReceived, true), (.scpNotReachable, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherScpIsTaken.watch : Watch otherScpIsTaken where read := decided .selectsAlternativeScp

/-- The SCP in the target domain routes the request to the target NF instance as 6.1 says if it sends it directly, and as 6.10.2 says through another SCP. -/
abbrev lastHopIsRoutedAsUsual : Rule (Decided .routesToTargetAsUsual) where
  sources := [⟨"29.500", "6.10.12.3.4"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .betweenPlmns = true ∧ x.is .inTargetPlmn = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.betweenPlmns, true), (.inTargetPlmn, true)], done := true }
  broken := { kind := .scp, circumstances := [(.betweenPlmns, true), (.inTargetPlmn, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastHopIsRoutedAsUsual.watch : Watch lastHopIsRoutedAsUsual where read := decided .routesToTargetAsUsual

end FiveG.Sbi
