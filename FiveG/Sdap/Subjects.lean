import FiveG.Sdap.Mapping

/-! The subjects of SDAP (37.324), each with a course of events where all its rules are at work. -/
namespace FiveG.Sdap

/-- A DRB with SDAP header in both directions, and one without. -/
def headed (id : Nat) : SdapBearer := { id := id, sendHeader := true, receiveHeader := true }
def bare (id : Nat) : SdapBearer := { id := id }

/-- A PDU session with a default DRB and a DRB without SDAP header: SDUs of flows with and without rule; RRC configures, changes and releases rules, and releases a DRB. -/
def uplinkScenario : List Event :=
  story 1 "UE session 5" [.configured { bearers := [headed 1, bare 2, headed 3], default := some 1, rules := [⟨6, 2⟩, ⟨7, 2⟩] }, .exists_ true, .serves 1 1, .amongEntities 2,
    .sduFromAbove 9 [1, 2], .submits 1 (ulPdu 9 [1, 2]), .sduFromAbove 6 [3], .submits 2 [3],
    .ruleConfigured 9 3, .submits 1 (endMarker 9), .keepsRule 9 (some 3), .keepsRule 6 (some 2), .exists_ true, .sduFromAbove 9 [4], .submits 3 (ulPdu 9 [4]),
    .ruleConfigured 9 2, .submits 3 (endMarker 9), .keepsRule 9 (some 2), .ruleConfigured 9 3, .keepsRule 9 (some 3), .ruleConfigured 9 3, .ruleReleased 9, .keepsRule 9 none, .sduFromAbove 9 [5], .submits 1 (ulPdu 9 [5]),
    .ruleConfigured 9 3, .submits 1 (endMarker 9), .bearerReleased 3, .keepsRule 9 none, .keepsRule 6 (some 2), .bearerAdded (headed 3), .defaultIs (some 3), .sduFromAbove 9 [5], .submits 3 (ulPdu 9 [5]),
    .releaseAsked, .exists_ false, .ruleReleased 9, .exists_ false]

def uplinkSubject : Subject where
  title := "SDAP: uplink"
  members := [⟨storesUplinkRule.watch⟩, ⟨removesUplinkRule.watch⟩, ⟨drbReleaseRemovesRules.watch⟩, ⟨rulesStayOtherwise.watch⟩, ⟨markerUplinkRuleOnDefault.watch⟩, ⟨markerUplinkRuleOnOldBearer.watch⟩,
    ⟨markerOnlyThen.watch⟩, ⟨markerIsOneOctet.watch⟩, ⟨markerReservedBitIsZero.watch⟩, ⟨establishesSdap.watch⟩, ⟨establishesSdapOnlyThen.watch⟩, ⟨releasesSdap.watch⟩,
    ⟨keepsSdapOtherwise.watch⟩, ⟨oneSdapPerSession.watch⟩, ⟨mayHaveSeveralSdap.watch⟩, ⟨oneBearerPerFlow.watch⟩, ⟨mayShareBearer.watch⟩, ⟨othersUseNoMrb.watch⟩, ⟨defaultHasUplinkHeader.watch⟩,
    ⟨submitsEachSdu.watch⟩, ⟨unruledGoesToDefaultDrb.watch⟩, ⟨ruledGoesToItsDrb.watch⟩, ⟨plainPdu.watch⟩, ⟨uplinkPdu.watch⟩, ⟨dcTellsData.watch⟩,
    ⟨reservedBitIsZero.watch⟩, ⟨qfiIsTheFlow.watch⟩, ⟨dataOnlyForSdus.watch⟩]
  scenario := uplinkScenario
  together := Or.inr (by decide +kernel)

/-- DL PDUs with each value of RDI and RQI, from a DRB with SDAP header and from one without; the same bearers seen from the network. -/
def downlinkScenario : List Event :=
  story 1 "UE session 5" [.configured { bearers := [headed 1, bare 2, headed 3], default := some 1 }, .receives 3 (dlPdu false true 9 [1]), .informsNas 9 true, .keepsRule 9 none, .delivers [1], .receives 3 (dlPdu true false 9 [2]), .submits 1 (endMarker 9), .keepsRule 9 (some 3), .informsNas 9 false, .delivers [2],
    .sduFromAbove 9 [3], .submits 3 (ulPdu 9 [3]), .receives 1 (dlPdu true false 9 [4]), .submits 3 (endMarker 9), .keepsRule 9 (some 1), .keepsRule 8 none, .delivers [4], .receives 1 (dlPdu true false 9 [4]), .delivers [4], .receives 2 [5, 6], .keepsRule 9 (some 1), .delivers [5, 6]]
  ++ story 101 "gNB session 5" [.configured { atUe := false, bearers := [headed 1, bare 2], default := some 1 }, .sduFromAbove 9 [1], .submits 1 (dlPdu true false 9 [1]), .receives 1 (ulPdu 9 [2]), .delivers [2], .receives 1 (0xc9 :: [2]), .delivers [2], .receives 1 (endMarker 9), .receives 2 [3], .delivers [3]]

def downlinkSubject : Subject where
  title := "SDAP: downlink and reflective mapping"
  members := [⟨storesReflectedRule.watch⟩, ⟨rdiZeroChangesNoRule.watch⟩, ⟨noReflectionWithoutHeader.watch⟩, ⟨rulesStayOtherwise.watch⟩, ⟨markerReflectionOnDefault.watch⟩, ⟨markerReflectionOnOldBearer.watch⟩, ⟨markerOnlyThen.watch⟩,
    ⟨markerIsOneOctet.watch⟩, ⟨markerReservedBitIsZero.watch⟩, ⟨oneBearerPerFlow.watch⟩, ⟨othersUseNoMrb.watch⟩, ⟨defaultHasUplinkHeader.watch⟩, ⟨submitsEachSdu.watch⟩,
    ⟨ruledGoesToItsDrb.watch⟩, ⟨downlinkPdu.watch⟩, ⟨uplinkPdu.watch⟩, ⟨dcTellsData.watch⟩, ⟨reservedBitIsZero.watch⟩, ⟨qfiIsTheFlow.watch⟩,
    ⟨dataOnlyForSdus.watch⟩, ⟨deliversPlain.watch⟩, ⟨deliversFromDownlink.watch⟩, ⟨deliversFromUplink.watch⟩, ⟨ignoresReservedBit.watch⟩, ⟨deliversOnlyData.watch⟩,
    ⟨informsNasOfRqi.watch⟩, ⟨informsNasOnlyThen.watch⟩, ⟨informsNasOfThatFlow.watch⟩]
  scenario := downlinkScenario
  together := Or.inr (by decide +kernel)

/-- An MBS session with an MRB, on both sides. -/
def mbsScenario : List Event :=
  story 1 "UE MBS session" [.configured { scope := .mbsSession, bearers := [{ id := 1, mrb := true }] }, .serves 1 1, .receives 1 [1, 2], .delivers [1, 2], .keepsRule 1 none]
  ++ story 101 "gNB MBS session" [.configured { scope := .mbsSession, atUe := false, bearers := [{ id := 1, mrb := true }], rules := [⟨3, 1⟩, ⟨4, 1⟩] }, .sduFromAbove 3 [1, 2], .submits 1 [1, 2]]

def mbsSubject : Subject where
  title := "SDAP: MBS sessions"
  members := [⟨noReflectionFromMrb.watch⟩, ⟨oneSdapPerSession.watch⟩, ⟨mayShareBearer.watch⟩, ⟨mbsUsesMrbs.watch⟩, ⟨noHeaderForMrb.watch⟩, ⟨submitsEachSdu.watch⟩,
    ⟨plainPdu.watch⟩, ⟨deliversFromMrb.watch⟩]
  scenario := mbsScenario
  together := Or.inr (by decide +kernel)

/-- Unicast with a default SL-DRB: rules are configured, changed and released; then groupcast, without SDAP header. -/
def sidelinkScenario : List Event :=
  story 1 "UE unicast" [.configured { scope := .sidelinkUnicast, bearers := [headed 1, headed 2, bare 3], default := some 1, rules := [⟨5, 3⟩] }, .exists_ true, .serves 1 1, .sduFromAbove 9 [1], .submits 1 (ulPdu 9 [1]), .ruleConfigured 9 2, .submits 1 (endMarker 9), .keepsRule 9 (some 2),
    .sduFromAbove 9 [2], .submits 2 (ulPdu 9 [2]), .ruleConfigured 9 3, .submits 2 (endMarker 9), .keepsRule 9 (some 3), .sduFromAbove 9 [3], .submits 3 [3], .ruleConfigured 9 2, .ruleReleased 9, .keepsRule 9 none, .keepsRule 5 (some 3),
    .receives 1 (ulPdu 7 [4]), .delivers [4], .keepsRule 7 none, .receives 1 (0xc7 :: [4]), .delivers [4], .receives 1 (endMarker 7), .receives 3 [5], .delivers [5], .bearerReleased 3, .keepsRule 5 none, .releaseAsked, .exists_ false]
  ++ story 101 "UE groupcast" [.configured { scope := .sidelinkGroupcast, bearers := [bare 1, bare 2], default := some 1 }, .ruleConfigured 9 2, .keepsRule 9 (some 2), .sduFromAbove 9 [1], .submits 2 [1]]

def sidelinkSubject : Subject where
  title := "SDAP: sidelink"
  members := [⟨noReflectionInSidelink.watch⟩, ⟨storesSidelinkRule.watch⟩, ⟨removesSidelinkRule.watch⟩, ⟨slDrbReleaseRemovesRules.watch⟩, ⟨rulesStayOtherwise.watch⟩, ⟨markerSidelinkRuleOnDefault.watch⟩,
    ⟨markerSidelinkRuleOnOldBearer.watch⟩, ⟨markerOnlyThen.watch⟩, ⟨markerIsOneOctet.watch⟩, ⟨markerReservedBitIsZero.watch⟩, ⟨establishesSdap.watch⟩, ⟨releasesSdap.watch⟩,
    ⟨oneSdapPerDestination.watch⟩, ⟨oneBearerPerFlow.watch⟩, ⟨mayShareBearer.watch⟩, ⟨othersUseNoMrb.watch⟩, ⟨noHeaderInGroupcast.watch⟩, ⟨submitsEachSdu.watch⟩,
    ⟨unruledGoesToDefaultSlDrb.watch⟩, ⟨ruledGoesToItsSlDrb.watch⟩, ⟨plainPdu.watch⟩, ⟨sidelinkPdu.watch⟩, ⟨dcTellsData.watch⟩, ⟨reservedBitIsZero.watch⟩,
    ⟨pqfiIsTheFlow.watch⟩, ⟨dataOnlyForSdus.watch⟩, ⟨deliversPlainSidelink.watch⟩, ⟨deliversFromSidelink.watch⟩, ⟨ignoresReservedBit.watch⟩, ⟨deliversOnlyData.watch⟩]
  scenario := sidelinkScenario
  together := Or.inr (by decide +kernel)

-- a PDU with RQI 1 of which NAS learns nothing, and a header configured for the MRB of a PDU session
example : informsNasOfRqi.watch.judge (story 1 "e" [.configured { bearers := [headed 1], default := some 1 }, .receives 1 (dlPdu false true 9 [1]), .delivers [1]]) = [(2, false)] := by decide +kernel
example : noHeaderForMrb.watch.judge (story 1 "e" [.configured { bearers := [headed 1, { id := 2, mrb := true, receiveHeader := true }] }]) = [(1, false)] := by decide +kernel

end FiveG.Sdap
