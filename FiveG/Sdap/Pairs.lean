import FiveG.Sdap.Subjects

/-! Pairs of SDAP rules that no known situation brings together: they never meet (`Apart`), or here is a situation where both are respected (`Agree`). -/
namespace FiveG.Sdap

theorem dcTellsData_or_downlinkPdu : Apart dcTellsData downlinkPdu := ⟨fun x h k => by simp_all⟩
theorem dcTellsData_or_plainPdu : Apart dcTellsData plainPdu := ⟨fun x h k => by simp_all⟩
theorem defaultHasUplinkHeader_or_mbsUsesMrbs : Apart defaultHasUplinkHeader mbsUsesMrbs := ⟨fun x h k => by simp_all⟩
theorem defaultHasUplinkHeader_or_noHeaderForMrb : Apart defaultHasUplinkHeader noHeaderForMrb := ⟨fun x h k => by simp_all⟩
theorem defaultHasUplinkHeader_or_noHeaderInGroupcast : Apart defaultHasUplinkHeader noHeaderInGroupcast := ⟨fun x h k => by simp_all⟩
def defaultHasUplinkHeader_with_mayShareBearer : Agree defaultHasUplinkHeader mayShareBearer := ⟨{ scope := .pduSession, atUe := true, bearers := [{ id := 1, mrb := false, sendHeader := true, receiveHeader := true }, { id := 2, mrb := true, sendHeader := false, receiveHeader := false }], default := some 1, rules := [{ flow := 5, bearer := 1 }, { flow := 6, bearer := 1 }] }, by decide +kernel⟩
theorem deliversFromDownlink_or_deliversFromMrb : Apart deliversFromDownlink deliversFromMrb := ⟨fun x h k => by simp_all⟩
theorem deliversFromDownlink_or_deliversFromSidelink : Apart deliversFromDownlink deliversFromSidelink := ⟨fun x h k => by simp_all⟩
theorem deliversFromDownlink_or_deliversFromUplink : Apart deliversFromDownlink deliversFromUplink := ⟨fun x h k => by simp_all⟩
theorem deliversFromDownlink_or_deliversOnlyData : Apart deliversFromDownlink deliversOnlyData := ⟨fun x h k => by simp_all⟩
theorem deliversFromDownlink_or_deliversPlain : Apart deliversFromDownlink deliversPlain := ⟨fun x h k => by simp_all⟩
theorem deliversFromDownlink_or_deliversPlainSidelink : Apart deliversFromDownlink deliversPlainSidelink := ⟨fun x h k => by simp_all⟩
theorem deliversFromDownlink_or_ignoresReservedBit : Apart deliversFromDownlink ignoresReservedBit := ⟨fun x h k => by simp_all⟩
theorem deliversFromMrb_or_deliversFromSidelink : Apart deliversFromMrb deliversFromSidelink := ⟨fun x h k => by simp_all⟩
theorem deliversFromMrb_or_deliversFromUplink : Apart deliversFromMrb deliversFromUplink := ⟨fun x h k => by simp_all⟩
theorem deliversFromMrb_or_deliversOnlyData : Apart deliversFromMrb deliversOnlyData := ⟨fun x h k => by simp_all⟩
theorem deliversFromMrb_or_deliversPlain : Apart deliversFromMrb deliversPlain := ⟨fun x h k => by simp_all⟩
theorem deliversFromMrb_or_ignoresReservedBit : Apart deliversFromMrb ignoresReservedBit := ⟨fun x h k => by simp_all⟩
def deliversFromMrb_with_deliversPlainSidelink : Agree deliversFromMrb deliversPlainSidelink := ⟨{ format := some (.plain), sidelink := true, mrb := true, pdu := [1, 2], delivered := [[1, 2]] }, by decide +kernel⟩
theorem deliversFromSidelink_or_deliversFromUplink : Apart deliversFromSidelink deliversFromUplink := ⟨fun x h k => by simp_all⟩
theorem deliversFromSidelink_or_deliversOnlyData : Apart deliversFromSidelink deliversOnlyData := ⟨fun x h k => by simp_all⟩
theorem deliversFromSidelink_or_deliversPlain : Apart deliversFromSidelink deliversPlain := ⟨fun x h k => by simp_all⟩
theorem deliversFromSidelink_or_deliversPlainSidelink : Apart deliversFromSidelink deliversPlainSidelink := ⟨fun x h k => by simp_all⟩
def deliversFromSidelink_with_ignoresReservedBit : Agree deliversFromSidelink ignoresReservedBit := ⟨{ format := some (.sidelink), sidelink := true, mrb := false, pdu := [199, 4], delivered := [[4]] }, by decide +kernel⟩
theorem deliversFromUplink_or_deliversOnlyData : Apart deliversFromUplink deliversOnlyData := ⟨fun x h k => by simp_all⟩
theorem deliversFromUplink_or_deliversPlain : Apart deliversFromUplink deliversPlain := ⟨fun x h k => by simp_all⟩
theorem deliversFromUplink_or_deliversPlainSidelink : Apart deliversFromUplink deliversPlainSidelink := ⟨fun x h k => by simp_all⟩
theorem deliversOnlyData_or_deliversPlain : Apart deliversOnlyData deliversPlain := ⟨fun x h k => by simp_all⟩
theorem deliversOnlyData_or_deliversPlainSidelink : Apart deliversOnlyData deliversPlainSidelink := ⟨fun x h k => by simp_all⟩
theorem deliversOnlyData_or_ignoresReservedBit : Apart deliversOnlyData ignoresReservedBit := ⟨fun x h k => by simp_all⟩
theorem deliversPlainSidelink_or_ignoresReservedBit : Apart deliversPlainSidelink ignoresReservedBit := ⟨fun x h k => by simp_all⟩
theorem deliversPlain_or_deliversPlainSidelink : Apart deliversPlain deliversPlainSidelink := ⟨fun x h k => by simp_all⟩
theorem deliversPlain_or_ignoresReservedBit : Apart deliversPlain ignoresReservedBit := ⟨fun x h k => by simp_all⟩
theorem downlinkPdu_or_plainPdu : Apart downlinkPdu plainPdu := ⟨fun x h k => by simp_all⟩
theorem downlinkPdu_or_pqfiIsTheFlow : Apart downlinkPdu pqfiIsTheFlow := ⟨fun x h k => by simp_all⟩
theorem downlinkPdu_or_reservedBitIsZero : Apart downlinkPdu reservedBitIsZero := ⟨fun x h k => by simp_all⟩
theorem downlinkPdu_or_sidelinkPdu : Apart downlinkPdu sidelinkPdu := ⟨fun x h k => by simp_all⟩
theorem downlinkPdu_or_uplinkPdu : Apart downlinkPdu uplinkPdu := ⟨fun x h k => by simp_all⟩
theorem drbReleaseRemovesRules_or_noReflectionFromMrb : Apart drbReleaseRemovesRules noReflectionFromMrb := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem drbReleaseRemovesRules_or_noReflectionInSidelink : Apart drbReleaseRemovesRules noReflectionInSidelink := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem drbReleaseRemovesRules_or_noReflectionWithoutHeader : Apart drbReleaseRemovesRules noReflectionWithoutHeader := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem drbReleaseRemovesRules_or_rdiZeroChangesNoRule : Apart drbReleaseRemovesRules rdiZeroChangesNoRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem drbReleaseRemovesRules_or_removesSidelinkRule : Apart drbReleaseRemovesRules removesSidelinkRule := ⟨fun x h k => by simp_all⟩
theorem drbReleaseRemovesRules_or_removesUplinkRule : Apart drbReleaseRemovesRules removesUplinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem drbReleaseRemovesRules_or_rulesStayOtherwise : Apart drbReleaseRemovesRules rulesStayOtherwise := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem drbReleaseRemovesRules_or_slDrbReleaseRemovesRules : Apart drbReleaseRemovesRules slDrbReleaseRemovesRules := ⟨fun x h k => by simp_all⟩
theorem drbReleaseRemovesRules_or_storesReflectedRule : Apart drbReleaseRemovesRules storesReflectedRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem drbReleaseRemovesRules_or_storesSidelinkRule : Apart drbReleaseRemovesRules storesSidelinkRule := ⟨fun x h k => by simp_all⟩
theorem drbReleaseRemovesRules_or_storesUplinkRule : Apart drbReleaseRemovesRules storesUplinkRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem establishesSdapOnlyThen_or_keepsSdapOtherwise : Apart establishesSdapOnlyThen keepsSdapOtherwise := ⟨fun x h k => by simp_all⟩
theorem establishesSdapOnlyThen_or_releasesSdap : Apart establishesSdapOnlyThen releasesSdap := ⟨fun x h k => by simp_all⟩
theorem establishesSdap_or_establishesSdapOnlyThen : Apart establishesSdap establishesSdapOnlyThen := ⟨fun x h k => by simp_all⟩
theorem establishesSdap_or_releasesSdap : Apart establishesSdap releasesSdap := ⟨fun x h k => by simp_all⟩
def establishesSdap_with_keepsSdapOtherwise : Agree establishesSdap keepsSdapOtherwise := ⟨{ sidelink := false, before := true, asked := true, released := false, after_ := true }, by decide +kernel⟩
theorem informsNasOfRqi_or_informsNasOnlyThen : Apart informsNasOfRqi informsNasOnlyThen := ⟨fun x h k => by simp_all⟩
theorem informsNasOfThatFlow_or_informsNasOnlyThen : Apart informsNasOfThatFlow informsNasOnlyThen := ⟨fun x h k => by simp_all⟩
theorem keepsSdapOtherwise_or_releasesSdap : Apart keepsSdapOtherwise releasesSdap := ⟨fun x h k => by simp_all⟩
theorem markerOnlyThen_or_markerReflectionOnDefault : Apart markerOnlyThen markerReflectionOnDefault := ⟨fun x h k => by simp_all [MarkerDue.expected]⟩
theorem markerOnlyThen_or_markerReflectionOnOldBearer : Apart markerOnlyThen markerReflectionOnOldBearer := ⟨fun x h k => by grind [MarkerDue.expected]⟩
theorem markerOnlyThen_or_markerSidelinkRuleOnDefault : Apart markerOnlyThen markerSidelinkRuleOnDefault := ⟨fun x h k => by simp_all [MarkerDue.expected]⟩
theorem markerOnlyThen_or_markerSidelinkRuleOnOldBearer : Apart markerOnlyThen markerSidelinkRuleOnOldBearer := ⟨fun x h k => by grind [MarkerDue.expected]⟩
theorem markerOnlyThen_or_markerUplinkRuleOnDefault : Apart markerOnlyThen markerUplinkRuleOnDefault := ⟨fun x h k => by simp_all [MarkerDue.expected]⟩
theorem markerOnlyThen_or_markerUplinkRuleOnOldBearer : Apart markerOnlyThen markerUplinkRuleOnOldBearer := ⟨fun x h k => by grind [MarkerDue.expected]⟩
theorem markerReflectionOnDefault_or_markerReflectionOnOldBearer : Apart markerReflectionOnDefault markerReflectionOnOldBearer := ⟨fun x h k => by simp_all⟩
theorem markerReflectionOnDefault_or_markerSidelinkRuleOnDefault : Apart markerReflectionOnDefault markerSidelinkRuleOnDefault := ⟨fun x h k => by simp_all⟩
theorem markerReflectionOnDefault_or_markerSidelinkRuleOnOldBearer : Apart markerReflectionOnDefault markerSidelinkRuleOnOldBearer := ⟨fun x h k => by simp_all⟩
theorem markerReflectionOnDefault_or_markerUplinkRuleOnDefault : Apart markerReflectionOnDefault markerUplinkRuleOnDefault := ⟨fun x h k => by simp_all⟩
theorem markerReflectionOnDefault_or_markerUplinkRuleOnOldBearer : Apart markerReflectionOnDefault markerUplinkRuleOnOldBearer := ⟨fun x h k => by simp_all⟩
theorem markerReflectionOnOldBearer_or_markerSidelinkRuleOnDefault : Apart markerReflectionOnOldBearer markerSidelinkRuleOnDefault := ⟨fun x h k => by simp_all⟩
theorem markerReflectionOnOldBearer_or_markerSidelinkRuleOnOldBearer : Apart markerReflectionOnOldBearer markerSidelinkRuleOnOldBearer := ⟨fun x h k => by simp_all⟩
theorem markerReflectionOnOldBearer_or_markerUplinkRuleOnDefault : Apart markerReflectionOnOldBearer markerUplinkRuleOnDefault := ⟨fun x h k => by simp_all⟩
theorem markerReflectionOnOldBearer_or_markerUplinkRuleOnOldBearer : Apart markerReflectionOnOldBearer markerUplinkRuleOnOldBearer := ⟨fun x h k => by simp_all⟩
theorem markerSidelinkRuleOnDefault_or_markerSidelinkRuleOnOldBearer : Apart markerSidelinkRuleOnDefault markerSidelinkRuleOnOldBearer := ⟨fun x h k => by simp_all⟩
theorem markerSidelinkRuleOnDefault_or_markerUplinkRuleOnDefault : Apart markerSidelinkRuleOnDefault markerUplinkRuleOnDefault := ⟨fun x h k => by simp_all⟩
theorem markerSidelinkRuleOnDefault_or_markerUplinkRuleOnOldBearer : Apart markerSidelinkRuleOnDefault markerUplinkRuleOnOldBearer := ⟨fun x h k => by simp_all⟩
theorem markerSidelinkRuleOnOldBearer_or_markerUplinkRuleOnDefault : Apart markerSidelinkRuleOnOldBearer markerUplinkRuleOnDefault := ⟨fun x h k => by simp_all⟩
theorem markerSidelinkRuleOnOldBearer_or_markerUplinkRuleOnOldBearer : Apart markerSidelinkRuleOnOldBearer markerUplinkRuleOnOldBearer := ⟨fun x h k => by simp_all⟩
theorem markerUplinkRuleOnDefault_or_markerUplinkRuleOnOldBearer : Apart markerUplinkRuleOnDefault markerUplinkRuleOnOldBearer := ⟨fun x h k => by simp_all⟩
def mayShareBearer_with_mbsUsesMrbs : Agree mayShareBearer mbsUsesMrbs := ⟨{ scope := .mbsSession, atUe := true, bearers := [{ id := 1, mrb := true, sendHeader := false, receiveHeader := false }], default := some 1, rules := [{ flow := 5, bearer := 1 }, { flow := 6, bearer := 1 }] }, by decide +kernel⟩
def mayShareBearer_with_noHeaderForMrb : Agree mayShareBearer noHeaderForMrb := ⟨{ scope := .mbsSession, atUe := true, bearers := [{ id := 1, mrb := true, sendHeader := false, receiveHeader := false }], default := some 1, rules := [{ flow := 5, bearer := 1 }, { flow := 6, bearer := 1 }] }, by decide +kernel⟩
def mayShareBearer_with_noHeaderInGroupcast : Agree mayShareBearer noHeaderInGroupcast := ⟨{ scope := .sidelinkGroupcast, atUe := true, bearers := [{ id := 1, mrb := true, sendHeader := false, receiveHeader := false }], default := some 1, rules := [{ flow := 5, bearer := 1 }, { flow := 6, bearer := 1 }] }, by decide +kernel⟩
theorem mbsUsesMrbs_or_noHeaderInGroupcast : Apart mbsUsesMrbs noHeaderInGroupcast := ⟨fun x h k => by simp_all⟩
theorem mbsUsesMrbs_or_oneBearerPerFlow : Apart mbsUsesMrbs oneBearerPerFlow := ⟨fun x h k => by simp_all⟩
theorem mbsUsesMrbs_or_othersUseNoMrb : Apart mbsUsesMrbs othersUseNoMrb := ⟨fun x h k => by simp_all⟩
theorem noHeaderForMrb_or_noHeaderInGroupcast : Apart noHeaderForMrb noHeaderInGroupcast := ⟨fun x h k => by simp_all⟩
theorem noHeaderForMrb_or_oneBearerPerFlow : Apart noHeaderForMrb oneBearerPerFlow := ⟨fun x h k => by simp_all⟩
theorem noHeaderForMrb_or_othersUseNoMrb : Apart noHeaderForMrb othersUseNoMrb := ⟨fun x h k => by simp_all⟩
theorem noReflectionFromMrb_or_noReflectionInSidelink : Apart noReflectionFromMrb noReflectionInSidelink := ⟨fun x h k => by simp_all⟩
theorem noReflectionFromMrb_or_noReflectionWithoutHeader : Apart noReflectionFromMrb noReflectionWithoutHeader := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionFromMrb_or_rdiZeroChangesNoRule : Apart noReflectionFromMrb rdiZeroChangesNoRule := ⟨fun x h k => by simp_all⟩
theorem noReflectionFromMrb_or_removesSidelinkRule : Apart noReflectionFromMrb removesSidelinkRule := ⟨fun x h k => by simp_all⟩
theorem noReflectionFromMrb_or_removesUplinkRule : Apart noReflectionFromMrb removesUplinkRule := ⟨fun x h k => by simp_all⟩
theorem noReflectionFromMrb_or_rulesStayOtherwise : Apart noReflectionFromMrb rulesStayOtherwise := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionFromMrb_or_slDrbReleaseRemovesRules : Apart noReflectionFromMrb slDrbReleaseRemovesRules := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionFromMrb_or_storesReflectedRule : Apart noReflectionFromMrb storesReflectedRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionFromMrb_or_storesSidelinkRule : Apart noReflectionFromMrb storesSidelinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionFromMrb_or_storesUplinkRule : Apart noReflectionFromMrb storesUplinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionInSidelink_or_noReflectionWithoutHeader : Apart noReflectionInSidelink noReflectionWithoutHeader := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionInSidelink_or_rdiZeroChangesNoRule : Apart noReflectionInSidelink rdiZeroChangesNoRule := ⟨fun x h k => by simp_all⟩
theorem noReflectionInSidelink_or_removesSidelinkRule : Apart noReflectionInSidelink removesSidelinkRule := ⟨fun x h k => by simp_all⟩
theorem noReflectionInSidelink_or_removesUplinkRule : Apart noReflectionInSidelink removesUplinkRule := ⟨fun x h k => by simp_all⟩
theorem noReflectionInSidelink_or_rulesStayOtherwise : Apart noReflectionInSidelink rulesStayOtherwise := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionInSidelink_or_slDrbReleaseRemovesRules : Apart noReflectionInSidelink slDrbReleaseRemovesRules := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionInSidelink_or_storesReflectedRule : Apart noReflectionInSidelink storesReflectedRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionInSidelink_or_storesSidelinkRule : Apart noReflectionInSidelink storesSidelinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionInSidelink_or_storesUplinkRule : Apart noReflectionInSidelink storesUplinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionWithoutHeader_or_rdiZeroChangesNoRule : Apart noReflectionWithoutHeader rdiZeroChangesNoRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionWithoutHeader_or_removesSidelinkRule : Apart noReflectionWithoutHeader removesSidelinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionWithoutHeader_or_removesUplinkRule : Apart noReflectionWithoutHeader removesUplinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionWithoutHeader_or_rulesStayOtherwise : Apart noReflectionWithoutHeader rulesStayOtherwise := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionWithoutHeader_or_slDrbReleaseRemovesRules : Apart noReflectionWithoutHeader slDrbReleaseRemovesRules := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionWithoutHeader_or_storesReflectedRule : Apart noReflectionWithoutHeader storesReflectedRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionWithoutHeader_or_storesSidelinkRule : Apart noReflectionWithoutHeader storesSidelinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem noReflectionWithoutHeader_or_storesUplinkRule : Apart noReflectionWithoutHeader storesUplinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem oneSdapPerDestination_or_oneSdapPerSession : Apart oneSdapPerDestination oneSdapPerSession := ⟨fun x h k => by simp_all⟩
theorem plainPdu_or_pqfiIsTheFlow : Apart plainPdu pqfiIsTheFlow := ⟨fun x h k => by simp_all⟩
theorem plainPdu_or_qfiIsTheFlow : Apart plainPdu qfiIsTheFlow := ⟨fun x h k => by simp_all⟩
theorem plainPdu_or_reservedBitIsZero : Apart plainPdu reservedBitIsZero := ⟨fun x h k => by simp_all⟩
theorem plainPdu_or_sidelinkPdu : Apart plainPdu sidelinkPdu := ⟨fun x h k => by simp_all⟩
theorem plainPdu_or_uplinkPdu : Apart plainPdu uplinkPdu := ⟨fun x h k => by simp_all⟩
theorem pqfiIsTheFlow_or_qfiIsTheFlow : Apart pqfiIsTheFlow qfiIsTheFlow := ⟨fun x h k => by simp_all⟩
theorem pqfiIsTheFlow_or_uplinkPdu : Apart pqfiIsTheFlow uplinkPdu := ⟨fun x h k => by simp_all⟩
theorem qfiIsTheFlow_or_sidelinkPdu : Apart qfiIsTheFlow sidelinkPdu := ⟨fun x h k => by simp_all⟩
theorem rdiZeroChangesNoRule_or_removesSidelinkRule : Apart rdiZeroChangesNoRule removesSidelinkRule := ⟨fun x h k => by simp_all⟩
theorem rdiZeroChangesNoRule_or_removesUplinkRule : Apart rdiZeroChangesNoRule removesUplinkRule := ⟨fun x h k => by simp_all⟩
theorem rdiZeroChangesNoRule_or_rulesStayOtherwise : Apart rdiZeroChangesNoRule rulesStayOtherwise := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem rdiZeroChangesNoRule_or_slDrbReleaseRemovesRules : Apart rdiZeroChangesNoRule slDrbReleaseRemovesRules := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem rdiZeroChangesNoRule_or_storesReflectedRule : Apart rdiZeroChangesNoRule storesReflectedRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem rdiZeroChangesNoRule_or_storesSidelinkRule : Apart rdiZeroChangesNoRule storesSidelinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem rdiZeroChangesNoRule_or_storesUplinkRule : Apart rdiZeroChangesNoRule storesUplinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem removesSidelinkRule_or_removesUplinkRule : Apart removesSidelinkRule removesUplinkRule := ⟨fun x h k => by simp_all⟩
theorem removesSidelinkRule_or_rulesStayOtherwise : Apart removesSidelinkRule rulesStayOtherwise := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem removesSidelinkRule_or_slDrbReleaseRemovesRules : Apart removesSidelinkRule slDrbReleaseRemovesRules := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem removesSidelinkRule_or_storesReflectedRule : Apart removesSidelinkRule storesReflectedRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem removesSidelinkRule_or_storesSidelinkRule : Apart removesSidelinkRule storesSidelinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem removesSidelinkRule_or_storesUplinkRule : Apart removesSidelinkRule storesUplinkRule := ⟨fun x h k => by simp_all⟩
theorem removesUplinkRule_or_rulesStayOtherwise : Apart removesUplinkRule rulesStayOtherwise := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem removesUplinkRule_or_slDrbReleaseRemovesRules : Apart removesUplinkRule slDrbReleaseRemovesRules := ⟨fun x h k => by simp_all⟩
theorem removesUplinkRule_or_storesReflectedRule : Apart removesUplinkRule storesReflectedRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem removesUplinkRule_or_storesSidelinkRule : Apart removesUplinkRule storesSidelinkRule := ⟨fun x h k => by simp_all⟩
theorem removesUplinkRule_or_storesUplinkRule : Apart removesUplinkRule storesUplinkRule := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem ruledGoesToItsDrb_or_ruledGoesToItsSlDrb : Apart ruledGoesToItsDrb ruledGoesToItsSlDrb := ⟨fun x h k => by simp_all⟩
theorem ruledGoesToItsDrb_or_unruledGoesToDefaultDrb : Apart ruledGoesToItsDrb unruledGoesToDefaultDrb := ⟨fun x h k => by simp_all⟩
theorem ruledGoesToItsDrb_or_unruledGoesToDefaultSlDrb : Apart ruledGoesToItsDrb unruledGoesToDefaultSlDrb := ⟨fun x h k => by simp_all⟩
theorem ruledGoesToItsSlDrb_or_unruledGoesToDefaultDrb : Apart ruledGoesToItsSlDrb unruledGoesToDefaultDrb := ⟨fun x h k => by simp_all⟩
theorem ruledGoesToItsSlDrb_or_unruledGoesToDefaultSlDrb : Apart ruledGoesToItsSlDrb unruledGoesToDefaultSlDrb := ⟨fun x h k => by simp_all⟩
theorem rulesStayOtherwise_or_slDrbReleaseRemovesRules : Apart rulesStayOtherwise slDrbReleaseRemovesRules := ⟨fun x h k => by simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem rulesStayOtherwise_or_storesReflectedRule : Apart rulesStayOtherwise storesReflectedRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem rulesStayOtherwise_or_storesSidelinkRule : Apart rulesStayOtherwise storesSidelinkRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem rulesStayOtherwise_or_storesUplinkRule : Apart rulesStayOtherwise storesUplinkRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem sidelinkPdu_or_uplinkPdu : Apart sidelinkPdu uplinkPdu := ⟨fun x h k => by simp_all⟩
theorem slDrbReleaseRemovesRules_or_storesReflectedRule : Apart slDrbReleaseRemovesRules storesReflectedRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem slDrbReleaseRemovesRules_or_storesSidelinkRule : Apart slDrbReleaseRemovesRules storesSidelinkRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem slDrbReleaseRemovesRules_or_storesUplinkRule : Apart slDrbReleaseRemovesRules storesUplinkRule := ⟨fun x h k => by simp_all⟩
theorem storesReflectedRule_or_storesSidelinkRule : Apart storesReflectedRule storesSidelinkRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem storesReflectedRule_or_storesUplinkRule : Apart storesReflectedRule storesUplinkRule := ⟨fun x h k => by cases c0 : x.cause <;> simp_all [RuleCause.takesAway, RuleCause.configures, RuleCause.reflects]⟩
theorem storesSidelinkRule_or_storesUplinkRule : Apart storesSidelinkRule storesUplinkRule := ⟨fun x h k => by simp_all⟩
theorem unruledGoesToDefaultDrb_or_unruledGoesToDefaultSlDrb : Apart unruledGoesToDefaultDrb unruledGoesToDefaultSlDrb := ⟨fun x h k => by simp_all⟩

end FiveG.Sdap
