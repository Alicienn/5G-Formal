import FiveG.SmPolicy.Procedures

/-! What the PCF provisions when it updates the policies of a session, and what the SMF does with it: revalidation, session AMBR and default QoS, application detection, 3GPP PS Data Off, emergency sessions, IMS restoration, AF sessions with required QoS, and time sensitive communication (29.512 4.2.3.4 to 4.2.3.24, 4.2.3.28).
Where a clause leaves the content of a policy to 4.2.6, its rule says only that the policy comes as that clause says. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## Revalidation -/

/-- During the life of a session, the PCF may give a revalidation time in `revalidationTime` with the trigger RE_TIMEOUT in `policyCtrlReqTriggers`, if it has not done so yet, to have the SMF ask again for PCC rules. -/
abbrev revalidationMayBeAskedForLater : Rule (CommonValue "revalidation may be asked for later") where
  sources := [⟨"29.512", "4.2.3.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && holdsIn x [inNotice, "the PCF wants the SMF to ask again for PCC rules", notSo (provisioned "RE_TIMEOUT")]
  demands x := standsAt x.value (["revalidationTime"], "") && standsAt x.value (["policyCtrlReqTriggers"], "RE_TIMEOUT")
  respected := { type := "SmPolicyDecision", value := readJson "{\"revalidationTime\":\"2024-01-01T00:00:00Z\",\"policyCtrlReqTriggers\":[\"RE_TIMEOUT\"]}", told := [(inNotice, true), ("the PCF wants the SMF to ask again for PCC rules", true), (provisioned "RE_TIMEOUT", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inNotice, true), ("the PCF wants the SMF to ask again for PCC rules", true), (provisioned "RE_TIMEOUT", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revalidationMayBeAskedForLater.watch : Watch revalidationMayBeAskedForLater where read := valuesInMessages policyBook "revalidation may be asked for later"

/-- What a value may have, and when. -/
def revalidationTimeMayChangeTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inNotice, (provisioned "RE_TIMEOUT"), "the PCF wants another revalidation time"], [(["revalidationTime"], "")]⟩]
example : contentsExist revalidationTimeMayChangeTable = true := by decide +kernel

/-- The PCF may give a new revalidation time in `revalidationTime`. (`revalidationTimeMayChangeTable`) -/
abbrev revalidationTimeMayChange : Rule (CommonValue "revalidation time may change") where
  sources := [⟨"29.512", "4.2.3.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn revalidationTimeMayChangeTable x).isEmpty
  demands x := hasContents revalidationTimeMayChangeTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"revalidationTime\":\"2024-01-01T00:00:00Z\"}", told := [(inNotice, true), (provisioned "RE_TIMEOUT", true), ("the PCF wants another revalidation time", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inNotice, true), (provisioned "RE_TIMEOUT", true), ("the PCF wants another revalidation time", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revalidationTimeMayChange.watch : Watch revalidationTimeMayChange where read := valuesInMessages policyBook "revalidation time may change"

/-- What the PCF may do, and when. -/
def revalidationMayBeDisabledTable : List CommonDuty := [
  ⟨"removes the trigger RE_TIMEOUT", [[(provisioned "RE_TIMEOUT")]]⟩]
/-- The PCF may disable the revalidation: it removes the trigger RE_TIMEOUT that it provisioned before. (`revalidationMayBeDisabledTable`) -/
abbrev revalidationMayBeDisabled : Rule (PolicyDeed "revalidation may be disabled") where
  sources := [⟨"29.512", "4.2.3.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled revalidationMayBeDisabledTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes the trigger RE_TIMEOUT", told := [(provisioned "RE_TIMEOUT", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the trigger RE_TIMEOUT", told := [(provisioned "RE_TIMEOUT", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def revalidationMayBeDisabled.watch : Watch revalidationMayBeDisabled where read := policyDeeds "revalidation may be disabled"

/-- What the SMF does, and when. -/
def smfKeepsTheRevalidationTimerTable : List CommonDuty := [
  ⟨"stores the revalidation time", [["the SMF received a revalidation time"]]⟩, ⟨"starts the timer based on the revalidation time", [["the SMF received a revalidation time"]]⟩,
  ⟨"asks the PCF for PCC rules before the revalidation time", [["the SMF received a revalidation time", (provisioned "RE_TIMEOUT")]]⟩,
  ⟨"stops the revalidation timer", [["the PCF removed the trigger RE_TIMEOUT"]]⟩]
/-- The SMF stores the revalidation time that it receives, starts a timer from it, and asks the PCF for PCC rules before this time. When the trigger RE_TIMEOUT is removed, it stops the timer. (`smfKeepsTheRevalidationTimerTable`) -/
abbrev smfKeepsTheRevalidationTimer : Rule (PolicyDeed "smf keeps the revalidation timer") where
  sources := [⟨"29.512", "4.2.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfKeepsTheRevalidationTimerTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "stores the revalidation time", told := [("the SMF received a revalidation time", true)], done := true }
  broken := { nfType := "SMF", deed := "stops the revalidation timer", told := [("the PCF removed the trigger RE_TIMEOUT", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfKeepsTheRevalidationTimer.watch : Watch smfKeepsTheRevalidationTimer where read := policyDeeds "smf keeps the revalidation timer"

/-! ## Session AMBR and default QoS -/

/-- What the PCF may do, and when. -/
def pcfMayModifyAmbrAndQosTable : List CommonDuty := [
  ⟨"modifies the authorized session AMBR and provisions it as 29.512 4.2.3.2 says", [[]]⟩, ⟨"modifies the authorized default QoS and provisions it as 29.512 4.2.3.2 says", [[]]⟩]
/-- During the life of a session, the PCF may modify the authorized session AMBR and the authorized default QoS, and give them to the SMF with the procedure of 4.2.3.2. (`pcfMayModifyAmbrAndQosTable`) -/
abbrev pcfMayModifyAmbrAndQos : Rule (PolicyDeed "pcf may modify ambr and qos") where
  sources := [⟨"29.512", "4.2.3.5"⟩, ⟨"29.512", "4.2.3.6"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcfMayModifyAmbrAndQosTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "modifies the authorized session AMBR and provisions it as 29.512 4.2.3.2 says", done := true }
  broken := { nfType := "PCF", deed := "modifies the authorized default QoS and provisions it as 29.512 4.2.3.2 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayModifyAmbrAndQos.watch : Watch pcfMayModifyAmbrAndQos where read := policyDeeds "pcf may modify ambr and qos"

/-- What the PCF does, and when. -/
def modificationDuties : List CommonDuty := [
  ⟨"keeps the authorized session AMBR within that of the VPLMN", [[(feature "VPLMN-QoS-Control"), "the VPLMN has limits for the session AMBR", "the PCF authorizes another session AMBR"]]⟩,
  ⟨"authorizes a 5QI and an ARP that the VPLMN supports", [[(feature "VPLMN-QoS-Control"), "the VPLMN has limits for the default QoS", "the PCF authorizes another default QoS"]]⟩,
  ⟨"authorizes an MBR and a GBR that the VPLMN supports", [[(feature "VPLMN-QoS-Control"), "the VPLMN has limits for the default QoS", "the PCF authorizes another default QoS", "an MBR and a GBR apply to the default QoS"]]⟩,
  ⟨"authorizes a 5QI priority level that the VPLMN supports", [[(feature "VPLMN-QoS-Control"), "the VPLMN has limits for the default QoS", "the PCF authorizes another default QoS", (feature "VPLMN-5QIPrioLevel"), "the required 5QI priority level is not the standardized one"]]⟩,
  ⟨"provisions the authorized session AMBR as 29.512 4.2.6.3.1 and 4.2.6.3.2 say", [["the PCF authorizes another session AMBR"]]⟩,
  ⟨"provisions the authorized default QoS as 29.512 4.2.6.3.1 and 4.2.6.3.2 say", [["the PCF authorizes another default QoS"]]⟩]
/-- With VPLMN-QoS-Control and limits of the VPLMN, the PCF keeps the authorized session AMBR within the one that the VPLMN supports; the authorized default QoS has a 5QI, an ARP and, where they apply, an MBR and a GBR that the VPLMN supports, and with VPLMN-5QIPrioLevel a 5QI priority level that it supports when the required one is not the standardized one. The PCF gives the new values as 4.2.6.3.1 and 4.2.6.3.2 say. (`modificationDuties`) -/
abbrev modifiedAmbrAndQosFitTheVplmn : Rule (PolicyDeed "modified ambr and qos fit the vplmn") where
  sources := [⟨"29.512", "4.2.3.5"⟩, ⟨"29.512", "4.2.3.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled modificationDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "keeps the authorized session AMBR within that of the VPLMN", told := [(feature "VPLMN-QoS-Control", true), ("the VPLMN has limits for the session AMBR", true), ("the PCF authorizes another session AMBR", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the authorized default QoS as 29.512 4.2.6.3.1 and 4.2.6.3.2 say", told := [("the PCF authorizes another default QoS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifiedAmbrAndQosFitTheVplmn.watch : Watch modifiedAmbrAndQosFitTheVplmn where read := policyDeeds "modified ambr and qos fit the vplmn"

/-- What the SMF does, and when. -/
def splitSessionsEnforceTheAmbrTable : List CommonDuty := [
  ⟨"provisions the policies of the session AMBR for uplink and downlink to the uplink classifier or the branching point", [["the PCF gave the authorized session AMBR", "the PDU session has an uplink classifier or is multi-homed"]]⟩,
  ⟨"provisions the policies of the session AMBR for downlink to all the PDU session anchors as 29.244 5.4.4 says", [["the PCF gave the authorized session AMBR", "the PDU session has an uplink classifier or is multi-homed"]]⟩]
/-- For a PDU session with an uplink classifier or with multi-homing, the SMF gives the policies for the session AMBR of both directions to the classifier or branching point, and those for the downlink also to every PDU session anchor, as 29.244 5.4.4 says. (`splitSessionsEnforceTheAmbrTable`) -/
abbrev splitSessionsEnforceTheAmbr : Rule (PolicyDeed "split sessions enforce the ambr") where
  sources := [⟨"29.512", "4.2.3.5"⟩, ⟨"29.512", "4.2.4.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled splitSessionsEnforceTheAmbrTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "provisions the policies of the session AMBR for uplink and downlink to the uplink classifier or the branching point", told := [("the PCF gave the authorized session AMBR", true), ("the PDU session has an uplink classifier or is multi-homed", true)], done := true }
  broken := { nfType := "SMF", deed := "provisions the policies of the session AMBR for downlink to all the PDU session anchors as 29.244 5.4.4 says", told := [("the PCF gave the authorized session AMBR", true), ("the PDU session has an uplink classifier or is multi-homed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def splitSessionsEnforceTheAmbr.watch : Watch splitSessionsEnforceTheAmbr where read := policyDeeds "split sessions enforce the ambr"

/-! ## Application detection -/

/-- What the PCF may do, and when. -/
def detectionRulesMayComeLaterTable : List CommonDuty := [
  ⟨"provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", [[(feature "ADC"), "the subscription of the user asks for application detection and control", "the PCF determined that application detection is required, or received a subscription to the start and stop of applications"]]⟩]
/-- With ADC, when the subscription has application detection and control and the PCF finds that it is needed, or received a subscription to the start and stop of applications, the PCF may give PCC rules for it in a notification, as 4.2.6.2.11 says. (`detectionRulesMayComeLaterTable`) -/
abbrev detectionRulesMayComeLater : Rule (PolicyDeed "detection rules may come later") where
  sources := [⟨"29.512", "4.2.3.7"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled detectionRulesMayComeLaterTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", told := [(feature "ADC", true), ("the subscription of the user asks for application detection and control", true), ("the PCF determined that application detection is required, or received a subscription to the start and stop of applications", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", told := [(feature "ADC", true), ("the subscription of the user asks for application detection and control", true), ("the PCF determined that application detection is required, or received a subscription to the start and stop of applications", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectionRulesMayComeLater.watch : Watch detectionRulesMayComeLater where read := policyDeeds "detection rules may come later"

/-- What the PCF does not do, and when. -/
def detectionRulesWaitForTheirReasonTable : List CommonDuty := [
  ⟨"provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", [[(notSo (feature "ADC"))], [(notSo "the subscription of the user asks for application detection and control")], [(notSo "the PCF determined that application detection is required, or received a subscription to the start and stop of applications")]]⟩]
/-- The PCF gives no PCC rules for application detection and control without ADC, nor when the subscription does not have it, nor when nothing requires the detection. (`detectionRulesWaitForTheirReasonTable`) -/
abbrev detectionRulesWaitForTheirReason : Rule (PolicyDeed "detection rules wait for their reason") where
  sources := [⟨"29.512", "4.2.3.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled detectionRulesWaitForTheirReasonTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", told := [(feature "ADC", false)], done := false }
  broken := { nfType := "PCF", deed := "provisions PCC rules for application detection and control as 29.512 4.2.6.2.11 says", told := [("the PCF determined that application detection is required, or received a subscription to the start and stop of applications", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detectionRulesWaitForTheirReason.watch : Watch detectionRulesWaitForTheirReason where read := policyDeeds "detection rules wait for their reason"

/-- What the PCF does not do, and when. -/
def mutingOfAnApplicationStaysTable : List CommonDuty := [
  ⟨"mutes the start and stop notifications of an application", [["the PCC rule was provisioned with the notifications not muted"]]⟩,
  ⟨"unmutes the start and stop notifications of an application", [["the PCC rule was provisioned with the notifications muted"]]⟩]
/-- During the life of the session, the PCF does not change whether the notifications on the start and stop of an application are muted for a PCC rule. (`mutingOfAnApplicationStaysTable`) -/
abbrev mutingOfAnApplicationStays : Rule (PolicyDeed "muting of an application stays") where
  sources := [⟨"29.512", "4.2.3.7"⟩, ⟨"29.512", "4.2.4.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled mutingOfAnApplicationStaysTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "mutes the start and stop notifications of an application", told := [("the PCC rule was provisioned with the notifications not muted", true)], done := false }
  broken := { nfType := "PCF", deed := "unmutes the start and stop notifications of an application", told := [("the PCC rule was provisioned with the notifications muted", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mutingOfAnApplicationStays.watch : Watch mutingOfAnApplicationStays where read := policyDeeds "muting of an application stays"

/-- What the SMF does, and when. -/
def smfActsOnDetectionRulesTable : List CommonDuty := [
  ⟨"instructs the UPF as 29.244 says to detect the traffic of the application", [["the PCF gave a PCC rule for application detection and control"]]⟩,
  ⟨"rejects the modification of the PCC rule as 29.512 4.2.6.2.11 says", [["the PCF changed whether the notifications of a PCC rule for application detection are muted"]]⟩]
/-- When the SMF receives a PCC rule for application detection and control, it instructs the UPF as 29.244 says to detect the traffic of the application. It rejects, as 4.2.6.2.11 says, a change of the PCC rule that mutes or unmutes the notifications. (`smfActsOnDetectionRulesTable`) -/
abbrev smfActsOnDetectionRules : Rule (PolicyDeed "smf acts on detection rules") where
  sources := [⟨"29.512", "4.2.3.7"⟩, ⟨"29.512", "4.2.4.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfActsOnDetectionRulesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "instructs the UPF as 29.244 says to detect the traffic of the application", told := [("the PCF gave a PCC rule for application detection and control", true)], done := true }
  broken := { nfType := "SMF", deed := "rejects the modification of the PCC rule as 29.512 4.2.6.2.11 says", told := [("the PCF changed whether the notifications of a PCC rule for application detection are muted", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfActsOnDetectionRules.watch : Watch smfActsOnDetectionRules where read := policyDeeds "smf acts on detection rules"

/-! ## 3GPP PS Data Off -/

/-- What the PCF does, and when. -/
def serviceIsCheckedDuringDataOffTable : List CommonDuty := [
  ⟨"checks whether the service is exempt and permitted", [["the PCF received service information from the AF while it handles 3GPP PS Data Off as active"]]⟩,
  ⟨"checks whether all the traffic of a service that is not exempt can go over non-3GPP access", [["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the PDU session is an MA PDU session", (notSo "the service is a 3GPP PS Data Off Exempt Service")]]⟩]
/-- While 3GPP PS Data Off is active, the PCF checks the services that an AF brings: whether the service is exempt and permitted by the subscription and the policies; for an MA PDU session, otherwise, whether the service is not exempt but non-3GPP access is there and the policies allow all its traffic over it. (`serviceIsCheckedDuringDataOffTable`) -/
abbrev serviceIsCheckedDuringDataOff : Rule (PolicyDeed "service is checked during data off") where
  sources := [⟨"29.512", "4.2.3.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled serviceIsCheckedDuringDataOffTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "checks whether the service is exempt and permitted", told := [("the PCF received service information from the AF while it handles 3GPP PS Data Off as active", true)], done := true }
  broken := { nfType := "PCF", deed := "checks whether all the traffic of a service that is not exempt can go over non-3GPP access", told := [("the PCF received service information from the AF while it handles 3GPP PS Data Off as active", true), ("the PDU session is an MA PDU session", true), ("the service is a 3GPP PS Data Off Exempt Service", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceIsCheckedDuringDataOff.watch : Watch serviceIsCheckedDuringDataOff where read := policyDeeds "service is checked during data off"

/-- What the PCF does, and when. -/
def serviceIsSettledDuringDataOffTable : List CommonDuty := [
  ⟨"installs, modifies or deletes the PCC rules of the service", [["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the service is a 3GPP PS Data Off Exempt Service", "the subscription and the policies of the PCF permit the service"], ["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the PDU session is an MA PDU session", (notSo "the service is a 3GPP PS Data Off Exempt Service"), "non-3GPP access is available", "the policies of the PCF allow all the traffic of the service over non-3GPP access"]]⟩,
  ⟨"has the ATSSS policy of 29.512 4.2.6.2.17 forward all the traffic of the service only over non-3GPP access", [["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the PDU session is an MA PDU session", (notSo "the service is a 3GPP PS Data Off Exempt Service"), "non-3GPP access is available", "the policies of the PCF allow all the traffic of the service over non-3GPP access"]]⟩,
  ⟨"rejects the service information of the AF", [["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the service is a 3GPP PS Data Off Exempt Service", (notSo "the subscription and the policies of the PCF permit the service")], ["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", (notSo "the PDU session is an MA PDU session"), (notSo "the service is a 3GPP PS Data Off Exempt Service")], ["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the PDU session is an MA PDU session", (notSo "the service is a 3GPP PS Data Off Exempt Service"), (notSo "non-3GPP access is available")], ["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the PDU session is an MA PDU session", (notSo "the service is a 3GPP PS Data Off Exempt Service"), (notSo "the policies of the PCF allow all the traffic of the service over non-3GPP access")]]⟩]
/-- When the check succeeds, the PCF installs, modifies or deletes the PCC rules of the service; for a service that is not exempt, in an MA PDU session, the ATSSS policy of the PCC rule as 4.2.6.2.17 says lets all its traffic go over non-3GPP access only. Otherwise the PCF rejects the service information of the AF. (`serviceIsSettledDuringDataOffTable`) -/
abbrev serviceIsSettledDuringDataOff : Rule (PolicyDeed "service is settled during data off") where
  sources := [⟨"29.512", "4.2.3.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled serviceIsSettledDuringDataOffTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "installs, modifies or deletes the PCC rules of the service", told := [("the PCF received service information from the AF while it handles 3GPP PS Data Off as active", true), ("the service is a 3GPP PS Data Off Exempt Service", true), ("the subscription and the policies of the PCF permit the service", true)], done := true }
  broken := { nfType := "PCF", deed := "rejects the service information of the AF", told := [("the PCF received service information from the AF while it handles 3GPP PS Data Off as active", true), ("the PDU session is an MA PDU session", true), ("the service is a 3GPP PS Data Off Exempt Service", false), ("the policies of the PCF allow all the traffic of the service over non-3GPP access", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceIsSettledDuringDataOff.watch : Watch serviceIsSettledDuringDataOff where read := policyDeeds "service is settled during data off"

/-- What the PCF does not do, and when. -/
def otherServicesWaitDuringDataOffTable : List CommonDuty := [
  ⟨"installs, modifies or deletes the PCC rules of the service", [["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the service is a 3GPP PS Data Off Exempt Service", (notSo "the subscription and the policies of the PCF permit the service")], ["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", (notSo "the PDU session is an MA PDU session"), (notSo "the service is a 3GPP PS Data Off Exempt Service")], ["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the PDU session is an MA PDU session", (notSo "the service is a 3GPP PS Data Off Exempt Service"), (notSo "non-3GPP access is available")], ["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the PDU session is an MA PDU session", (notSo "the service is a 3GPP PS Data Off Exempt Service"), (notSo "the policies of the PCF allow all the traffic of the service over non-3GPP access")]]⟩,
  ⟨"rejects the service information of the AF", [["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the service is a 3GPP PS Data Off Exempt Service", "the subscription and the policies of the PCF permit the service"], ["the PCF received service information from the AF while it handles 3GPP PS Data Off as active", "the PDU session is an MA PDU session", (notSo "the service is a 3GPP PS Data Off Exempt Service"), "non-3GPP access is available", "the policies of the PCF allow all the traffic of the service over non-3GPP access"]]⟩]
/-- When the check fails, the PCF installs no PCC rules for the service; when it succeeds, the PCF does not reject the service information. (`otherServicesWaitDuringDataOffTable`) -/
abbrev otherServicesWaitDuringDataOff : Rule (PolicyDeed "other services wait during data off") where
  sources := [⟨"29.512", "4.2.3.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled otherServicesWaitDuringDataOffTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "installs, modifies or deletes the PCC rules of the service", told := [("the PCF received service information from the AF while it handles 3GPP PS Data Off as active", true), ("the service is a 3GPP PS Data Off Exempt Service", true), ("the subscription and the policies of the PCF permit the service", false)], done := false }
  broken := { nfType := "PCF", deed := "rejects the service information of the AF", told := [("the PCF received service information from the AF while it handles 3GPP PS Data Off as active", true), ("the PDU session is an MA PDU session", true), ("the service is a 3GPP PS Data Off Exempt Service", false), ("non-3GPP access is available", true), ("the policies of the PCF allow all the traffic of the service over non-3GPP access", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherServicesWaitDuringDataOff.watch : Watch otherServicesWaitDuringDataOff where read := policyDeeds "other services wait during data off"

/-- What the PCF does, and when. -/
def servicesComeBackAfterDataOffTable : List CommonDuty := [
  ⟨"provisions PCC rules that allow the services permitted by the subscription and the policies of the operator", [["the PCF determined that the handling of 3GPP PS Data Off becomes inactive"]]⟩]
/-- When 3GPP PS Data Off becomes inactive, the PCF decides anew and gives PCC rules that allow the services that the subscription and the policies of the operator permit, exempt or not. (`servicesComeBackAfterDataOffTable`) -/
abbrev servicesComeBackAfterDataOff : Rule (PolicyDeed "services come back after data off") where
  sources := [⟨"29.512", "4.2.3.8"⟩, ⟨"29.512", "4.2.4.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled servicesComeBackAfterDataOffTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions PCC rules that allow the services permitted by the subscription and the policies of the operator", told := [("the PCF determined that the handling of 3GPP PS Data Off becomes inactive", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions PCC rules that allow the services permitted by the subscription and the policies of the operator", told := [("the PCF determined that the handling of 3GPP PS Data Off becomes inactive", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesComeBackAfterDataOff.watch : Watch servicesComeBackAfterDataOff where read := policyDeeds "services come back after data off"

/-! ## IMS emergency sessions -/

/-- What the PCF does, and when. -/
def emergencyServiceDuties : List CommonDuty := [
  ⟨"assigns priorityLevel of the ARP as the local policies of the operator ask", [["the PCF derived PCC rules from IMS service information of the AF for an emergency service"]]⟩,
  ⟨"assigns preemptCap of the ARP as the local policies of the operator ask", [["the PCF derived PCC rules from IMS service information of the AF for an emergency service"]]⟩,
  ⟨"assigns preemptVuln of the ARP as the local policies of the operator ask", [["the PCF derived PCC rules from IMS service information of the AF for an emergency service"]]⟩,
  ⟨"provisions the PCC rules at once as 29.512 4.2.6.2.1 says", [["the PCF derived PCC rules from IMS service information of the AF for an emergency service"]]⟩,
  ⟨"provisions the authorized QoS of the PCC rules at once as 29.512 4.2.6.2.3 says", [["the PCF derived PCC rules from IMS service information of the AF for an emergency service"]]⟩]
/-- When the PCF derives PCC rules from the IMS service information of an AF for an emergency service, it assigns the priority level and the preemption attributes of the ARP as the local policies of the operator ask, and at once provisions the PCC rules as 4.2.6.2.1 says and their QoS as 4.2.6.2.3 says. (`emergencyServiceDuties`) -/
abbrev emergencyServiceGetsItsRules : Rule (PolicyDeed "emergency service gets its rules") where
  sources := [⟨"29.512", "4.2.3.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled emergencyServiceDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "assigns priorityLevel of the ARP as the local policies of the operator ask", told := [("the PCF derived PCC rules from IMS service information of the AF for an emergency service", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the authorized QoS of the PCC rules at once as 29.512 4.2.6.2.3 says", told := [("the PCF derived PCC rules from IMS service information of the AF for an emergency service", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyServiceGetsItsRules.watch : Watch emergencyServiceGetsItsRules where read := policyDeeds "emergency service gets its rules"

/-- An update of the SMF with RES_MO_RE, a resource reservation that the UE started, is refused for an IMS emergency service: the PCF answers 403 with ERROR_TRAFFIC_MAPPING_INFO_REJECTED. -/
abbrev ueReservationIsRefusedInAnEmergency : Rule (PolicySent "ue reservation is refused in an emergency") where
  sources := [⟨"29.512", "4.2.3.9.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.update] && x.byPcf && x.is "the PDU session is for an IMS emergency" && standsAt x.askedJson (["repPolicyCtrlReqTriggers"], "RES_MO_RE")
  demands x := x.status == 403 && errorGiven x == some "ERROR_TRAFFIC_MAPPING_INFO_REJECTED"
  respected := { sent := policyAnswer .update 403 "{\"cause\":\"ERROR_TRAFFIC_MAPPING_INFO_REJECTED\"}" (asked := "{\"repPolicyCtrlReqTriggers\":[\"RES_MO_RE\"]}"), told := [("the PDU session is for an IMS emergency", true)] }
  broken := { sent := policyAnswer .update 200 "{}" (asked := "{\"repPolicyCtrlReqTriggers\":[\"RES_MO_RE\"]}"), told := [("the PDU session is for an IMS emergency", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReservationIsRefusedInAnEmergency.watch : Watch ueReservationIsRefusedInAnEmergency where read := policyMessages "ue reservation is refused in an emergency"

/-- What the SMF does, and when. -/
def smfServesTheEmergencyFlowTable : List CommonDuty := [
  ⟨"executes the procedures that establish a new QoS flow for the emergency service", [["the PCF provisioned PCC rules for an emergency service"]]⟩,
  ⟨"cancels the inactivity timer", [["the PCF provisioned PCC rules that require a dedicated QoS flow for emergency services", "the inactivity timer of 29.512 4.2.3.9.2 is running"]]⟩]
/-- For an emergency service, the SMF has a new QoS flow established. PCC rules that need a dedicated QoS flow for it cancel the inactivity timer of 4.2.3.9.2 if it runs. (`smfServesTheEmergencyFlowTable`) -/
abbrev smfServesTheEmergencyFlow : Rule (PolicyDeed "smf serves the emergency flow") where
  sources := [⟨"29.512", "4.2.3.9.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfServesTheEmergencyFlowTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "executes the procedures that establish a new QoS flow for the emergency service", told := [("the PCF provisioned PCC rules for an emergency service", true)], done := true }
  broken := { nfType := "SMF", deed := "cancels the inactivity timer", told := [("the PCF provisioned PCC rules that require a dedicated QoS flow for emergency services", true), ("the inactivity timer of 29.512 4.2.3.9.2 is running", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfServesTheEmergencyFlow.watch : Watch smfServesTheEmergencyFlow where read := policyDeeds "smf serves the emergency flow"

/-- What the PCF does, and when. -/
def emergencyRulesAreRemovedTable : List CommonDuty := [
  ⟨"removes the PCC rules of the terminated emergency service as 29.512 4.2.6.2.1 says", [["the PCF received the request to terminate an AF session for an IMS emergency service"]]⟩]
/-- When an AF ends its session for an IMS emergency service, the PCF removes the PCC rules of this service at the SMF, as 4.2.6.2.1 says. (`emergencyRulesAreRemovedTable`) -/
abbrev emergencyRulesAreRemoved : Rule (PolicyDeed "emergency rules are removed") where
  sources := [⟨"29.512", "4.2.3.9.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled emergencyRulesAreRemovedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes the PCC rules of the terminated emergency service as 29.512 4.2.6.2.1 says", told := [("the PCF received the request to terminate an AF session for an IMS emergency service", true)], done := true }
  broken := { nfType := "PCF", deed := "removes the PCC rules of the terminated emergency service as 29.512 4.2.6.2.1 says", told := [("the PCF received the request to terminate an AF session for an IMS emergency service", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyRulesAreRemoved.watch : Watch emergencyRulesAreRemoved where read := policyDeeds "emergency rules are removed"

/-- What the SMF does, and when. -/
def smfFollowsRemovedEmergencyRulesTable : List CommonDuty := [
  ⟨"initiates the termination of the QoS flow", [["the PDU session is restricted to emergency services", "a notification of the PCF removed PCC rules", "all the PCC rules bound to the QoS flow were removed"]]⟩,
  ⟨"initiates a modification of the QoS flow", [["the PDU session is restricted to emergency services", "a notification of the PCF removed PCC rules", "some but not all the PCC rules bound to the QoS flow were removed"]]⟩,
  ⟨"starts the inactivity timer", [["the PDU session is restricted to emergency services", "a notification of the PCF removed PCC rules", "all the PCC rules with another 5QI than that of the default QoS flow or of IMS signalling were removed"]]⟩,
  ⟨"initiates the termination of the PDU session as 29.512 4.2.5 says", [["the PDU session is restricted to emergency services", "the inactivity timer expired"]]⟩]
/-- When PCC rules are removed from a session restricted to emergency services, the SMF ends each QoS flow that has lost all its PCC rules, and modifies each that has lost only some. When no PCC rule is left with a 5QI other than that of the default QoS flow or of IMS signalling, it starts an inactivity timer; when this timer expires, it ends the PDU session as 4.2.5 says. (`smfFollowsRemovedEmergencyRulesTable`) -/
abbrev smfFollowsRemovedEmergencyRules : Rule (PolicyDeed "smf follows removed emergency rules") where
  sources := [⟨"29.512", "4.2.3.9.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfFollowsRemovedEmergencyRulesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "initiates the termination of the QoS flow", told := [("the PDU session is restricted to emergency services", true), ("a notification of the PCF removed PCC rules", true), ("all the PCC rules bound to the QoS flow were removed", true)], done := true }
  broken := { nfType := "SMF", deed := "initiates the termination of the PDU session as 29.512 4.2.5 says", told := [("the PDU session is restricted to emergency services", true), ("the inactivity timer expired", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfFollowsRemovedEmergencyRules.watch : Watch smfFollowsRemovedEmergencyRules where read := policyDeeds "smf follows removed emergency rules"

/-! ## What the PCF may ask for -/

/-- What the PCF may do, and when. -/
def optionalRequests : List CommonDuty := [
  ⟨"asks for access network information as 29.512 4.2.6.5.4 says", [[(feature "NetLoc")]]⟩, ⟨"provisions usage monitoring control as 29.512 4.2.6.5.3 says", [[(feature "UMC")]]⟩,
  ⟨"asks for the result of the removal of PCC rules as 29.512 4.2.6.5.2 says", [[(feature "RAN-NAS-Cause"), "the PCF removes PCC rules"]]⟩,
  ⟨"provisions presence reporting areas as 29.512 4.2.6.5.6 says", [[(feature "PRA")], [(feature "ePRA")]]⟩,
  ⟨"provides PCC rules or session rules for the MA PDU session as 29.512 4.2.6.2.17 and 4.2.6.3.4 say", [[(feature "ATSSS")]]⟩,
  ⟨"asks for the access network charging identifier of dynamic PCC rules as 29.512 4.2.6.5.1 says", [[]]⟩,
  ⟨"asks the SMF to confirm the allocation of the resources of a PCC rule as 29.512 4.2.6.5.5 says", [[]]⟩,
  ⟨"applies data rate control of the group as 29.512 4.2.6.9 says", [["the authorized session AMBR changes, or PCC rules for GBR service data flows have to be provisioned"], ["the update of the SMF requires another authorized session AMBR, or another MBR of PCC rules for GBR flows"], ["the PCF received the request to delete the policy association"]]⟩]
/-- What the PCF may do when it updates the policies, in a notification or in its answer to the SMF, each as its clause of 4.2.6 says: a request for access network information, with NetLoc; usage monitoring control, with UMC; a request for the result of the removal of PCC rules, with RAN-NAS-Cause; a request for the charging identifier of dynamic PCC rules; the request to confirm that resources were allocated; presence reporting areas, with PRA or ePRA; rules for an MA PDU session, with ATSSS; and data rate control of a group when the session AMBR or GBR flows change, or when the policy association is deleted. (`optionalRequests`) -/
abbrev pcfMayAskForMore : Rule (PolicyDeed "pcf may ask for more") where
  sources := [⟨"29.512", "4.2.3.10"⟩, ⟨"29.512", "4.2.3.11"⟩, ⟨"29.512", "4.2.3.13"⟩, ⟨"29.512", "4.2.3.14"⟩, ⟨"29.512", "4.2.3.15"⟩, ⟨"29.512", "4.2.3.19"⟩, ⟨"29.512", "4.2.3.21"⟩, ⟨"29.512", "4.2.3.28"⟩, ⟨"29.512", "4.2.4.9"⟩, ⟨"29.512", "4.2.4.10.1"⟩, ⟨"29.512", "4.2.4.12"⟩, ⟨"29.512", "4.2.4.14"⟩, ⟨"29.512", "4.2.4.25"⟩, ⟨"29.512", "4.2.4.29"⟩, ⟨"29.512", "4.2.5.7"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled optionalRequests
  demands x := x.done
  respected := { nfType := "PCF", deed := "asks for access network information as 29.512 4.2.6.5.4 says", told := [(feature "NetLoc", true)], done := true }
  broken := { nfType := "PCF", deed := "applies data rate control of the group as 29.512 4.2.6.9 says", told := [("the PCF received the request to delete the policy association", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayAskForMore.watch : Watch pcfMayAskForMore where read := policyDeeds "pcf may ask for more"

/-- What the PCF does not do, and when. -/
def barredRequests : List CommonDuty := [
  ⟨"asks for access network information as 29.512 4.2.6.5.4 says", [[(notSo (feature "NetLoc"))]]⟩, ⟨"provisions usage monitoring control as 29.512 4.2.6.5.3 says", [[(notSo (feature "UMC"))]]⟩,
  ⟨"asks for the result of the removal of PCC rules as 29.512 4.2.6.5.2 says", [[(notSo (feature "RAN-NAS-Cause"))]]⟩,
  ⟨"provisions presence reporting areas as 29.512 4.2.6.5.6 says", [[(notSo (feature "PRA")), (notSo (feature "ePRA"))]]⟩,
  ⟨"provides PCC rules or session rules for the MA PDU session as 29.512 4.2.6.2.17 and 4.2.6.3.4 say", [[(notSo (feature "ATSSS"))]]⟩]
/-- Without the feature that it needs, the PCF adds none of these to an update of the policies: NetLoc for access network information, UMC for usage monitoring control, RAN-NAS-Cause for the result of the removal of PCC rules, PRA or ePRA for presence reporting areas, ATSSS for rules for an MA PDU session. (`barredRequests`) -/
abbrev requestsWaitForTheirFeature : Rule (PolicyDeed "requests wait for their feature") where
  sources := [⟨"29.512", "4.2.3.10"⟩, ⟨"29.512", "4.2.3.11"⟩, ⟨"29.512", "4.2.3.13"⟩, ⟨"29.512", "4.2.3.19"⟩, ⟨"29.512", "4.2.3.21"⟩, ⟨"29.512", "4.2.4.9"⟩, ⟨"29.512", "4.2.4.10.1"⟩, ⟨"29.512", "4.2.4.12"⟩, ⟨"29.512", "4.2.4.25"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled barredRequests
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "asks for access network information as 29.512 4.2.6.5.4 says", told := [(feature "NetLoc", false)], done := false }
  broken := { nfType := "PCF", deed := "provides PCC rules or session rules for the MA PDU session as 29.512 4.2.6.2.17 and 4.2.6.3.4 say", told := [(feature "ATSSS", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsWaitForTheirFeature.watch : Watch requestsWaitForTheirFeature where read := policyDeeds "requests wait for their feature"

/-- What the SMF does, and when. -/
def removedRulesAreKeptForTheirResultTable : List CommonDuty := [
  ⟨"keeps the removed PCC rules locally", [[(feature "RAN-NAS-Cause"), "the PCF asked for the result of the removal of PCC rules", (notSo "the SMF received the outcome of the resource release from the network")]]⟩]
/-- When the PCF asks for the result of the removal of PCC rules, the SMF keeps the removed rules until it receives from the network what came of the release of the resources. (`removedRulesAreKeptForTheirResultTable`) -/
abbrev removedRulesAreKeptForTheirResult : Rule (PolicyDeed "removed rules are kept for their result") where
  sources := [⟨"29.512", "4.2.3.13"⟩, ⟨"29.512", "4.2.4.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled removedRulesAreKeptForTheirResultTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the removed PCC rules locally", told := [(feature "RAN-NAS-Cause", true), ("the PCF asked for the result of the removal of PCC rules", true), ("the SMF received the outcome of the resource release from the network", false)], done := true }
  broken := { nfType := "SMF", deed := "keeps the removed PCC rules locally", told := [(feature "RAN-NAS-Cause", true), ("the PCF asked for the result of the removal of PCC rules", true), ("the SMF received the outcome of the resource release from the network", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removedRulesAreKeptForTheirResult.watch : Watch removedRulesAreKeptForTheirResult where read := policyDeeds "removed rules are kept for their result"

/-- What the PCF does, and when. -/
def multihomedSessionHasItsRulesTable : List CommonDuty := [
  ⟨"provisions PCC rules and session rules to the SMF", [["the PDU session is multi-homed"]]⟩]
/-- During the life of a multi-homing PDU session, the PCF gives PCC rules and session rules to the SMF. (`multihomedSessionHasItsRulesTable`) -/
abbrev multihomedSessionHasItsRules : Rule (PolicyDeed "multihomed session has its rules") where
  sources := [⟨"29.512", "4.2.3.12"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled multihomedSessionHasItsRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions PCC rules and session rules to the SMF", told := [("the PDU session is multi-homed", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions PCC rules and session rules to the SMF", told := [("the PDU session is multi-homed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multihomedSessionHasItsRules.watch : Watch multihomedSessionHasItsRules where read := policyDeeds "multihomed session has its rules"

/-- What the SMF does, and when. -/
def multihomedPoliciesAreSpreadTable : List CommonDuty := [
  ⟨"derives policies from those of the PCF", [["the PDU session is multi-homed", "the PCF provisioned policies"]]⟩,
  ⟨"provisions the derived policies to the UPF", [["the PDU session is multi-homed", "the SMF derived policies from those of the PCF", "the policies concern the UPF"]]⟩,
  ⟨"provisions the derived policies to the access network", [["the PDU session is multi-homed", "the SMF derived policies from those of the PCF", "the policies concern the access network"]]⟩,
  ⟨"provisions the derived policies to the UE", [["the PDU session is multi-homed", "the SMF derived policies from those of the PCF", "the policies concern the UE"]]⟩]
/-- For a multi-homing PDU session, the SMF derives policies from those of the PCF, and gives them to the UPF, to the access network and to the UE that they concern. (`multihomedPoliciesAreSpreadTable`) -/
abbrev multihomedPoliciesAreSpread : Rule (PolicyDeed "multihomed policies are spread") where
  sources := [⟨"29.512", "4.2.3.12"⟩, ⟨"29.512", "4.2.4.11"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled multihomedPoliciesAreSpreadTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives policies from those of the PCF", told := [("the PDU session is multi-homed", true), ("the PCF provisioned policies", true)], done := true }
  broken := { nfType := "SMF", deed := "provisions the derived policies to the UE", told := [("the PDU session is multi-homed", true), ("the SMF derived policies from those of the PCF", true), ("the policies concern the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multihomedPoliciesAreSpread.watch : Watch multihomedPoliciesAreSpread where read := policyDeeds "multihomed policies are spread"

/-! ## IMS restoration -/

/-- What the PCF does, and when. -/
def signallingFlowsHaveRulesTable : List CommonDuty := [
  ⟨"installs the dynamic PCC rules of the signalling flows as 29.512 4.2.6.2.1 says", [[(feature "ProvAFsignalFlow"), "the AF provisioned information on its signalling flows with the UE", (notSo "the PCC rules of the signalling flows are installed")]]⟩,
  ⟨"removes the dynamic PCC rules of the signalling flows with a notification as 29.512 4.2.6.2.1 says", [[(feature "ProvAFsignalFlow"), "the AF withdrew the information on its signalling flows with the UE"]]⟩]
/-- With ProvAFsignalFlow, when the AF gives information on its signalling flows with the UE, the PCF installs dynamic PCC rules for them as 4.2.6.2.1 says, if they are not there yet. When the AF takes the information back, the PCF removes these rules with a notification to the SMF, as 4.2.6.2.1 says. (`signallingFlowsHaveRulesTable`) -/
abbrev signallingFlowsHaveRules : Rule (PolicyDeed "signalling flows have rules") where
  sources := [⟨"29.512", "4.2.3.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled signallingFlowsHaveRulesTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "installs the dynamic PCC rules of the signalling flows as 29.512 4.2.6.2.1 says", told := [(feature "ProvAFsignalFlow", true), ("the AF provisioned information on its signalling flows with the UE", true), ("the PCC rules of the signalling flows are installed", false)], done := true }
  broken := { nfType := "PCF", deed := "removes the dynamic PCC rules of the signalling flows with a notification as 29.512 4.2.6.2.1 says", told := [(feature "ProvAFsignalFlow", true), ("the AF withdrew the information on its signalling flows with the UE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signallingFlowsHaveRules.watch : Watch signallingFlowsHaveRules where read := policyDeeds "signalling flows have rules"

/-- What a value has, and when. -/
def signallingRuleHasFlowsAndProtocolTable : List PolicyContent := [
  ⟨"PccRule", [(feature "ProvAFsignalFlow"), "it is a new rule for the signalling flows of the AF"], [(["flowInfos"], "")]⟩,
  ⟨"PccRule", [(feature "ProvAFsignalFlow"), "it is a new rule for the signalling flows of the AF"], [(["afSigProtocol"], "")]⟩]
example : contentsExist signallingRuleHasFlowsAndProtocolTable = true := by decide +kernel

/-- A PCC rule for the signalling flows between the UE and the AF has these flows in `flowInfos` and their signalling protocol in `afSigProtocol`. (`signallingRuleHasFlowsAndProtocolTable`) -/
abbrev signallingRuleHasFlowsAndProtocol : Rule (CommonValue "signalling rule has flows and protocol") where
  sources := [⟨"29.512", "4.2.3.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn signallingRuleHasFlowsAndProtocolTable x).isEmpty
  demands x := hasContents signallingRuleHasFlowsAndProtocolTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}],\"afSigProtocol\":\"SIP\"}", told := [(feature "ProvAFsignalFlow", true), ("it is a new rule for the signalling flows of the AF", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}]}", told := [(feature "ProvAFsignalFlow", true), ("it is a new rule for the signalling flows of the AF", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signallingRuleHasFlowsAndProtocol.watch : Watch signallingRuleHasFlowsAndProtocol where read := valuesInMessages policyBook "signalling rule has flows and protocol"

/-- The SMF answers 204 to a notification that installs PCC rules for the signalling flows of an AF, when this succeeds and no values for triggers have to be reported as 4.2.3.2 says. -/
abbrev signallingRulesAreAcknowledged : Rule (PolicySent "signalling rules are acknowledged") where
  sources := [⟨"29.512", "4.2.3.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.is "the notification installs PCC rules for the signalling flows of an AF" && x.is "the policies were updated successfully" && !x.is "the PCF provisioned a trigger for which the SMF has a value that applies now"
  demands x := x.status == 204
  respected := { sent := policyAnswer .notifyUpdate 204, told := [("the notification installs PCC rules for the signalling flows of an AF", true), ("the policies were updated successfully", true)] }
  broken := { sent := policyAnswer .notifyUpdate 200 "{}", told := [("the notification installs PCC rules for the signalling flows of an AF", true), ("the policies were updated successfully", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signallingRulesAreAcknowledged.watch : Watch signallingRulesAreAcknowledged where read := policyMessages "signalling rules are acknowledged"

/-- What the SMF does, and when. -/
def smfServesTheSignallingFlowsTable : List CommonDuty := [
  ⟨"initiates the QoS flow procedures of the PCC rules", [["the notification installs PCC rules for the signalling flows of an AF", "the PCC rules require QoS flow procedures"]]⟩,
  ⟨"extracts the address of the AF from the PCC rules", [["the notification installs PCC rules for the signalling flows of an AF"]]⟩,
  ⟨"uses the address of the AF in the monitoring procedures of the access type", [["the notification installs PCC rules for the signalling flows of an AF"]]⟩,
  ⟨"sends an HTTP response to the notification", [["the notification removes PCC rules for the signalling flows of an AF"]]⟩]
/-- After PCC rules for the signalling flows of an AF, the SMF starts the QoS flow procedures that they need, takes the address of the AF from the rules, and uses it to monitor the AF as the access type asks. It also answers a notification that removes such rules. (`smfServesTheSignallingFlowsTable`) -/
abbrev smfServesTheSignallingFlows : Rule (PolicyDeed "smf serves the signalling flows") where
  sources := [⟨"29.512", "4.2.3.17"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled smfServesTheSignallingFlowsTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "initiates the QoS flow procedures of the PCC rules", told := [("the notification installs PCC rules for the signalling flows of an AF", true), ("the PCC rules require QoS flow procedures", true)], done := true }
  broken := { nfType := "SMF", deed := "sends an HTTP response to the notification", told := [("the notification removes PCC rules for the signalling flows of an AF", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfServesTheSignallingFlows.watch : Watch smfServesTheSignallingFlows where read := policyDeeds "smf serves the signalling flows"

/-- What the PCF does, and when. -/
def pcscfRestorationIsNotifiedTable : List CommonDuty := [
  ⟨"sends the SMF a notification that updates the policies of the PDU session", [[(feature "PCSCF-Restoration-Enhancement"), "the PCF received a request for P-CSCF restoration for the PDU session"]]⟩]
/-- With the feature for enhanced P-CSCF restoration, when a P-CSCF asks for restoration, the PCF sends the SMF a notification for the PDU session. (`pcscfRestorationIsNotifiedTable`) -/
abbrev pcscfRestorationIsNotified : Rule (PolicyDeed "pcscf restoration is notified") where
  sources := [⟨"29.512", "4.2.3.18"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled pcscfRestorationIsNotifiedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "sends the SMF a notification that updates the policies of the PDU session", told := [(feature "PCSCF-Restoration-Enhancement", true), ("the PCF received a request for P-CSCF restoration for the PDU session", true)], done := true }
  broken := { nfType := "PCF", deed := "sends the SMF a notification that updates the policies of the PDU session", told := [(feature "PCSCF-Restoration-Enhancement", true), ("the PCF received a request for P-CSCF restoration for the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcscfRestorationIsNotified.watch : Watch pcscfRestorationIsNotified where read := policyDeeds "pcscf restoration is notified"

/-- What a value has, and when. -/
def pcscfRestorationHasItsIndicationTable : List PolicyContent := [
  ⟨"SmPolicyDecision", [inNotice, (feature "PCSCF-Restoration-Enhancement"), "the PCF received a request for P-CSCF restoration for the PDU session"], [(["pcscfRestIndication"], "true")]⟩]
example : contentsExist pcscfRestorationHasItsIndicationTable = true := by decide +kernel

/-- The notification for a P-CSCF restoration has `pcscfRestIndication` with true. (`pcscfRestorationHasItsIndicationTable`) -/
abbrev pcscfRestorationHasItsIndication : Rule (CommonValue "pcscf restoration has its indication") where
  sources := [⟨"29.512", "4.2.3.18"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn pcscfRestorationHasItsIndicationTable x).isEmpty
  demands x := hasContents pcscfRestorationHasItsIndicationTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"pcscfRestIndication\":true}", told := [(inNotice, true), (feature "PCSCF-Restoration-Enhancement", true), ("the PCF received a request for P-CSCF restoration for the PDU session", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [(inNotice, true), (feature "PCSCF-Restoration-Enhancement", true), ("the PCF received a request for P-CSCF restoration for the PDU session", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcscfRestorationHasItsIndication.watch : Watch pcscfRestorationHasItsIndication where read := valuesInMessages policyBook "pcscf restoration has its indication"

/-- What the SMF does, and when. -/
def pcscfRestorationIsCarriedOutTable : List CommonDuty := [
  ⟨"acknowledges the notification", [[(feature "PCSCF-Restoration-Enhancement"), "the PCF gave pcscfRestIndication with the value true"]]⟩,
  ⟨"initiates the QoS flow procedures of 23.380 for the IMS PDU connection", [[(feature "PCSCF-Restoration-Enhancement"), "the PCF gave pcscfRestIndication with the value true"]]⟩]
/-- The SMF acknowledges the notification for a P-CSCF restoration, and starts the QoS flow procedures of 23.380 for the IMS PDU connection. (`pcscfRestorationIsCarriedOutTable`) -/
abbrev pcscfRestorationIsCarriedOut : Rule (PolicyDeed "pcscf restoration is carried out") where
  sources := [⟨"29.512", "4.2.3.18"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled pcscfRestorationIsCarriedOutTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "acknowledges the notification", told := [(feature "PCSCF-Restoration-Enhancement", true), ("the PCF gave pcscfRestIndication with the value true", true)], done := true }
  broken := { nfType := "SMF", deed := "initiates the QoS flow procedures of 23.380 for the IMS PDU connection", told := [(feature "PCSCF-Restoration-Enhancement", true), ("the PCF gave pcscfRestIndication with the value true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcscfRestorationIsCarriedOut.watch : Watch pcscfRestorationIsCarriedOut where read := policyDeeds "pcscf restoration is carried out"

end FiveG.SmPolicy
