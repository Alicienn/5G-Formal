import FiveG.Nas.Mobility.Vocabulary

/-! Congestion control for user data via the control plane, and UEs configured to use timer T3245 (24.501 5.3.19, 5.3.19A). -/
namespace FiveG.Nas

def mayActivateCpCongestionCases : List StepCase :=
  [([], [], [mayActivateCp])]

/-- The network may start, as 23.501 says, congestion control of user data sent via the control plane. -/
abbrev mayActivateCpCongestion : Rule (Step cpCongestionDecided) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayActivateCpCongestionCases
  demands x := x.done = true
  respected := { facts := [], deed := mayActivateCp, done := true }
  broken := { facts := [], deed := mayActivateCp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayActivateCpCongestion.watch : Watch mayActivateCpCongestion where read := fun es => onlyAbout (mayActivateCpCongestionCases.flatMap (·.2.2)) (networkSteps cpCongestionDecided .whole es)

def mayGiveT3448InCongestionCases : List StepCase :=
  [([cpCongestionActive, inAcceptOrServiceAnswer], [], [putsT3448])]

/-- With this congestion control for a UE that indicated control plane CIoT 5GS optimization, the network may include T3448 in a REGISTRATION ACCEPT, SERVICE ACCEPT or SERVICE REJECT; based on local policy it need not for a UE configured for high priority access. -/
abbrev mayGiveT3448InCongestion : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveT3448InCongestionCases
  demands x := x.done = true
  respected := { facts := [(cpCongestionActive, true), (inAcceptOrServiceAnswer, true)], deed := putsT3448, done := true }
  broken := { facts := [(cpCongestionActive, true), (inAcceptOrServiceAnswer, true)], deed := putsT3448, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveT3448InCongestion.watch : Watch mayGiveT3448InCongestion where read := fun es => onlyAbout (mayGiveT3448InCongestionCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def storesCpBackOffTimeCases : List StepCase :=
  [([cpCongestionActive, inAcceptOrServiceAnswer], [], [storesCpBackOff])]

/-- It then stores a control plane data back-off time for the UE. -/
abbrev storesCpBackOffTime : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase storesCpBackOffTimeCases
  demands x := x.done = true
  respected := { facts := [(cpCongestionActive, true), (inAcceptOrServiceAnswer, true)], deed := storesCpBackOff, done := true }
  broken := { facts := [(cpCongestionActive, true), (inAcceptOrServiceAnswer, true)], deed := storesCpBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "what the network stores does not travel"
def storesCpBackOffTime.watch : Watch storesCpBackOffTime where read := fun es => onlyAbout (storesCpBackOffTimeCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def shouldDesynchroniseT3448Cases : List StepCase :=
  [([cpCongestionActive, inAcceptOrServiceAnswer], [], [desynchronisesT3448])]

/-- The network should choose T3448 values whose timeouts are not synchronised. -/
abbrev shouldDesynchroniseT3448 : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldDesynchroniseT3448Cases
  demands x := x.done = true
  respected := { facts := [(cpCongestionActive, true), (inAcceptOrServiceAnswer, true)], deed := desynchronisesT3448, done := true }
  broken := { facts := [(cpCongestionActive, true), (inAcceptOrServiceAnswer, true)], deed := desynchronisesT3448, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "synchrony shows only across many UEs"
def shouldDesynchroniseT3448.watch : Watch shouldDesynchroniseT3448 where read := fun es => onlyAbout (shouldDesynchroniseT3448Cases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def startsT3448FromMessageCases : List StepCase :=
  [([t3448Usable, integrityProtected], [], [startsT3448Given])]

/-- The UE starts T3448 with the value received, when this value is neither zero nor deactivated (5.5.1.3.4 and 5.6.1.4 have it ignored otherwise) and the message is integrity protected (an unprotected SERVICE REJECT gives a random value instead, 5.6.1.5). -/
abbrev startsT3448FromMessage : Rule (Step getsT3448) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsT3448FromMessageCases
  demands x := x.done = true
  respected := { facts := [(t3448Usable, true), (integrityProtected, true)], deed := startsT3448Given, done := true }
  broken := { facts := [(t3448Usable, true), (integrityProtected, true)], deed := startsT3448Given, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3448FromMessage.watch : Watch startsT3448FromMessage where read := fun es => onlyAbout (startsT3448FromMessageCases.flatMap (·.2.2)) (ueSteps getsT3448 .whole es)

def stopsT3448WithoutValueCases : List StepCase :=
  [([], [], [acceptWithoutT3448])]

/-- To stop T3448 in the UE, the network sends a REGISTRATION ACCEPT or SERVICE ACCEPT without T3448 value IE, as 5.5.1.3.4 and 5.6.1.4 say. -/
abbrev stopsT3448WithoutValue : Rule (Step stopsT3448ByAccept) where
  sources := [⟨"24.501", "5.3.19"⟩, ⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.6.1.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase stopsT3448WithoutValueCases
  demands x := x.done = true
  respected := { facts := [], deed := acceptWithoutT3448, done := true }
  broken := { facts := [], deed := acceptWithoutT3448, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3448WithoutValue.watch : Watch stopsT3448WithoutValue where read := fun es => onlyAbout (stopsT3448WithoutValueCases.flatMap (·.2.2)) (networkSteps stopsT3448ByAccept .whole es)

def mayRejectCpDataCases : List StepCase :=
  [([cpBackOffStored], [highPriority], [rejectsCpDataForBackOff]),
   ([cpBackOffStored, highPriority], [policySparesHighPriority], [rejectsCpDataForBackOff])]

/-- Based on the stored back-off time, the network may reject the transfer of user data via the control plane; for a UE configured for high priority access, only when its local policy does not spare such UEs. -/
abbrev mayRejectCpData : Rule (Step getsCpData) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRejectCpDataCases
  demands x := x.done = true
  respected := { facts := [(cpBackOffStored, true), (highPriority, false)], deed := rejectsCpDataForBackOff, done := true }
  broken := { facts := [(cpBackOffStored, true), (highPriority, false)], deed := rejectsCpDataForBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectCpData.watch : Watch mayRejectCpData where read := fun es => onlyAbout (mayRejectCpDataCases.flatMap (·.2.2)) (networkSteps getsCpData .whole es)

def sparesHighPriorityCpDataCases : List StepCase :=
  [([highPriority, policySparesHighPriority], [], [rejectsCpDataForBackOff])]

/-- When its local policy says so, the network does not reject this transfer from a UE configured for high priority access because of the stored back-off time; a rejection for another reason is not concerned. -/
abbrev sparesHighPriorityCpData : Rule (Step getsCpData) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sparesHighPriorityCpDataCases
  demands x := x.done = false
  respected := { facts := [(highPriority, true), (policySparesHighPriority, true)], deed := rejectsCpDataForBackOff, done := false }
  broken := { facts := [(highPriority, true), (policySparesHighPriority, true)], deed := rejectsCpDataForBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sparesHighPriorityCpData.watch : Watch sparesHighPriorityCpData where read := fun es => onlyAbout (sparesHighPriorityCpDataCases.flatMap (·.2.2)) (networkSteps getsCpData .whole es)

def noCpDataDuringT3448Cases : List StepCase :=
  [([runs t3448], [connected .gpp, exceptionAllowed], [startsCpTransport])]

/-- In 5GMM-IDLE mode with T3448 running, the UE sends no user data via the control plane, unless the data concern an exceptional event and it may report exception data. -/
abbrev noCpDataDuringT3448 : Rule (Step cpDataToSend) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCpDataDuringT3448Cases
  demands x := x.done = false
  respected := { facts := [((runs t3448), true), ((connected .gpp), false), (exceptionAllowed, false)], deed := startsCpTransport, done := false }
  broken := { facts := [((runs t3448), true), ((connected .gpp), false), (exceptionAllowed, false)], deed := startsCpTransport, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCpDataDuringT3448.watch : Watch noCpDataDuringT3448 where read := fun es => onlyAbout (noCpDataDuringT3448Cases.flatMap (·.2.2)) (ueSteps cpDataToSend .whole es)

def mayAnswerDuringT3448Cases : List StepCase :=
  [([runs t3448, pagingWithoutData], [], [sendsCpServiceRequest]),
   ([runs t3448, forEmergencyOrFallback], [], [sendsCpServiceRequest])]

/-- Even while T3448 runs, the UE may answer paging with a CONTROL PLANE SERVICE REQUEST without uplink data, and send one for emergency services or emergency services fallback. -/
abbrev mayAnswerDuringT3448 : Rule (Step cpServiceRequest) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAnswerDuringT3448Cases
  demands x := x.done = true
  respected := { facts := [((runs t3448), true), (pagingWithoutData, true)], deed := sendsCpServiceRequest, done := true }
  broken := { facts := [((runs t3448), true), (pagingWithoutData, true)], deed := sendsCpServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAnswerDuringT3448.watch : Watch mayAnswerDuringT3448 where read := fun es => onlyAbout (mayAnswerDuringT3448Cases.flatMap (·.2.2)) (ueSteps cpServiceRequest .whole es)

def stopsT3448OnLeavingCases : List StepCase :=
  [([runs t3448], [], [stops t3448])]

/-- On entry into 5GMM-DEREGISTERED or into a new PLMN not equivalent to the one where T3448 started, or at switch off, the UE stops T3448. -/
abbrev stopsT3448OnLeaving : Rule (Step leavesT3448Network) where
  sources := [⟨"24.501", "5.3.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsT3448OnLeavingCases
  demands x := x.done = true
  respected := { facts := [((runs t3448), true)], deed := stops t3448, done := true }
  broken := { facts := [((runs t3448), true)], deed := stops t3448, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3448OnLeaving.watch : Watch stopsT3448OnLeaving where read := fun es => onlyAbout (stopsT3448OnLeavingCases.flatMap (·.2.2)) (ueSteps leavesT3448Network .whole es)

def startsT3245OnForbiddingCases : List StepCase :=
  [([usesT3245], [snpnMode, runs t3245], [startsT3245As4116])]

/-- Out of SNPN access operation mode, a UE configured to use T3245 that adds a PLMN to the forbidden PLMN list or sets the USIM invalid for 5GS services starts T3245 as 24.008 4.1.1.6 says, if it does not run. -/
abbrev startsT3245OnForbidding : Rule (Step forbidsPlmnOrUsim) where
  sources := [⟨"24.501", "5.3.19A.1"⟩, ⟨"24.008", "4.1.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsT3245OnForbiddingCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, true), (snpnMode, false), ((runs t3245), false)], deed := startsT3245As4116, done := true }
  broken := { facts := [(usesT3245, true), (snpnMode, false), ((runs t3245), false)], deed := startsT3245As4116, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3245OnForbidding.watch : Watch startsT3245OnForbidding where read := fun es => onlyAbout (startsT3245OnForbiddingCases.flatMap (·.2.2)) (ueSteps forbidsPlmnOrUsim .whole es)

def t3245ExpiryErasesCases : List StepCase :=
  [([usesT3245], [snpnMode, registeredForDisasterRoaming], [erasesForbiddenPlmns, selectsCellAgain]),
   ([usesT3245, snpnMode], [], [erasesForbiddenSnpns, selectsCellsAs38304])]

/-- When T3245 expires, a UE configured to use it and not registered for disaster roaming services erases the forbidden PLMN list and the list of forbidden PLMNs for GPRS service, sets the USIM valid for 5GS services over both accesses and performs cell selection; in SNPN access operation mode, it erases the lists of forbidden SNPNs, with those for localized services, sets the selected entry or PLMN subscription valid, and performs cell selection as 38.304 says. -/
abbrev t3245ExpiryErases : Rule (Step (expires t3245)) where
  sources := [⟨"24.501", "5.3.19A.1"⟩, ⟨"24.501", "5.3.19A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3245ExpiryErasesCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, true), (snpnMode, false), (registeredForDisasterRoaming, false)], deed := erasesForbiddenPlmns, done := true }
  broken := { facts := [(usesT3245, true), (snpnMode, false), (registeredForDisasterRoaming, false)], deed := erasesForbiddenPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3245ExpiryErases.watch : Watch t3245ExpiryErases where read := fun es => onlyAbout (t3245ExpiryErasesCases.flatMap (·.2.2)) (ueSteps (expires t3245) .whole es)

def t3245AfterSwitchOnCases : List StepCase :=
  [([usesT3245, t3245Left, elapsedKnown], [], [restartsT3245Rest]),
   ([usesT3245, elapsedKnown], [t3245Left], [actsAsT3245Expired]),
   ([usesT3245], [elapsedKnown], [restartsT3245Left])]

/-- Switched on again with the same USIM, or the same selected entry or PLMN subscription, the UE restarts T3245 with the time left minus the time elapsed when the former is greater, behaves as at expiry otherwise, and restarts it with the time left when it cannot tell the time elapsed. -/
abbrev t3245AfterSwitchOn : Rule (Step switchedOnWithT3245) where
  sources := [⟨"24.501", "5.3.19A.1"⟩, ⟨"24.501", "5.3.19A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3245AfterSwitchOnCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, true), (t3245Left, true), (elapsedKnown, true)], deed := restartsT3245Rest, done := true }
  broken := { facts := [(usesT3245, true), (t3245Left, true), (elapsedKnown, true)], deed := restartsT3245Rest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3245AfterSwitchOn.watch : Watch t3245AfterSwitchOn where read := fun es => onlyAbout (t3245AfterSwitchOnCases.flatMap (·.2.2)) (ueSteps switchedOnWithT3245 .whole es)

def startsT3245ForSnpnCases : List StepCase :=
  [([usesT3245, snpnMode], [runs t3245], [startsT3245Random])]

/-- In SNPN access operation mode, a UE configured to use T3245 that adds an SNPN to the permanently or temporarily forbidden SNPNs of the selected entry or PLMN subscription, or sets that entry invalid, starts T3245 with a random value between 12 and 24 hours, if it does not run. -/
abbrev startsT3245ForSnpn : Rule (Step forbidsSnpnOrEntry) where
  sources := [⟨"24.501", "5.3.19A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsT3245ForSnpnCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, true), (snpnMode, true), ((runs t3245), false)], deed := startsT3245Random, done := true }
  broken := { facts := [(usesT3245, true), (snpnMode, true), ((runs t3245), false)], deed := startsT3245Random, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3245ForSnpn.watch : Watch startsT3245ForSnpn where read := fun es => onlyAbout (startsT3245ForSnpnCases.flatMap (·.2.2)) (ueSteps forbidsSnpnOrEntry .whole es)

def startsT3245ForLocalizedCases : List StepCase :=
  [([usesT3245, snpnMode, nextValidPeriod], [runs t3245], [startsT3245InPeriod]),
   ([usesT3245, snpnMode], [runs t3245, nextValidPeriod], [startsT3245Random])]

/-- Adding an SNPN to a list of forbidden SNPNs for access for localized services, with T3245 not running, it starts T3245 with a random value within the next valid time period if there is one, and between 12 and 24 hours otherwise. -/
abbrev startsT3245ForLocalized : Rule (Step forbidsLocalizedSnpn) where
  sources := [⟨"24.501", "5.3.19A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsT3245ForLocalizedCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, true), (snpnMode, true), (nextValidPeriod, true), ((runs t3245), false)], deed := startsT3245InPeriod, done := true }
  broken := { facts := [(usesT3245, true), (snpnMode, true), (nextValidPeriod, true), ((runs t3245), false)], deed := startsT3245InPeriod, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3245ForLocalized.watch : Watch startsT3245ForLocalized where read := fun es => onlyAbout (startsT3245ForLocalizedCases.flatMap (·.2.2)) (ueSteps forbidsLocalizedSnpn .whole es)

def noT3448WithoutCongestionCases : List StepCase :=
  [([inAcceptOrServiceAnswer], [cpCongestionActive], [putsT3448])]

/-- Without this congestion control active for a UE that indicated control plane CIoT 5GS optimization, the network puts no T3448 value in a REGISTRATION ACCEPT, SERVICE ACCEPT or SERVICE REJECT: the value is given only in that case, and is left out when the control is deactivated. -/
abbrev noT3448WithoutCongestion : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.19"⟩, ⟨"24.501", "5.5.1.3.4"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noT3448WithoutCongestionCases
  demands x := x.done = false
  respected := { facts := [(inAcceptOrServiceAnswer, true), (cpCongestionActive, false)], deed := putsT3448, done := false }
  broken := { facts := [(inAcceptOrServiceAnswer, true), (cpCongestionActive, false)], deed := putsT3448, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3448WithoutCongestion.watch : Watch noT3448WithoutCongestion where read := fun es => onlyAbout (noT3448WithoutCongestionCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def t3245KeptRunningCases : List StepCase :=
  [([usesT3245, runs t3245], [snpnMode], [starts t3245, startsT3245As4116])]

/-- A running T3245 is not started again when the UE forbids a PLMN or invalidates the USIM: it starts only when it is not running. -/
abbrev t3245KeptRunning : Rule (Step forbidsPlmnOrUsim) where
  sources := [⟨"24.501", "5.3.19A.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3245KeptRunningCases
  demands x := x.done = false
  respected := { facts := [(usesT3245, true), ((runs t3245), true), (snpnMode, false)], deed := startsT3245As4116, done := false }
  broken := { facts := [(usesT3245, true), ((runs t3245), true), (snpnMode, false)], deed := startsT3245As4116, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3245KeptRunning.watch : Watch t3245KeptRunning where read := fun es => onlyAbout (t3245KeptRunningCases.flatMap (·.2.2)) (ueSteps forbidsPlmnOrUsim .whole es)

def t3245KeptRunningForSnpnCases : List StepCase :=
  [([usesT3245, snpnMode, runs t3245], [], [starts t3245, startsT3245Random])]

/-- In SNPN access operation mode, a running T3245 is not started again when an SNPN is forbidden or the selected entry or PLMN subscription is set invalid. -/
abbrev t3245KeptRunningForSnpn : Rule (Step forbidsSnpnOrEntry) where
  sources := [⟨"24.501", "5.3.19A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3245KeptRunningForSnpnCases
  demands x := x.done = false
  respected := { facts := [(usesT3245, true), (snpnMode, true), ((runs t3245), true)], deed := startsT3245Random, done := false }
  broken := { facts := [(usesT3245, true), (snpnMode, true), ((runs t3245), true)], deed := startsT3245Random, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3245KeptRunningForSnpn.watch : Watch t3245KeptRunningForSnpn where read := fun es => onlyAbout (t3245KeptRunningForSnpnCases.flatMap (·.2.2)) (ueSteps forbidsSnpnOrEntry .whole es)

def t3245KeptRunningForLocalizedCases : List StepCase :=
  [([usesT3245, snpnMode, runs t3245], [], [starts t3245, startsT3245Random, startsT3245InPeriod])]

/-- Nor when an SNPN joins a list of forbidden SNPNs for access for localized services. -/
abbrev t3245KeptRunningForLocalized : Rule (Step forbidsLocalizedSnpn) where
  sources := [⟨"24.501", "5.3.19A.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3245KeptRunningForLocalizedCases
  demands x := x.done = false
  respected := { facts := [(usesT3245, true), (snpnMode, true), ((runs t3245), true)], deed := startsT3245InPeriod, done := false }
  broken := { facts := [(usesT3245, true), (snpnMode, true), ((runs t3245), true)], deed := startsT3245InPeriod, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3245KeptRunningForLocalized.watch : Watch t3245KeptRunningForLocalized where read := fun es => onlyAbout (t3245KeptRunningForLocalizedCases.flatMap (·.2.2)) (ueSteps forbidsLocalizedSnpn .whole es)

def t3245KeepsListsInDisasterCases : List StepCase :=
  [([usesT3245, registeredForDisasterRoaming], [snpnMode], [erasesForbiddenPlmns])]

/-- Out of SNPN access operation mode, a UE registered for disaster roaming services keeps the forbidden PLMN lists when T3245 expires; the note of 5.3.19A.1 lets it erase them later, once the disaster condition has ended. -/
abbrev t3245KeepsListsInDisaster : Rule (Step (expires t3245)) where
  sources := [⟨"24.501", "5.3.19A.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3245KeepsListsInDisasterCases
  demands x := x.done = false
  respected := { facts := [(usesT3245, true), (registeredForDisasterRoaming, true), (snpnMode, false)], deed := erasesForbiddenPlmns, done := false }
  broken := { facts := [(usesT3245, true), (registeredForDisasterRoaming, true), (snpnMode, false)], deed := erasesForbiddenPlmns, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3245KeepsListsInDisaster.watch : Watch t3245KeepsListsInDisaster where read := fun es => onlyAbout (t3245KeepsListsInDisasterCases.flatMap (·.2.2)) (ueSteps (expires t3245) .whole es)

end FiveG.Nas
