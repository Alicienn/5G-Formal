import FiveG.Nas.CommonReading

/-! Unified access control: which access attempts are checked, and the access identities of an attempt (24.501 4.5.1, 4.5.2, 4.5.2A). -/
namespace FiveG.Nas

/-! ## Access control checks -/

def checksAccessCases : List StepCase :=
  [([], [connected .gpp, iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, voiceOrVideoStarted], [iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, smsIpOrImsRegStarted], [iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, userPlaneAsked], [iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, suspendedDataPacket], [iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, smsOverNasAsked], [triggeredLeavingIdle, iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, sessionEstablishmentAsked], [triggeredLeavingIdle, iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, sessionModificationAsked], [triggeredLeavingIdle, iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, locationAsked], [triggeredLeavingIdle, iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, pcfTransactionAsked], [triggeredLeavingIdle, iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455], [performsAccessCheck]),
   ([connected .gpp, timingStatusChange], [iabNode, relayForRemote, multiHopForRemote, ncrMt, exceptedBy455, storesOperatorDefinitions], [performsAccessCheck])]
/-- An access attempt is checked by access control: in 5GMM-IDLE mode, with suspend indication or not; in 5GMM-CONNECTED mode, with RRC inactive indication or not, for the events 1) to 9) of 4.5.1 b), where 2), 3), 4), 7) and 8) count only if their request did not start a service request procedure out of 5GMM-IDLE mode, and 9) only without operator-defined definitions valid where the UE is. Not for an IAB-node, a relay for an attempt of a remote UE, an NCR-MT node, nor for the attempts that 4.5.5 lets go on. -/
abbrev checksAccess : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.1"⟩, ⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase checksAccessCases
  demands x := x.done = true
  respected := { facts := [(connected .gpp, false), (iabNode, false), (relayForRemote, false), (multiHopForRemote, false), (ncrMt, false), (exceptedBy455, false)], deed := performsAccessCheck, done := true }
  broken := { facts := [(connected .gpp, false), (iabNode, false), (relayForRemote, false), (multiHopForRemote, false), (ncrMt, false), (exceptedBy455, false)], deed := performsAccessCheck, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksAccess.watch : Watch checksAccess where read := ueSteps needsAccess

def skipsCheckCases : List StepCase :=
  [([iabNode], [], [performsAccessCheck]),
   ([relayForRemote], [], [performsAccessCheck]),
   ([multiHopForRemote], [], [performsAccessCheck]),
   ([ncrMt], [], [performsAccessCheck]),
   ([exceptedBy455], [], [performsAccessCheck]),
   ([connected .gpp, timingStatusChange, storesOperatorDefinitions], [voiceOrVideoStarted, smsIpOrImsRegStarted, userPlaneAsked, suspendedDataPacket, smsOverNasAsked, sessionEstablishmentAsked, sessionModificationAsked, locationAsked, pcfTransactionAsked], [performsAccessCheck]),
   ([connected .gpp], [voiceOrVideoStarted, smsIpOrImsRegStarted, userPlaneAsked, suspendedDataPacket, smsOverNasAsked, sessionEstablishmentAsked, sessionModificationAsked, locationAsked, pcfTransactionAsked, timingStatusChange], [performsAccessCheck])]
/-- No access control check for an IAB-node, a relay whose attempt a remote UE triggered, an NCR-MT node, an attempt that 4.5.5 lets go on, nor, with operator-defined definitions valid where the UE is, for the change of RAN timing synchronization status in 5GMM-CONNECTED mode. Nor in 5GMM-CONNECTED mode, with RRC inactive indication or not, for an attempt that is none of the events 1) to 9) of 4.5.1 b), such as a 5GMM specific procedure that the NAS starts there. -/
abbrev skipsCheck : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.1"⟩, ⟨"24.501", "4.5.3"⟩, ⟨"24.501", "4.5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase skipsCheckCases
  demands x := x.done = false
  respected := { facts := [(iabNode, true)], deed := performsAccessCheck, done := false }
  broken := { facts := [(iabNode, true)], deed := performsAccessCheck, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def skipsCheck.watch : Watch skipsCheck where read := ueSteps needsAccess

def mapsAttemptCases : List StepCase :=
  [([], [snpnMode], [handlesAsIn "4.5.2", handlesAsIn "4.5.3"]),
   ([snpnMode], [], [handlesAsIn "4.5.2A", handlesAsIn "4.5.3"])]
/-- For an access attempt, the NAS determines the access identities and the access category as 4.5.2 (or 4.5.2A in SNPN access operation mode over 3GPP access) and 4.5.3 say. -/
abbrev mapsAttempt : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.1"⟩, ⟨"24.501", "4.5.2"⟩, ⟨"24.501", "4.5.2A"⟩, ⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mapsAttemptCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := handlesAsIn "4.5.2", done := true }
  broken := { facts := [(snpnMode, false)], deed := handlesAsIn "4.5.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapsAttempt.watch : Watch mapsAttempt where read := ueSteps needsAccess

/-! ## Access identities -/

def identityAppliesCases : List StepCase :=
  [([], [snpnMode], [handlesAsIn "23.122 4.4.3.1.1"]),
   ([configuredFor 1, inHomeCountry], [snpnMode], [considersIdentity 1]),
   ([configuredFor 2, inHomeCountry], [snpnMode], [considersIdentity 2]),
   ([(givenIdentity 1).over .gpp], [], [considersIdentity 1]),
   ([(givenIdentity 2).over .gpp], [snpnMode], [considersIdentity 2]),
   ([snpnMode, mcsFromRegistration], [], [considersIdentity 2]),
   ([registeredForDisasterRoaming], [snpnMode], [considersIdentity 3]),
   ([registeringForDisaster], [snpnMode], [considersIdentity 3]),
   ([configuredFor 11, inHomePlmn], [snpnMode], [considersIdentity 11]),
   ([configuredFor 15, inHomePlmn], [snpnMode], [considersIdentity 15]),
   ([configuredFor 12, inHplmnCountry], [snpnMode], [considersIdentity 12]),
   ([configuredFor 13, inHplmnCountry], [snpnMode], [considersIdentity 13]),
   ([configuredFor 14, inHplmnCountry], [snpnMode], [considersIdentity 14]),
   ([snpnMode, configuredFor 1, snpnHomeLike], [], [considersIdentity 1]),
   ([snpnMode, configuredFor 2, snpnHomeLike], [], [considersIdentity 2]),
   ([snpnMode, configuredFor 11, subscribedSnpn], [], [considersIdentity 11]),
   ([snpnMode, configuredFor 15, subscribedSnpn], [], [considersIdentity 15]),
   ([snpnMode, configuredFor 12, snpnSameCountry], [], [considersIdentity 12]),
   ([snpnMode, configuredFor 13, snpnSameCountry], [], [considersIdentity 13]),
   ([snpnMode, configuredFor 14, snpnSameCountry], [], [considersIdentity 14]),
   ([noOtherIdentity], [], [considersIdentity 0])]
/-- Access identities that apply, checked in the selected PLMN or SNPN when new, else the registered one or an equivalent: 1 (MPS) and 2 (MCS) when configured and in the HPLMN, an EHPLMN or a visited PLMN of the home country (in SNPN, the subscribed SNPN, an equivalent one or one of its country), or when the network gave the indicator bit (in SNPN, for 2, only at registration); 3 when registering or registered for disaster roaming services, outside SNPN, with the conditions of 23.122 checked; 11 and 15 when configured in the HPLMN or an EHPLMN (in SNPN, the subscribed one); 12 to 14 when configured in the HPLMN or a visited PLMN of the home country (in SNPN, the subscribed one or one of its country); 0 when none of these applies. -/
abbrev identityApplies : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.2"⟩, ⟨"24.501", "4.5.2A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase identityAppliesCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := handlesAsIn "23.122 4.4.3.1.1", done := true }
  broken := { facts := [(snpnMode, false)], deed := handlesAsIn "23.122 4.4.3.1.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityApplies.watch : Watch identityApplies where read := ueSteps needsAccess

def identityDoesNotApplyCases : List StepCase :=
  [([], [(givenIdentity 1).over .gpp, configuredFor 1], [considersIdentity 1]),
   ([], [(givenIdentity 1).over .gpp, snpnMode, inHomeCountry], [considersIdentity 1]),
   ([snpnMode], [(givenIdentity 1).over .gpp, snpnHomeLike], [considersIdentity 1]),
   ([], [snpnMode, (givenIdentity 2).over .gpp, configuredFor 2], [considersIdentity 2]),
   ([], [snpnMode, (givenIdentity 2).over .gpp, inHomeCountry], [considersIdentity 2]),
   ([snpnMode], [mcsFromRegistration, configuredFor 2], [considersIdentity 2]),
   ([snpnMode], [mcsFromRegistration, snpnHomeLike], [considersIdentity 2]),
   ([], [snpnMode, registeredForDisasterRoaming, registeringForDisaster], [considersIdentity 3]),
   ([snpnMode], [], [considersIdentity 3]),
   ([], [configuredFor 11], [considersIdentity 11]),
   ([], [snpnMode, inHomePlmn], [considersIdentity 11]),
   ([snpnMode], [subscribedSnpn], [considersIdentity 11]),
   ([], [configuredFor 15], [considersIdentity 15]),
   ([], [snpnMode, inHomePlmn], [considersIdentity 15]),
   ([snpnMode], [subscribedSnpn], [considersIdentity 15]),
   ([], [configuredFor 12], [considersIdentity 12]),
   ([], [snpnMode, inHplmnCountry], [considersIdentity 12]),
   ([snpnMode], [snpnSameCountry], [considersIdentity 12]),
   ([], [configuredFor 13], [considersIdentity 13]),
   ([], [snpnMode, inHplmnCountry], [considersIdentity 13]),
   ([snpnMode], [snpnSameCountry], [considersIdentity 13]),
   ([], [configuredFor 14], [considersIdentity 14]),
   ([], [snpnMode, inHplmnCountry], [considersIdentity 14]),
   ([snpnMode], [snpnSameCountry], [considersIdentity 14]),
   ([], [noOtherIdentity], [considersIdentity 0])]
/-- An access identity does not apply outside the conditions of its table: 1 and 2 without the indicator bit when not configured, or when outside the home country area (in SNPN, outside the subscribed SNPN, its equivalents and its country); 3 when neither registering nor registered for disaster roaming, and never in SNPN; 11 and 15 when not configured or outside the HPLMN and EHPLMN (in SNPN, outside the subscribed one); 12 to 14 when not configured or outside the HPLMN and its country (in SNPN, outside the subscribed one and its country); 0 when another one applies. -/
abbrev identityDoesNotApply : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.2"⟩, ⟨"24.501", "4.5.2A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase identityDoesNotApplyCases
  demands x := x.done = false
  respected := { facts := [((givenIdentity 1).over .gpp, false), (configuredFor 1, false)], deed := considersIdentity 1, done := false }
  broken := { facts := [((givenIdentity 1).over .gpp, false), (configuredFor 1, false)], deed := considersIdentity 1, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityDoesNotApply.watch : Watch identityDoesNotApply where read := ueSteps needsAccess

end FiveG.Nas
