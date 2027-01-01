import FiveG.Nas.Registration.Vocabulary
import FiveG.Nas.Reading

/-! More demands of the common procedures (24.501 5.4.1.2.5.2, 5.4.4.2, 5.4.4.5, 5.4.5.2.3, 5.4.5.3.3) -/
namespace FiveG.Nas

/-- A cause of the common procedures that several messages share. -/
def commonCause (what : String) : Act := { verb := "meets the common procedure case", name := what }
/-- What a node does then. -/
def commonDeed (what : String) : Act := { verb := "takes the common procedure action", name := what }
def rejectsInEap := commonCause "the AMF sends the AUTHENTICATION REJECT of an EAP based primary authentication and key agreement"
def rejectHasSelectedKsi := commonDeed "sets the ngKSI IE of the AUTHENTICATION REJECT to the ngKSI value selected for this procedure"
def updatesAllowedSlices := commonCause "the AMF puts a new allowed NSSAI in a CONFIGURATION UPDATE COMMAND"
def nssrgInSubscription := fact "holding NSSRG information in the subscription information of the UE"
def pendingInNetwork := fact "holding a pending NSSAI for the UE"
def pendingSharesValue := commonDeed "chooses the allowed NSSAI so that its S-NSSAIs and those of the pending NSSAI have together at least one common NSSRG value"
def commandAfterDeregistration := commonCause "the UE receives a CONFIGURATION UPDATE COMMAND after it sent a DEREGISTRATION REQUEST"
def sameAccessAsCommand := fact "one whose DEREGISTRATION REQUEST is for the access on which the command came"
def ignoresThisCommand := commonDeed "ignores the command"
def goesOnDeregistering := commonDeed "proceeds with the de-registration"
def followsThisCommand := commonDeed "proceeds with the generic UE configuration update"
def dataAfterCiotUplink := commonCause "the AMF has delivered to the UE the next downlink data after CIoT user data came in an UL NAS TRANSPORT"
def onlyOneDownlink := fact "one where the DDX field of this UL NAS TRANSPORT announced a single downlink data transmission and no further uplink"
def moreDownlinkWaits := fact "one with further downlink signalling or downlink data for the UE"
def releasesN1AfterData := commonDeed "initiates the release of the N1 NAS signalling connection"
def sorAckSent := commonCause "the ME sends the acknowledgement of steering of roaming information that the network asked for"
def saysCmciSupportedByMe := commonDeed "sets the ME support of SOR-CMCI indicator to supported"
def saysSnpnSiSupportedByMe := commonDeed "sets the ME support of SOR-SNPN-SI indicator to supported"
def saysSnpnSiLsSupported := commonDeed "sets the ME support of SOR-SNPN-SI-LS indicator to supported"

def rejectGivesKsiCases : List StepCase :=
  [([], [], [rejectHasSelectedKsi])]

/-- The AUTHENTICATION REJECT of an EAP based procedure has in its ngKSI IE the ngKSI value selected for this procedure. -/
abbrev rejectGivesKsi : Rule (Step rejectsInEap) where
  sources := [⟨"24.501", "5.4.1.2.5.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectGivesKsiCases
  demands x := x.done = true
  respected := { facts := [], deed := rejectHasSelectedKsi, done := true }
  broken := { facts := [], deed := rejectHasSelectedKsi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectGivesKsi.watch : Watch rejectGivesKsi where read := fun es => onlyAbout (rejectGivesKsiCases.flatMap (·.2.2)) (networkSteps rejectsInEap .whole es)

def pendingAndAllowedShareNssrgCases : List StepCase :=
  [([nssrgInSubscription, pendingInNetwork], [], [pendingSharesValue])]

/-- With NSSRG information in the subscription, the S-NSSAIs of the pending NSSAI, if there is one, and of the new allowed NSSAI have at least one common NSSRG value. -/
abbrev pendingAndAllowedShareNssrg : Rule (Step updatesAllowedSlices) where
  sources := [⟨"24.501", "5.4.4.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pendingAndAllowedShareNssrgCases
  demands x := x.done = true
  respected := { facts := [(nssrgInSubscription, true), (pendingInNetwork, true)], deed := pendingSharesValue, done := true }
  broken := { facts := [(nssrgInSubscription, true), (pendingInNetwork, true)], deed := pendingSharesValue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingAndAllowedShareNssrg.watch : Watch pendingAndAllowedShareNssrg where read := fun es => onlyAbout (pendingAndAllowedShareNssrgCases.flatMap (·.2.2)) (networkSteps updatesAllowedSlices .whole es)

def commandMeetsDeregistrationCases : List StepCase :=
  [([sameAccessAsCommand], [], [ignoresThisCommand, goesOnDeregistering]),
   ([], [sameAccessAsCommand], [followsThisCommand, goesOnDeregistering])]

/-- When a CONFIGURATION UPDATE COMMAND comes after the UE sent a DEREGISTRATION REQUEST, the UE ignores it and goes on with the de-registration if this is for the access of the command; otherwise it goes on with both procedures. -/
abbrev commandMeetsDeregistration : Rule (Step commandAfterDeregistration) where
  sources := [⟨"24.501", "5.4.4.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase commandMeetsDeregistrationCases
  demands x := x.done = true
  respected := { facts := [(sameAccessAsCommand, true)], deed := ignoresThisCommand, done := true }
  broken := { facts := [(sameAccessAsCommand, true)], deed := ignoresThisCommand, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandMeetsDeregistration.watch : Watch commandMeetsDeregistration where read := fun es => onlyAbout (commandMeetsDeregistrationCases.flatMap (·.2.2)) (ueSteps commandAfterDeregistration .whole es)

def releasesAfterSingleDownlinkCases : List StepCase :=
  [([onlyOneDownlink], [moreDownlinkWaits], [releasesN1AfterData])]

/-- When the UE announced only a single downlink data transmission and no further uplink, the AMF releases the N1 NAS signalling connection once it has delivered the next downlink data, if nothing else waits for the UE. -/
abbrev releasesAfterSingleDownlink : Rule (Step dataAfterCiotUplink) where
  sources := [⟨"24.501", "5.4.5.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase releasesAfterSingleDownlinkCases
  demands x := x.done = true
  respected := { facts := [(onlyOneDownlink, true), (moreDownlinkWaits, false)], deed := releasesN1AfterData, done := true }
  broken := { facts := [(onlyOneDownlink, true), (moreDownlinkWaits, false)], deed := releasesN1AfterData, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterSingleDownlink.watch : Watch releasesAfterSingleDownlink where read := fun es => onlyAbout (releasesAfterSingleDownlinkCases.flatMap (·.2.2)) (networkSteps dataAfterCiotUplink .whole es)

def sorAckIndicatorsCases : List StepCase :=
  [([], [], [saysCmciSupportedByMe]),
   ([canLocalizedSnpn], [], [saysSnpnSiLsSupported])]

/-- In the acknowledgement of steering of roaming information, the UE says that the ME supports SOR-CMCI and, if it supports access to an SNPN for localized services, that it supports SOR-SNPN-SI-LS. -/
abbrev sorAckIndicators : Rule (Step sorAckSent) where
  sources := [⟨"24.501", "5.4.5.3.3"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase sorAckIndicatorsCases
  demands x := x.done = true
  respected := { facts := [], deed := saysCmciSupportedByMe, done := true }
  broken := { facts := [], deed := saysCmciSupportedByMe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAckIndicators.watch : Watch sorAckIndicators where read := fun es => onlyAbout (sorAckIndicatorsCases.flatMap (·.2.2)) (ueSteps sorAckSent .whole es)

def mayIndicateSnpnSiCases : List StepCase :=
  [([supportsCredentialsHolder], [snpnMode], [saysSnpnSiSupportedByMe])]

/-- There, a UE that supports access to an SNPN with credentials from a credentials holder and does not operate in SNPN access operation mode may say that the ME supports SOR-SNPN-SI. -/
abbrev mayIndicateSnpnSi : Rule (Step sorAckSent) where
  sources := [⟨"24.501", "5.4.5.3.3"⟩]
  strength := .may
  actors := ["UE", "ME"]
  applies x := x.inCase mayIndicateSnpnSiCases
  demands x := x.done = true
  respected := { facts := [(supportsCredentialsHolder, true), (snpnMode, false)], deed := saysSnpnSiSupportedByMe, done := true }
  broken := { facts := [(supportsCredentialsHolder, true), (snpnMode, false)], deed := saysSnpnSiSupportedByMe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIndicateSnpnSi.watch : Watch mayIndicateSnpnSi where read := fun es => onlyAbout (mayIndicateSnpnSiCases.flatMap (·.2.2)) (ueSteps sorAckSent .whole es)

end FiveG.Nas
