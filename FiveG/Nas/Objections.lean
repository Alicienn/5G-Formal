import FiveG.Nas.CommonAdditions
import FiveG.Nas.General.SliceAdditions
import FiveG.Nas.General.ServiceAdditions
import FiveG.Nas.Mobility.GapAdditions
import FiveG.Nas.Registration.UpdateRefusedMore

/-! What the permissions of these clauses leave out (24.501 4.6.2.8, 4.15.4, 5.3.27.3, 5.4.5.3.3, 5.5.1.3.5) -/
namespace FiveG.Nas



def noTimeValidityWithoutSupportCases : List StepCase :=
  [([], [saidTimeValidity], [addsTimeValidity])]

/-- The AMF gives no S-NSSAI time validity information to a UE that did not say that it supports it. -/
abbrev noTimeValidityWithoutSupport : Rule (Step nwGivesConfiguredNssai) where
  sources := [⟨"24.501", "4.6.2.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noTimeValidityWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(saidTimeValidity, false)], deed := addsTimeValidity, done := false }
  broken := { facts := [(saidTimeValidity, false)], deed := addsTimeValidity, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTimeValidityWithoutSupport.watch : Watch noTimeValidityWithoutSupport where read := fun es => onlyAbout (noTimeValidityWithoutSupportCases.flatMap (·.2.2)) (networkSteps nwGivesConfiguredNssai .whole es)

def noPmicWithoutSupportCases : List StepCase :=
  [([], [saidPmicSupported], [sendsPmicByUe])]

/-- The UE sends no port management information container in the modification of a PDU session at whose establishment it did not say that it supports their transfer. -/
abbrev noPmicWithoutSupport : Rule (Step portDataToSend) where
  sources := [⟨"24.501", "4.15.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noPmicWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(saidPmicSupported, false)], deed := sendsPmicByUe, done := false }
  broken := { facts := [(saidPmicSupported, false)], deed := sendsPmicByUe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPmicWithoutSupport.watch : Watch noPmicWithoutSupport where read := fun es => onlyAbout (noPmicWithoutSupportCases.flatMap (·.2.2)) (ueSteps portDataToSend .whole es)

def smfSendsNoPmicWithoutSupportCases : List StepCase :=
  [([], [saidPmicSupported], [sendsPmicByNetwork])]

/-- Nor does the SMF. -/
abbrev smfSendsNoPmicWithoutSupport : Rule (Step portDataToSend) where
  sources := [⟨"24.501", "4.15.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfSendsNoPmicWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(saidPmicSupported, false)], deed := sendsPmicByNetwork, done := false }
  broken := { facts := [(saidPmicSupported, false)], deed := sendsPmicByNetwork, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfSendsNoPmicWithoutSupport.watch : Watch smfSendsNoPmicWithoutSupport where read := fun es => onlyAbout (smfSendsNoPmicWithoutSupportCases.flatMap (·.2.2)) (networkSteps portDataToSend .whole es)

def noPagingProbabilityWithoutSupportCases : List StepCase :=
  [([], [saysLpWuspsSupported], [putsPagingProbability])]

/-- A UE that does not say that it supports LP-WUSPS assistance information does not give its paging probability. -/
abbrev noPagingProbabilityWithoutSupport : Rule (Step lpWuspsRequest) where
  sources := [⟨"24.501", "5.3.27.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noPagingProbabilityWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(saysLpWuspsSupported, false)], deed := putsPagingProbability, done := false }
  broken := { facts := [(saysLpWuspsSupported, false)], deed := putsPagingProbability, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPagingProbabilityWithoutSupport.watch : Watch noPagingProbabilityWithoutSupport where read := fun es => onlyAbout (noPagingProbabilityWithoutSupportCases.flatMap (·.2.2)) (ueSteps lpWuspsRequest .whole es)

def noSnpnSiOtherwiseCases : List StepCase :=
  [([snpnMode], [], [saysSnpnSiSupportedByMe]),
   ([], [supportsCredentialsHolder], [saysSnpnSiSupportedByMe]),
   ([], [canLocalizedSnpn], [saysSnpnSiLsSupported])]

/-- In the acknowledgement, the UE does not say that the ME supports SOR-SNPN-SI in SNPN access operation mode, or without support of access to an SNPN with credentials from a credentials holder; nor that it supports SOR-SNPN-SI-LS without support of access to an SNPN for localized services. -/
abbrev noSnpnSiOtherwise : Rule (Step sorAckSent) where
  sources := [⟨"24.501", "5.4.5.3.3"⟩]
  strength := .must
  actors := ["UE", "ME"]
  applies x := x.inCase noSnpnSiOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(snpnMode, true)], deed := saysSnpnSiSupportedByMe, done := false }
  broken := { facts := [(snpnMode, true)], deed := saysSnpnSiSupportedByMe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSnpnSiOtherwise.watch : Watch noSnpnSiOtherwise where read := fun es => onlyAbout (noSnpnSiOtherwiseCases.flatMap (·.2.2)) (ueSteps sorAckSent .whole es)

def noReturnRangeOtherwiseCases : List StepCase :=
  [([forUpdate], [disasterEndedHere], [givesReturnRangeInReject])]

/-- Rejecting an update for another reason than a disaster condition that no longer applies at the location of a UE supporting MINT, the network gives no disaster return wait range. -/
abbrev noReturnRangeOtherwise : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noReturnRangeOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (disasterEndedHere, false)], deed := givesReturnRangeInReject, done := false }
  broken := { facts := [(forUpdate, true), (disasterEndedHere, false)], deed := givesReturnRangeInReject, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReturnRangeOtherwise.watch : Watch noReturnRangeOtherwise where read := fun es => onlyAbout (noReturnRangeOtherwiseCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

end FiveG.Nas
