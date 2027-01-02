import FiveG.Security.Events

/-! The two counters with which the home network protects what it sends to a UE: CounterSoR for the steering of roaming (33.501 6.14.2.3) and CounterUPU for the update of the UE parameters (6.15.2.2). Each has its own value; the rules are the same, so an occasion about a counter is about one of the two.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## the counters of steering and of the parameters update (33.501 6.14.2.3 and 6.15.2.2) -/

def countersBelongToKausfCases : List SecurityCase :=
  [{ who := ["AUSF", "UE"], deeds := ["associates a 16-bit CounterSoR with KAUSF", "associates a 16-bit CounterUPU with KAUSF", "maintains CounterSoR for the lifetime of KAUSF", "maintains CounterUPU for the lifetime of KAUSF"] }]

/-- The AUSF and the UE tie a counter of 16 bits for each of the two services to KAUSF, and keep it as long as this key. -/
abbrev countersBelongToKausf : Rule (SecurityStep "has KAUSF and the counters of the home network") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF", "UE"]
  applies x := x.inCase countersBelongToKausfCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "associates a 16-bit CounterSoR with KAUSF", done := true }
  broken := { roles := ["AUSF"], deed := "associates a 16-bit CounterSoR with KAUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countersBelongToKausf.watch : Watch countersBelongToKausf where read := onOccasion "has KAUSF and the counters of the home network" countersBelongToKausfCases

def ueCountersStartAtZeroCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["initializes CounterSoR to 0x0000", "initializes CounterUPU to 0x0000"] }]

/-- With a new KAUSF, both counters of the UE are 0x0000. -/
abbrev ueCountersStartAtZero : Rule (SecurityStep "stores a newly derived KAUSF") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueCountersStartAtZeroCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "initializes CounterSoR to 0x0000", done := true }
  broken := { roles := ["UE"], deed := "initializes CounterSoR to 0x0000", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueCountersStartAtZero.watch : Watch ueCountersStartAtZero where read := onOccasion "stores a newly derived KAUSF" ueCountersStartAtZeroCases

def ausfCountersStartAtOneCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["it supports the control plane solution for steering of roaming"], deeds := ["initializes CounterSoR to 0x0001"] },
   { who := ["AUSF"], so := ["it supports the UE parameters update by the control plane procedure"], deeds := ["initializes CounterUPU to 0x0001"] }]

/-- Those of the AUSF are 0x0001, each where the AUSF supports the service. -/
abbrev ausfCountersStartAtOne : Rule (SecurityStep "stores a newly derived KAUSF") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfCountersStartAtOneCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("it supports the control plane solution for steering of roaming", true)], deed := "initializes CounterSoR to 0x0001", done := true }
  broken := { roles := ["AUSF"], facts := [("it supports the control plane solution for steering of roaming", true)], deed := "initializes CounterSoR to 0x0001", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfCountersStartAtOne.watch : Watch ausfCountersStartAtOne where read := onOccasion "stores a newly derived KAUSF" ausfCountersStartAtOneCases

def newKausfResumesTheServiceCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the SoR protection service was suspended for the UE"], deeds := ["resumes the SoR protection service for the UE"] },
   { who := ["AUSF"], so := ["the UPU protection service was suspended for the UE"], deeds := ["resumes the UPU protection service for the UE"] }]

/-- A service that the AUSF had suspended for this UE starts again. -/
abbrev newKausfResumesTheService : Rule (SecurityStep "stores a newly derived KAUSF") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase newKausfResumesTheServiceCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the SoR protection service was suspended for the UE", true)], deed := "resumes the SoR protection service for the UE", done := true }
  broken := { roles := ["AUSF"], facts := [("the SoR protection service was suspended for the UE", true)], deed := "resumes the SoR protection service for the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newKausfResumesTheService.watch : Watch newKausfResumesTheService where read := onOccasion "stores a newly derived KAUSF" newKausfResumesTheServiceCases

def ueStoresItsCountersCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the USIM supports 5G parameters storage", "the USIM supports 5G parameters extended storage"], deeds := ["stores the counter on the USIM"] },
   { who := ["UE"], no := ["the USIM supports 5G parameters storage"], deeds := ["stores the counter in the non-volatile memory of the ME"] },
   { who := ["UE"], no := ["the USIM supports 5G parameters extended storage"], deeds := ["stores the counter in the non-volatile memory of the ME"] }]

/-- The UE stores the counters on a USIM that supports both the 5G parameters storage and the extended one, and else in the non-volatile memory of the ME. -/
abbrev ueStoresItsCounters : Rule (SecurityStep "has CounterSoR or CounterUPU to store") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueStoresItsCountersCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the USIM supports 5G parameters storage", true), ("the USIM supports 5G parameters extended storage", true)], deed := "stores the counter on the USIM", done := true }
  broken := { roles := ["UE"], facts := [("the USIM supports 5G parameters storage", true), ("the USIM supports 5G parameters extended storage", true)], deed := "stores the counter on the USIM", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueStoresItsCounters.watch : Watch ueStoresItsCounters where read := onOccasion "has CounterSoR or CounterUPU to store" ueStoresItsCountersCases

def ausfCodeTakesItsCounterCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["uses the counter of this service to generate the code", "sends the value of the counter that it used along with the code", "increments the counter for each new computation"] },
   { who := ["AUSF"], so := ["it is the first computation with this KAUSF"], deeds := ["sets the counter to 0x0002 afterwards"] }]

/-- The AUSF uses the counter of the service for the code, and sends the value along with it. The counter goes up with each computation; after the first one it is 0x0002. -/
abbrev ausfCodeTakesItsCounter : Rule (SecurityStep "computes SoR-MAC-IAUSF or UPU-MAC-IAUSF") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase ausfCodeTakesItsCounterCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "uses the counter of this service to generate the code", done := true }
  broken := { roles := ["AUSF"], deed := "uses the counter of this service to generate the code", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfCodeTakesItsCounter.watch : Watch ausfCodeTakesItsCounter where read := onOccasion "computes SoR-MAC-IAUSF or UPU-MAC-IAUSF" ausfCodeTakesItsCounterCases

def counterZeroGivesNoCodeCases : List SecurityCase :=
  [{ who := ["AUSF", "UE"], deeds := ["uses the counter value 0x0000"] }]

/-- The value 0x0000 gives no code, neither of the AUSF nor of the UE. -/
abbrev counterZeroGivesNoCode : Rule (SecurityStep "computes a code with CounterSoR or CounterUPU") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF", "UE"]
  applies x := x.inCase counterZeroGivesNoCodeCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], deed := "uses the counter value 0x0000", done := false }
  broken := { roles := ["AUSF"], deed := "uses the counter value 0x0000", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterZeroGivesNoCode.watch : Watch counterZeroGivesNoCode where read := onOccasion "computes a code with CounterSoR or CounterUPU" counterZeroGivesNoCodeCases

def oldCounterIsRefusedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the received counter value is greater than the stored one"], deeds := ["accepts the received counter value"] }]

/-- The UE accepts only a counter that is greater than the one that it stored. -/
abbrev oldCounterIsRefused : Rule (SecurityStep "receives CounterSoR or CounterUPU with its code") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oldCounterIsRefusedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the received counter value is greater than the stored one", false)], deed := "accepts the received counter value", done := false }
  broken := { roles := ["UE"], facts := [("the received counter value is greater than the stored one", false)], deed := "accepts the received counter value", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldCounterIsRefused.watch : Watch oldCounterIsRefused where read := onOccasion "receives CounterSoR or CounterUPU with its code" oldCounterIsRefusedCases

def verifiedCounterIsStoredCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the received counter value is greater than the stored one", "the received code is verified with success"], deeds := ["stores the received counter value"] }]

/-- If the code is right, the UE stores the received value. -/
abbrev verifiedCounterIsStored : Rule (SecurityStep "receives CounterSoR or CounterUPU with its code") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase verifiedCounterIsStoredCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the received counter value is greater than the stored one", true), ("the received code is verified with success", true)], deed := "stores the received counter value", done := true }
  broken := { roles := ["UE"], facts := [("the received counter value is greater than the stored one", true), ("the received code is verified with success", true)], deed := "stores the received counter value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiedCounterIsStored.watch : Watch verifiedCounterIsStored where read := onOccasion "receives CounterSoR or CounterUPU with its code" verifiedCounterIsStoredCases

def unverifiedCounterIsNotStoredCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the received code is verified with success"], deeds := ["stores the received counter value"] }]

/-- If the code is wrong, the stored value stays as it was. -/
abbrev unverifiedCounterIsNotStored : Rule (SecurityStep "receives CounterSoR or CounterUPU with its code") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unverifiedCounterIsNotStoredCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the received code is verified with success", false)], deed := "stores the received counter value", done := false }
  broken := { roles := ["UE"], facts := [("the received code is verified with success", false)], deed := "stores the received counter value", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unverifiedCounterIsNotStored.watch : Watch unverifiedCounterIsNotStored where read := onOccasion "receives CounterSoR or CounterUPU with its code" unverifiedCounterIsNotStoredCases

def ueCodeTakesTheReceivedCounterCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["uses the counter received from the home network"] }]

/-- For its own code, the UE uses the value that came from the home network. -/
abbrev ueCodeTakesTheReceivedCounter : Rule (SecurityStep "derives SoR-MAC-IUE or UPU-MAC-IUE for an acknowledgement") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueCodeTakesTheReceivedCounterCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the counter received from the home network", done := true }
  broken := { roles := ["UE"], deed := "uses the counter received from the home network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueCodeTakesTheReceivedCounter.watch : Watch ueCodeTakesTheReceivedCounter where read := onOccasion "derives SoR-MAC-IUE or UPU-MAC-IUE for an acknowledgement" ueCodeTakesTheReceivedCounterCases

def wrappingCounterSuspendsTheServiceCases : List SecurityCase :=
  [{ who := ["AUSF"], deeds := ["suspends the protection service of this counter for the UE"] }]

/-- An AUSF whose counter is about to wrap around suspends the protection of this service for this UE. -/
abbrev wrappingCounterSuspendsTheService : Rule (SecurityStep "has CounterSoR or CounterUPU about to wrap around") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase wrappingCounterSuspendsTheServiceCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], deed := "suspends the protection service of this counter for the UE", done := true }
  broken := { roles := ["AUSF"], deed := "suspends the protection service of this counter for the UE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrappingCounterSuspendsTheService.watch : Watch wrappingCounterSuspendsTheService where read := onOccasion "has CounterSoR or CounterUPU about to wrap around" wrappingCounterSuspendsTheServiceCases

def suspendedServiceWaitsForANewKeyCases : List SecurityCase :=
  [{ who := ["AUSF"], no := ["a fresh KAUSF has been generated for the UE"], deeds := ["protects further information of this service for the UE"] }]

/-- Only a fresh KAUSF brings the service back. -/
abbrev suspendedServiceWaitsForANewKey : Rule (SecurityStep "has suspended a protection service for a UE because of its counter") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase suspendedServiceWaitsForANewKeyCases
  demands x := x.done = false
  respected := { roles := ["AUSF"], facts := [("a fresh KAUSF has been generated for the UE", false)], deed := "protects further information of this service for the UE", done := false }
  broken := { roles := ["AUSF"], facts := [("a fresh KAUSF has been generated for the UE", false)], deed := "protects further information of this service for the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedServiceWaitsForANewKey.watch : Watch suspendedServiceWaitsForANewKey where read := onOccasion "has suspended a protection service for a UE because of its counter" suspendedServiceWaitsForANewKeyCases

end FiveG.Security
