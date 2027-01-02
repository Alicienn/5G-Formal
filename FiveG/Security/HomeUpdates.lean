import FiveG.Security.Events

/-! What the home network sends to a UE through a serving network that it does not trust: the Steering of Roaming Information (33.501 6.14) and the update of the UE parameters, UPU (6.15). The AUSF protects both with KAUSF and a counter, and the UE may have to acknowledge.
`SoR-MAC-IAUSF` and `UPU-MAC-IAUSF` are the codes of the AUSF, `SoR-MAC-IUE` and `UPU-MAC-IUE` those of the UE, and `SoR-XMAC-IUE` and `UPU-XMAC-IUE` what the UDM expects from the UE.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## steering of roaming: the home network prepares (33.501 6.14.1 and 6.14.2) -/

def latestKausfServesTheHomeCases : List SecurityCase :=
  [{ who := ["AUSF"], so := ["the HPLMN supports the control plane solution for steering of roaming"], deeds := ["stores the latest KAUSF"] },
   { who := ["AUSF"], so := ["the UDM supports the control plane procedure for the UE parameters update"], deeds := ["stores the latest KAUSF"] }]

/-- Where the home network steers roaming or updates UE parameters over the control plane, the AUSF stores the KAUSF of the latest primary authentication. -/
abbrev latestKausfServesTheHome : Rule (SecurityStep "has completed the latest primary authentication of a UE") where
  sources := [⟨"33.501", "6.14.1"⟩, ⟨"33.501", "6.15.1"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.inCase latestKausfServesTheHomeCases
  demands x := x.done = true
  respected := { roles := ["AUSF"], facts := [("the HPLMN supports the control plane solution for steering of roaming", true)], deed := "stores the latest KAUSF", done := true }
  broken := { roles := ["AUSF"], facts := [("the HPLMN supports the control plane solution for steering of roaming", true)], deed := "stores the latest KAUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def latestKausfServesTheHome.watch : Watch latestKausfServesTheHome where read := onOccasion "has completed the latest primary authentication of a UE" latestKausfServesTheHomeCases

def steeringListHasOneContentCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["includes a list of preferred PLMN/access technology combinations, a secured packet or the indication that no change is needed"] }]

/-- A Steering List is a list of preferred networks with access technologies, a secured packet, or the indication that the list in the UE needs no change. -/
abbrev steeringListHasOneContent : Rule (SecurityStep "forms a Steering List") where
  sources := [⟨"33.501", "6.14.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase steeringListHasOneContentCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "includes a list of preferred PLMN/access technology combinations, a secured packet or the indication that no change is needed", done := true }
  broken := { roles := ["UDM"], deed := "includes a list of preferred PLMN/access technology combinations, a secured packet or the indication that no change is needed", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringListHasOneContent.watch : Watch steeringListHasOneContent where read := onOccasion "forms a Steering List" steeringListHasOneContentCases

def visitedAmfRegistersTheUeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["executes the registration procedure of 23.502", "executes a primary authentication of the UE", "registers the access with the UDM by Nudm_UECM_Registration", "requests the Access and Mobility Subscription data from the UDM by Nudm_SDM_Get"] },
   { who := ["AMF"], so := ["the authentication is successful"], deeds := ["initiates the NAS SMC procedure"] }]

/-- Steering during a registration sits in the normal procedure of 23.502: after the request of the UE, the AMF has it authenticated, then sets up NAS security, registers with the UDM and asks it for the subscription data. -/
abbrev visitedAmfRegistersTheUe : Rule (SecurityStep "registers a UE as the AMF of a VPLMN, in the procedure that steers roaming") where
  sources := [⟨"33.501", "6.14.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase visitedAmfRegistersTheUeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "executes the registration procedure of 23.502", done := true }
  broken := { roles := ["AMF"], deed := "executes the registration procedure of 23.502", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedAmfRegistersTheUe.watch : Watch visitedAmfRegistersTheUe where read := onOccasion "registers a UE as the AMF of a VPLMN, in the procedure that steers roaming" visitedAmfRegistersTheUeCases

def udmObtainsTheSteeringListCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["obtains a list of preferred PLMN/access technology combinations or a secured packet as in 23.122"] }]

/-- The UDM obtains the list of preferred networks, or a secured packet, as 23.122 has it. -/
abbrev udmObtainsTheSteeringList : Rule (SecurityStep "has decided to send Steering of Roaming Information during a registration") where
  sources := [⟨"33.501", "6.14.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmObtainsTheSteeringListCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "obtains a list of preferred PLMN/access technology combinations or a secured packet as in 23.122", done := true }
  broken := { roles := ["UDM"], deed := "obtains a list of preferred PLMN/access technology combinations or a secured packet as in 23.122", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmObtainsTheSteeringList.watch : Watch udmObtainsTheSteeringList where read := onOccasion "has decided to send Steering of Roaming Information during a registration" udmObtainsTheSteeringListCases

def udmMayObtainMoreSteeringCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["obtains additional SoR information"] }]

/-- It may obtain additional SoR information with it, such as the SOR-CMCI and the indicator that has the ME store it. -/
abbrev udmMayObtainMoreSteering : Rule (SecurityStep "has decided to send Steering of Roaming Information during a registration") where
  sources := [⟨"33.501", "6.14.2.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayObtainMoreSteeringCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "obtains additional SoR information", done := true }
  broken := { roles := ["UDM"], deed := "obtains additional SoR information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayObtainMoreSteering.watch : Watch udmMayObtainMoreSteering where read := onOccasion "has decided to send Steering of Roaming Information during a registration" udmMayObtainMoreSteeringCases

def steeringMayBeLeftOutCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the UE is configured not to expect Steering of Roaming Information at initial registration", "no change of the Operator Controlled PLMN Selector list stored in the UE is needed"], deeds := ["leaves the Steering of Roaming Information out of the response"] }]

/-- The UDM may leave the information out when the UE is configured not to expect it at initial registration and its list needs no change. -/
abbrev steeringMayBeLeftOut : Rule (SecurityStep "answers a Nudm_SDM_Get during an initial registration in a VPLMN") where
  sources := [⟨"33.501", "6.14.2.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase steeringMayBeLeftOutCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the UE is configured not to expect Steering of Roaming Information at initial registration", true), ("no change of the Operator Controlled PLMN Selector list stored in the UE is needed", true)], deed := "leaves the Steering of Roaming Information out of the response", done := true }
  broken := { roles := ["UDM"], facts := [("the UE is configured not to expect Steering of Roaming Information at initial registration", true), ("no change of the Operator Controlled PLMN Selector list stored in the UE is needed", true)], deed := "leaves the Steering of Roaming Information out of the response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringMayBeLeftOut.watch : Watch steeringMayBeLeftOut where read := onOccasion "answers a Nudm_SDM_Get during an initial registration in a VPLMN" steeringMayBeLeftOutCases

def udmHasTheSteeringProtectedCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["invokes Nausf_SoRProtection to get SoR-MAC-IAUSF and CounterSoR", "selects the AUSF that holds the latest KAUSF of the UE", "includes the ACK Indication in the request"] }]

/-- The UDM has the AUSF protect the information, with the ACK Indication in the request: it gets the code and the counter back. It selects the AUSF that holds the latest KAUSF of the UE. -/
abbrev udmHasTheSteeringProtected : Rule (SecurityStep "needs the protection of Steering of Roaming Information") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmHasTheSteeringProtectedCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "invokes Nausf_SoRProtection to get SoR-MAC-IAUSF and CounterSoR", done := true }
  broken := { roles := ["UDM"], deed := "invokes Nausf_SoRProtection to get SoR-MAC-IAUSF and CounterSoR", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmHasTheSteeringProtected.watch : Watch udmHasTheSteeringProtected where read := onOccasion "needs the protection of Steering of Roaming Information" udmHasTheSteeringProtectedCases

def udmAsksForTheExpectedSteeringCodeCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the HPLMN decided that the UE is to acknowledge"], deeds := ["sets the ACK Indication to signal that it needs SoR-XMAC-IUE"] }]

/-- If the UE is to acknowledge, the ACK Indication says that the UDM needs SoR-XMAC-IUE as well. -/
abbrev udmAsksForTheExpectedSteeringCode : Rule (SecurityStep "needs the protection of Steering of Roaming Information") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmAsksForTheExpectedSteeringCodeCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the HPLMN decided that the UE is to acknowledge", true)], deed := "sets the ACK Indication to signal that it needs SoR-XMAC-IUE", done := true }
  broken := { roles := ["UDM"], facts := [("the HPLMN decided that the UE is to acknowledge", true)], deed := "sets the ACK Indication to signal that it needs SoR-XMAC-IUE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmAsksForTheExpectedSteeringCode.watch : Watch udmAsksForTheExpectedSteeringCode where read := onOccasion "needs the protection of Steering of Roaming Information" udmAsksForTheExpectedSteeringCodeCases

def noExpectedSteeringCodeWithoutAckCases : List SecurityCase :=
  [{ who := ["UDM"], no := ["the HPLMN decided that the UE is to acknowledge"], deeds := ["sets the ACK Indication to signal that it needs SoR-XMAC-IUE"] }]

/-- Otherwise it does not say so. -/
abbrev noExpectedSteeringCodeWithoutAck : Rule (SecurityStep "needs the protection of Steering of Roaming Information") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase noExpectedSteeringCodeWithoutAckCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the HPLMN decided that the UE is to acknowledge", false)], deed := "sets the ACK Indication to signal that it needs SoR-XMAC-IUE", done := false }
  broken := { roles := ["UDM"], facts := [("the HPLMN decided that the UE is to acknowledge", false)], deed := "sets the ACK Indication to signal that it needs SoR-XMAC-IUE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noExpectedSteeringCodeWithoutAck.watch : Watch noExpectedSteeringCodeWithoutAck where read := onOccasion "needs the protection of Steering of Roaming Information" noExpectedSteeringCodeWithoutAckCases

def steeringContentMayBeProtectedCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the UE is registered already"], deeds := ["includes the list of preferred PLMN/access technology combinations in the request", "includes a secured packet in the request"] },
   { who := ["UDM"], so := ["the UE is registered already", "the AMF supports the SoR transparent container"], deeds := ["includes the SoR transparent container in the request"] }]

/-- After a registration, the request may also hold the list of preferred networks or a secured packet, or the SoR transparent container when the AMF supports it. -/
abbrev steeringContentMayBeProtected : Rule (SecurityStep "needs the protection of Steering of Roaming Information") where
  sources := [⟨"33.501", "6.14.2.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase steeringContentMayBeProtectedCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the UE is registered already", true)], deed := "includes the list of preferred PLMN/access technology combinations in the request", done := true }
  broken := { roles := ["UDM"], facts := [("the UE is registered already", true)], deed := "includes the list of preferred PLMN/access technology combinations in the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringContentMayBeProtected.watch : Watch steeringContentMayBeProtected where read := onOccasion "needs the protection of Steering of Roaming Information" steeringContentMayBeProtectedCases

def steeringContainerNeedsTheAmfCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the UE is registered already"], no := ["the AMF supports the SoR transparent container"], deeds := ["includes the SoR transparent container in the request"] }]

/-- Without this support of the AMF, the request holds no SoR transparent container. -/
abbrev steeringContainerNeedsTheAmf : Rule (SecurityStep "needs the protection of Steering of Roaming Information") where
  sources := [⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase steeringContainerNeedsTheAmfCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the UE is registered already", true), ("the AMF supports the SoR transparent container", false)], deed := "includes the SoR transparent container in the request", done := false }
  broken := { roles := ["UDM"], facts := [("the UE is registered already", true), ("the AMF supports the SoR transparent container", false)], deed := "includes the SoR transparent container in the request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringContainerNeedsTheAmf.watch : Watch steeringContainerNeedsTheAmf where read := onOccasion "needs the protection of Steering of Roaming Information" steeringContainerNeedsTheAmfCases

def steeringGoesByNotificationCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["invokes Nudm_SDM_Notification"] }]

/-- Once the UE is registered, the UDM sends the information by the notification of the subscription data. -/
abbrev steeringGoesByNotification : Rule (SecurityStep "has decided to tell a registered UE changed Steering of Roaming Information") where
  sources := [⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase steeringGoesByNotificationCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "invokes Nudm_SDM_Notification", done := true }
  broken := { roles := ["UDM"], deed := "invokes Nudm_SDM_Notification", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringGoesByNotification.watch : Watch steeringGoesByNotification where read := onOccasion "has decided to tell a registered UE changed Steering of Roaming Information" steeringGoesByNotificationCases

def steeringTakesTheRightServiceCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["it is during a registration"], deeds := ["sends it in the response to Nudm_SDM_Get"] },
   { who := ["UDM"], so := ["it is after the registration"], deeds := ["sends it in Nudm_SDM_Notification"] }]

/-- During a registration the information is in the answer to the AMF, after it in a notification. -/
abbrev steeringTakesTheRightService : Rule (SecurityStep "sends the protected Steering of Roaming Information to the AMF") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase steeringTakesTheRightServiceCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("it is during a registration", true)], deed := "sends it in the response to Nudm_SDM_Get", done := true }
  broken := { roles := ["UDM"], facts := [("it is during a registration", true)], deed := "sends it in the response to Nudm_SDM_Get", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringTakesTheRightService.watch : Watch steeringTakesTheRightService where read := onOccasion "sends the protected Steering of Roaming Information to the AMF" steeringTakesTheRightServiceCases

def steeringSuitsTheAmfCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the AMF supports the SoR transparent container"], deeds := ["includes the SoR transparent container"] },
   { who := ["UDM"], no := ["the AMF supports the SoR transparent container"], deeds := ["includes the ACK Indication as an individual IE", "includes SoR-MAC-IAUSF as an individual IE", "includes CounterSoR as an individual IE"] },
   { who := ["UDM"], so := ["there is a list or a secured packet"], no := ["the AMF supports the SoR transparent container"], deeds := ["includes the list of preferred PLMN/access technology combinations or the secured packet as an individual IE"] }]

/-- An AMF that supports the SoR transparent container gets one. Another AMF gets the ACK Indication, the code and the counter one by one, and the list or the secured packet if there is one. -/
abbrev steeringSuitsTheAmf : Rule (SecurityStep "sends the protected Steering of Roaming Information to the AMF") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase steeringSuitsTheAmfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the AMF supports the SoR transparent container", true)], deed := "includes the SoR transparent container", done := true }
  broken := { roles := ["UDM"], facts := [("the AMF supports the SoR transparent container", true)], deed := "includes the SoR transparent container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringSuitsTheAmf.watch : Watch steeringSuitsTheAmf where read := onOccasion "sends the protected Steering of Roaming Information to the AMF" steeringSuitsTheAmfCases

def expectedSteeringCodeIsStoredCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["it requests an acknowledgement"], deeds := ["stores SoR-XMAC-IUE temporarily"] }]

/-- A UDM that asks for an acknowledgement stores SoR-XMAC-IUE for the time being. -/
abbrev expectedSteeringCodeIsStored : Rule (SecurityStep "sends the protected Steering of Roaming Information to the AMF") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase expectedSteeringCodeIsStoredCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("it requests an acknowledgement", true)], deed := "stores SoR-XMAC-IUE temporarily", done := true }
  broken := { roles := ["UDM"], facts := [("it requests an acknowledgement", true)], deed := "stores SoR-XMAC-IUE temporarily", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expectedSteeringCodeIsStored.watch : Watch expectedSteeringCodeIsStored where read := onOccasion "sends the protected Steering of Roaming Information to the AMF" expectedSteeringCodeIsStoredCases

/-! ## steering of roaming: the UE checks and acknowledges (33.501 6.14.2.1 and 6.14.2.2) -/

def amfPassesTheSteeringContainerCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the SoR transparent container is in the message"], deeds := ["sends the UE the received SoR transparent container"] },
   { who := ["AMF"], no := ["the SoR transparent container is in the message"], deeds := ["constructs the SoR transparent container with the SoR header as in 24.501 9.11.3.51", "bases the SoR header on the ACK Indication and the Steering List received from the UDM", "includes the received SoR-MAC-IAUSF and CounterSoR in the constructed container", "sends the UE the constructed SoR transparent container"] }]

/-- The AMF gives the UE the container as it came. From individual elements it builds one, with the SoR header, the list or the secured packet, the code and the counter. -/
abbrev amfPassesTheSteeringContainer : Rule (SecurityStep "receives Steering of Roaming Information from the UDM") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfPassesTheSteeringContainerCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the SoR transparent container is in the message", true)], deed := "sends the UE the received SoR transparent container", done := true }
  broken := { roles := ["AMF"], facts := [("the SoR transparent container is in the message", true)], deed := "sends the UE the received SoR transparent container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfPassesTheSteeringContainer.watch : Watch amfPassesTheSteeringContainer where read := onOccasion "receives Steering of Roaming Information from the UDM" amfPassesTheSteeringContainerCases

def steeringTakesTheRightNasMessageCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it is during a registration"], deeds := ["sends the container in the Registration Accept"] },
   { who := ["AMF"], so := ["it is after the registration"], deeds := ["sends the container in a DL NAS Transport"] }]

/-- The container goes in the Registration Accept during a registration, and in a DL NAS Transport after it. -/
abbrev steeringTakesTheRightNasMessage : Rule (SecurityStep "receives Steering of Roaming Information from the UDM") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase steeringTakesTheRightNasMessageCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it is during a registration", true)], deed := "sends the container in the Registration Accept", done := true }
  broken := { roles := ["AMF"], facts := [("it is during a registration", true)], deed := "sends the container in the Registration Accept", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringTakesTheRightNasMessage.watch : Watch steeringTakesTheRightNasMessage where read := onOccasion "receives Steering of Roaming Information from the UDM" steeringTakesTheRightNasMessageCases

def ueVerifiesTheSteeringCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["calculates SoR-MAC-IAUSF as in A.17 on the received container, CounterSoR and the SoR header included", "verifies whether the result matches the received SoR-MAC-IAUSF"] }]

/-- The UE calculates the code as the AUSF does, over the container with its counter and its header, and compares it with the one received. -/
abbrev ueVerifiesTheSteering : Rule (SecurityStep "receives a SoR transparent container") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueVerifiesTheSteeringCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "calculates SoR-MAC-IAUSF as in A.17 on the received container, CounterSoR and the SoR header included", done := true }
  broken := { roles := ["UE"], deed := "calculates SoR-MAC-IAUSF as in A.17 on the received container, CounterSoR and the SoR header included", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueVerifiesTheSteering.watch : Watch ueVerifiesTheSteering where read := onOccasion "receives a SoR transparent container" ueVerifiesTheSteeringCases

def steeringOutcomeIsInStageTwoCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it is during a registration"], deeds := ["behaves as in 23.122 for the outcome of the verification"] }]

/-- What the UE does with the outcome of this check is in 23.122. -/
abbrev steeringOutcomeIsInStageTwo : Rule (SecurityStep "receives a SoR transparent container") where
  sources := [⟨"33.501", "6.14.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase steeringOutcomeIsInStageTwoCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is during a registration", true)], deed := "behaves as in 23.122 for the outcome of the verification", done := true }
  broken := { roles := ["UE"], facts := [("it is during a registration", true)], deed := "behaves as in 23.122 for the outcome of the verification", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringOutcomeIsInStageTwo.watch : Watch steeringOutcomeIsInStageTwo where read := onOccasion "receives a SoR transparent container" steeringOutcomeIsInStageTwoCases

def ueAcknowledgesTheSteeringCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the UDM has requested an acknowledgement", "SoR-MAC-IAUSF is verified with success"], deeds := ["generates SoR-MAC-IUE as in A.18", "sends SoR-MAC-IUE in a SoR transparent container"] },
   { who := ["UE"], so := ["the UDM has requested an acknowledgement", "SoR-MAC-IAUSF is verified with success", "it is during a registration"], deeds := ["sends the Registration Complete with this container"] },
   { who := ["UE"], so := ["the UDM has requested an acknowledgement", "SoR-MAC-IAUSF is verified with success", "it is after the registration"], deeds := ["sends a UL NAS Transport with this container"] }]

/-- If the UDM asked for it and the code is right, the UE generates SoR-MAC-IUE as in A.18, and sends it in a container, with the Registration Complete during a registration and with a UL NAS Transport after it. -/
abbrev ueAcknowledgesTheSteering : Rule (SecurityStep "receives a SoR transparent container") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAcknowledgesTheSteeringCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the UDM has requested an acknowledgement", true), ("SoR-MAC-IAUSF is verified with success", true)], deed := "generates SoR-MAC-IUE as in A.18", done := true }
  broken := { roles := ["UE"], facts := [("the UDM has requested an acknowledgement", true), ("SoR-MAC-IAUSF is verified with success", true)], deed := "generates SoR-MAC-IUE as in A.18", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAcknowledgesTheSteering.watch : Watch ueAcknowledgesTheSteering where read := onOccasion "receives a SoR transparent container" ueAcknowledgesTheSteeringCases

def steeringIsNotAcknowledgedOtherwiseCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the UDM has requested an acknowledgement"], deeds := ["sends SoR-MAC-IUE in a SoR transparent container"] },
   { who := ["UE"], no := ["SoR-MAC-IAUSF is verified with success"], deeds := ["sends SoR-MAC-IUE in a SoR transparent container"] }]

/-- There is no SoR-MAC-IUE when nobody asked for it, nor after a failed check. -/
abbrev steeringIsNotAcknowledgedOtherwise : Rule (SecurityStep "receives a SoR transparent container") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase steeringIsNotAcknowledgedOtherwiseCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the UDM has requested an acknowledgement", false)], deed := "sends SoR-MAC-IUE in a SoR transparent container", done := false }
  broken := { roles := ["UE"], facts := [("the UDM has requested an acknowledgement", false)], deed := "sends SoR-MAC-IUE in a SoR transparent container", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringIsNotAcknowledgedOtherwise.watch : Watch steeringIsNotAcknowledgedOtherwise where read := onOccasion "receives a SoR transparent container" steeringIsNotAcknowledgedOtherwiseCases

def amfReturnsTheSteeringCodeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the UDM a Nudm_SDM_Info request"] },
   { who := ["AMF"], so := ["the answer has a SoR transparent container with SoR-MAC-IUE", "it supports the SoR transparent container"], deeds := ["includes the received SoR transparent container in the request"] },
   { who := ["AMF"], so := ["the answer has a SoR transparent container with SoR-MAC-IUE"], no := ["it supports the SoR transparent container"], deeds := ["includes the SoR-MAC-IUE of the container in the request"] }]

/-- The AMF sends the UDM a Nudm_SDM_Info request. In it goes the container that holds SoR-MAC-IUE, if the AMF supports that, and else SoR-MAC-IUE alone. -/
abbrev amfReturnsTheSteeringCode : Rule (SecurityStep "has the answer of a UE to Steering of Roaming Information") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfReturnsTheSteeringCodeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the UDM a Nudm_SDM_Info request", done := true }
  broken := { roles := ["AMF"], deed := "sends the UDM a Nudm_SDM_Info request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfReturnsTheSteeringCode.watch : Watch amfReturnsTheSteeringCode where read := onOccasion "has the answer of a UE to Steering of Roaming Information" amfReturnsTheSteeringCodeCases

def udmComparesTheSteeringCodeCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the HPLMN indicated that the UE is to acknowledge"], deeds := ["compares the received SoR-MAC-IUE with the stored SoR-XMAC-IUE"] }]

/-- A UDM that asked for an acknowledgement compares the code of the UE with the one that it stored. -/
abbrev udmComparesTheSteeringCode : Rule (SecurityStep "receives SoR-MAC-IUE") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.14.2.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmComparesTheSteeringCodeCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the HPLMN indicated that the UE is to acknowledge", true)], deed := "compares the received SoR-MAC-IUE with the stored SoR-XMAC-IUE", done := true }
  broken := { roles := ["UDM"], facts := [("the HPLMN indicated that the UE is to acknowledge", true)], deed := "compares the received SoR-MAC-IUE with the stored SoR-XMAC-IUE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmComparesTheSteeringCode.watch : Watch udmComparesTheSteeringCode where read := onOccasion "receives SoR-MAC-IUE" udmComparesTheSteeringCodeCases

def counterMayBeRefreshedCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["it supports home triggered authentication"], deeds := ["triggers a primary authentication to refresh the counter"] }]

/-- A UDM with home triggered authentication may, by its policy and the value of the counter, have the UE authenticated again so that the counter starts anew. -/
abbrev counterMayBeRefreshed : Rule (SecurityStep "has received CounterSoR or CounterUPU from the AUSF") where
  sources := [⟨"33.501", "6.14.2.1"⟩, ⟨"33.501", "6.15.2.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase counterMayBeRefreshedCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("it supports home triggered authentication", true)], deed := "triggers a primary authentication to refresh the counter", done := true }
  broken := { roles := ["UDM"], facts := [("it supports home triggered authentication", true)], deed := "triggers a primary authentication to refresh the counter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterMayBeRefreshed.watch : Watch counterMayBeRefreshed where read := onOccasion "has received CounterSoR or CounterUPU from the AUSF" counterMayBeRefreshedCases

/-! ## update of the UE parameters: the home network prepares (33.501 6.15.2.1) -/

def updateMayComeAtAnyTimeCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the UE has been authenticated and registered with success"], deeds := ["performs a UE parameters update"] }]

/-- The UDM may update the parameters whenever the UE is authenticated and registered. -/
abbrev updateMayComeAtAnyTime : Rule (SecurityStep "wants to update the parameters of a UE") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase updateMayComeAtAnyTimeCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the UE has been authenticated and registered with success", true)], deed := "performs a UE parameters update", done := true }
  broken := { roles := ["UDM"], facts := [("the UE has been authenticated and registered with success", true)], deed := "performs a UE parameters update", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMayComeAtAnyTime.watch : Watch updateMayComeAtAnyTime where read := onOccasion "wants to update the parameters of a UE" updateMayComeAtAnyTimeCases

def updateWaitsForTheRegistrationCases : List SecurityCase :=
  [{ who := ["UDM"], no := ["the UE has been authenticated and registered with success"], deeds := ["performs a UE parameters update"] }]

/-- It does not do so before. -/
abbrev updateWaitsForTheRegistration : Rule (SecurityStep "wants to update the parameters of a UE") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase updateWaitsForTheRegistrationCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the UE has been authenticated and registered with success", false)], deed := "performs a UE parameters update", done := false }
  broken := { roles := ["UDM"], facts := [("the UE has been authenticated and registered with success", false)], deed := "performs a UE parameters update", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateWaitsForTheRegistration.watch : Watch updateWaitsForTheRegistration where read := onOccasion "wants to update the parameters of a UE" updateWaitsForTheRegistrationCases

def usimParametersAreInASecuredPacketCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["a parameter is for the USIM"], deeds := ["protects the parameters for the USIM by a secured packet as in 31.115", "includes the parameters protected by the secured packet"] },
   { who := ["UDM"], so := ["a parameter is for the ME"], deeds := ["includes the parameters for the ME"] }]

/-- Parameters that end in the USIM are protected by a secured packet of 31.115. The data hold this packet, and the parameters that end in the ME. -/
abbrev usimParametersAreInASecuredPacket : Rule (SecurityStep "prepares the UE Parameters Update Data") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase usimParametersAreInASecuredPacketCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("a parameter is for the USIM", true)], deed := "protects the parameters for the USIM by a secured packet as in 31.115", done := true }
  broken := { roles := ["UDM"], facts := [("a parameter is for the USIM", true)], deed := "protects the parameters for the USIM by a secured packet as in 31.115", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimParametersAreInASecuredPacket.watch : Watch usimParametersAreInASecuredPacket where read := onOccasion "prepares the UE Parameters Update Data" usimParametersAreInASecuredPacketCases

def upuHeaderMayBeProtectedCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["it supports UPU header protection", "the UE told that it supports UPU header protection"], no := ["the capability of the UE on UPU header protection is unknown"], deeds := ["includes the UPU header information"] }]

/-- If the UDM supports the protection of the UPU header, and the UE told before that it does too, the data may hold the header information. -/
abbrev upuHeaderMayBeProtected : Rule (SecurityStep "prepares the UE Parameters Update Data") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase upuHeaderMayBeProtectedCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("it supports UPU header protection", true), ("the UE told that it supports UPU header protection", true), ("the capability of the UE on UPU header protection is unknown", false)], deed := "includes the UPU header information", done := true }
  broken := { roles := ["UDM"], facts := [("it supports UPU header protection", true), ("the UE told that it supports UPU header protection", true), ("the capability of the UE on UPU header protection is unknown", false)], deed := "includes the UPU header information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upuHeaderMayBeProtected.watch : Watch upuHeaderMayBeProtected where read := onOccasion "prepares the UE Parameters Update Data" upuHeaderMayBeProtectedCases

def upuHeaderNeedsAKnownCapabilityCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["it supports UPU header protection", "the capability of the UE on UPU header protection is unknown"], deeds := ["includes the UPU header information"] }]

/-- As long as the capability of the UE is unknown, the header information stays out. -/
abbrev upuHeaderNeedsAKnownCapability : Rule (SecurityStep "prepares the UE Parameters Update Data") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase upuHeaderNeedsAKnownCapabilityCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("it supports UPU header protection", true), ("the capability of the UE on UPU header protection is unknown", true)], deed := "includes the UPU header information", done := false }
  broken := { roles := ["UDM"], facts := [("it supports UPU header protection", true), ("the capability of the UE on UPU header protection is unknown", true)], deed := "includes the UPU header information", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upuHeaderNeedsAKnownCapability.watch : Watch upuHeaderNeedsAKnownCapability where read := onOccasion "prepares the UE Parameters Update Data" upuHeaderNeedsAKnownCapabilityCases

def unknownCapabilityIsAskedForCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["it supports UPU header protection", "the capability of the UE on UPU header protection is unknown"], deeds := ["requires the UE to send an acknowledgement"] }]

/-- In that case the UDM asks for an acknowledgement, in which the UE can tell it. -/
abbrev unknownCapabilityIsAskedFor : Rule (SecurityStep "prepares the UE Parameters Update Data") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase unknownCapabilityIsAskedForCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("it supports UPU header protection", true), ("the capability of the UE on UPU header protection is unknown", true)], deed := "requires the UE to send an acknowledgement", done := true }
  broken := { roles := ["UDM"], facts := [("it supports UPU header protection", true), ("the capability of the UE on UPU header protection is unknown", true)], deed := "requires the UE to send an acknowledgement", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownCapabilityIsAskedFor.watch : Watch unknownCapabilityIsAskedFor where read := onOccasion "prepares the UE Parameters Update Data" unknownCapabilityIsAskedForCases

def udmHasTheUpdateProtectedCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["invokes Nausf_UPUProtection with the UPU Data to get UPU-MAC-IAUSF and CounterUPU", "selects the AUSF that holds the latest KAUSF of the UE"] }]

/-- The UDM has the AUSF that holds the latest KAUSF of the UE protect the data, and gets the code and the counter back. -/
abbrev udmHasTheUpdateProtected : Rule (SecurityStep "needs the protection of UE Parameters Update Data") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmHasTheUpdateProtectedCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "invokes Nausf_UPUProtection with the UPU Data to get UPU-MAC-IAUSF and CounterUPU", done := true }
  broken := { roles := ["UDM"], deed := "invokes Nausf_UPUProtection with the UPU Data to get UPU-MAC-IAUSF and CounterUPU", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmHasTheUpdateProtected.watch : Watch udmHasTheUpdateProtected where read := onOccasion "needs the protection of UE Parameters Update Data" udmHasTheUpdateProtectedCases

def udmAsksForTheExpectedUpdateCodeCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the UDM decided that the UE is to acknowledge"], deeds := ["includes the ACK Indication in the request"] }]

/-- If the UE is to acknowledge, the request holds the ACK Indication, which says that the UDM needs UPU-XMAC-IUE as well. -/
abbrev udmAsksForTheExpectedUpdateCode : Rule (SecurityStep "needs the protection of UE Parameters Update Data") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmAsksForTheExpectedUpdateCodeCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the UDM decided that the UE is to acknowledge", true)], deed := "includes the ACK Indication in the request", done := true }
  broken := { roles := ["UDM"], facts := [("the UDM decided that the UE is to acknowledge", true)], deed := "includes the ACK Indication in the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmAsksForTheExpectedUpdateCode.watch : Watch udmAsksForTheExpectedUpdateCode where read := onOccasion "needs the protection of UE Parameters Update Data" udmAsksForTheExpectedUpdateCodeCases

def noExpectedUpdateCodeWithoutAckCases : List SecurityCase :=
  [{ who := ["UDM"], no := ["the UDM decided that the UE is to acknowledge"], deeds := ["includes the ACK Indication in the request"] }]

/-- Otherwise the indication is not there. -/
abbrev noExpectedUpdateCodeWithoutAck : Rule (SecurityStep "needs the protection of UE Parameters Update Data") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase noExpectedUpdateCodeWithoutAckCases
  demands x := x.done = false
  respected := { roles := ["UDM"], facts := [("the UDM decided that the UE is to acknowledge", false)], deed := "includes the ACK Indication in the request", done := false }
  broken := { roles := ["UDM"], facts := [("the UDM decided that the UE is to acknowledge", false)], deed := "includes the ACK Indication in the request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noExpectedUpdateCodeWithoutAck.watch : Watch noExpectedUpdateCodeWithoutAck where read := onOccasion "needs the protection of UE Parameters Update Data" noExpectedUpdateCodeWithoutAckCases

def updateSuitsTheAmfCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["sends it in Nudm_SDM_Notification"] },
   { who := ["UDM"], so := ["the AMF supports the UPU transparent container"], deeds := ["includes the UPU transparent container"] },
   { who := ["UDM"], no := ["the AMF supports the UPU transparent container"], deeds := ["includes the UE Parameters Update Data as an individual IE", "includes UPU-MAC-IAUSF as an individual IE", "includes CounterUPU as an individual IE"] }]

/-- The notification to the AMF holds the UPU transparent container if the AMF supports it, and else the data, the code and the counter one by one. -/
abbrev updateSuitsTheAmf : Rule (SecurityStep "sends the protected UE Parameters Update Data to the AMF") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase updateSuitsTheAmfCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "sends it in Nudm_SDM_Notification", done := true }
  broken := { roles := ["UDM"], deed := "sends it in Nudm_SDM_Notification", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateSuitsTheAmf.watch : Watch updateSuitsTheAmf where read := onOccasion "sends the protected UE Parameters Update Data to the AMF" updateSuitsTheAmfCases

def expectedUpdateCodeIsStoredCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["it requests an acknowledgement"], deeds := ["stores UPU-XMAC-IUE temporarily"] }]

/-- A UDM that asks for an acknowledgement stores UPU-XMAC-IUE for the time being. -/
abbrev expectedUpdateCodeIsStored : Rule (SecurityStep "sends the protected UE Parameters Update Data to the AMF") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase expectedUpdateCodeIsStoredCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("it requests an acknowledgement", true)], deed := "stores UPU-XMAC-IUE temporarily", done := true }
  broken := { roles := ["UDM"], facts := [("it requests an acknowledgement", true)], deed := "stores UPU-XMAC-IUE temporarily", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expectedUpdateCodeIsStored.watch : Watch expectedUpdateCodeIsStored where read := onOccasion "sends the protected UE Parameters Update Data to the AMF" expectedUpdateCodeIsStoredCases

/-! ## update of the UE parameters: the UE checks and acknowledges (33.501 6.15.2.1) -/

def amfPassesTheUpdateCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the UE a DL NAS Transport"] },
   { who := ["AMF"], so := ["the UPU transparent container is in the message"], deeds := ["includes the received UPU transparent container in the DL NAS Transport"] },
   { who := ["AMF"], no := ["the UPU transparent container is in the message"], deeds := ["constructs a UPU transparent container for the DL NAS Transport"] }]

/-- The AMF sends the container to the UE in a DL NAS Transport: the one that came, or one that it builds from the individual elements. -/
abbrev amfPassesTheUpdate : Rule (SecurityStep "receives UE Parameters Update Data from the UDM") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfPassesTheUpdateCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the UE a DL NAS Transport", done := true }
  broken := { roles := ["AMF"], deed := "sends the UE a DL NAS Transport", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfPassesTheUpdate.watch : Watch amfPassesTheUpdate where read := onOccasion "receives UE Parameters Update Data from the UDM" amfPassesTheUpdateCases

def ueVerifiesTheUpdateCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["calculates UPU-MAC-IAUSF as in A.19 on the received data and CounterUPU", "verifies whether the result matches the received UPU-MAC-IAUSF"] }]

/-- The UE calculates the code as the AUSF does, over the data and the counter, and compares it with the one received. -/
abbrev ueVerifiesTheUpdate : Rule (SecurityStep "receives a UPU transparent container") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueVerifiesTheUpdateCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "calculates UPU-MAC-IAUSF as in A.19 on the received data and CounterUPU", done := true }
  broken := { roles := ["UE"], deed := "calculates UPU-MAC-IAUSF as in A.19 on the received data and CounterUPU", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueVerifiesTheUpdate.watch : Watch ueVerifiesTheUpdate where read := onOccasion "receives a UPU transparent container" ueVerifiesTheUpdateCases

def verifiedUpdateIsCarriedOutCases : List SecurityCase :=
  [{ who := ["ME"], so := ["UPU-MAC-IAUSF is verified with success", "the data hold a parameter protected by a secured packet"], deeds := ["forwards the secured packet to the USIM as in 31.111"] },
   { who := ["ME"], so := ["UPU-MAC-IAUSF is verified with success", "the data hold a parameter that no secured packet protects"], deeds := ["updates its stored parameters with the received ones"] }]

/-- After a successful check, the ME forwards a secured packet to the USIM by the procedures of 31.111, and updates its own parameters with the others. -/
abbrev verifiedUpdateIsCarriedOut : Rule (SecurityStep "receives a UPU transparent container") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase verifiedUpdateIsCarriedOutCases
  demands x := x.done = true
  respected := { roles := ["ME"], facts := [("UPU-MAC-IAUSF is verified with success", true), ("the data hold a parameter protected by a secured packet", true)], deed := "forwards the secured packet to the USIM as in 31.111", done := true }
  broken := { roles := ["ME"], facts := [("UPU-MAC-IAUSF is verified with success", true), ("the data hold a parameter protected by a secured packet", true)], deed := "forwards the secured packet to the USIM as in 31.111", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiedUpdateIsCarriedOut.watch : Watch verifiedUpdateIsCarriedOut where read := onOccasion "receives a UPU transparent container" verifiedUpdateIsCarriedOutCases

def unverifiedUpdateIsNotCarriedOutCases : List SecurityCase :=
  [{ who := ["ME"], no := ["UPU-MAC-IAUSF is verified with success"], deeds := ["forwards the secured packet to the USIM as in 31.111", "updates its stored parameters with the received ones"] }]

/-- After a failed check it does neither. -/
abbrev unverifiedUpdateIsNotCarriedOut : Rule (SecurityStep "receives a UPU transparent container") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["ME", "UE"]
  applies x := x.inCase unverifiedUpdateIsNotCarriedOutCases
  demands x := x.done = false
  respected := { roles := ["ME"], facts := [("UPU-MAC-IAUSF is verified with success", false)], deed := "forwards the secured packet to the USIM as in 31.111", done := false }
  broken := { roles := ["ME"], facts := [("UPU-MAC-IAUSF is verified with success", false)], deed := "forwards the secured packet to the USIM as in 31.111", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unverifiedUpdateIsNotCarriedOut.watch : Watch unverifiedUpdateIsNotCarriedOut where read := onOccasion "receives a UPU transparent container" unverifiedUpdateIsNotCarriedOutCases

def protectedUpuHeaderIsUsedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the UE supports UPU header protection", "the data hold protected UPU header information"], deeds := ["uses the protected UPU header information as the UPU header"] }]

/-- A UE that supports the protection of the header takes the protected header information for the header, where the data hold it. -/
abbrev protectedUpuHeaderIsUsed : Rule (SecurityStep "receives a UPU transparent container") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase protectedUpuHeaderIsUsedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the UE supports UPU header protection", true), ("the data hold protected UPU header information", true)], deed := "uses the protected UPU header information as the UPU header", done := true }
  broken := { roles := ["UE"], facts := [("the UE supports UPU header protection", true), ("the data hold protected UPU header information", true)], deed := "uses the protected UPU header information as the UPU header", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectedUpuHeaderIsUsed.watch : Watch protectedUpuHeaderIsUsed where read := onOccasion "receives a UPU transparent container" protectedUpuHeaderIsUsedCases

def ueAcknowledgesTheUpdateCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the UDM has requested an acknowledgement", "it has verified and updated the data with success"], deeds := ["generates UPU-MAC-IUE as in A.20", "sends a UL NAS Transport with UPU-MAC-IUE in a transparent container"] },
   { who := ["UE"], so := ["the UDM has requested an acknowledgement", "it has verified and updated the data with success", "the UE supports UPU header protection"], deeds := ["tells in the acknowledgement that it supports UPU header protection"] }]

/-- If the UDM asked for it and the update succeeded, the UE generates UPU-MAC-IUE as in A.20 and sends it in a container of a UL NAS Transport. There it also tells that it supports the protection of the header, if it does. -/
abbrev ueAcknowledgesTheUpdate : Rule (SecurityStep "receives a UPU transparent container") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAcknowledgesTheUpdateCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the UDM has requested an acknowledgement", true), ("it has verified and updated the data with success", true)], deed := "generates UPU-MAC-IUE as in A.20", done := true }
  broken := { roles := ["UE"], facts := [("the UDM has requested an acknowledgement", true), ("it has verified and updated the data with success", true)], deed := "generates UPU-MAC-IUE as in A.20", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAcknowledgesTheUpdate.watch : Watch ueAcknowledgesTheUpdate where read := onOccasion "receives a UPU transparent container" ueAcknowledgesTheUpdateCases

def updateIsNotAcknowledgedOtherwiseCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the UDM has requested an acknowledgement"], deeds := ["sends a UL NAS Transport with UPU-MAC-IUE in a transparent container"] },
   { who := ["UE"], no := ["it has verified and updated the data with success"], deeds := ["sends a UL NAS Transport with UPU-MAC-IUE in a transparent container"] }]

/-- There is no acknowledgement that nobody asked for, and none of an update that failed. -/
abbrev updateIsNotAcknowledgedOtherwise : Rule (SecurityStep "receives a UPU transparent container") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateIsNotAcknowledgedOtherwiseCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the UDM has requested an acknowledgement", false)], deed := "sends a UL NAS Transport with UPU-MAC-IUE in a transparent container", done := false }
  broken := { roles := ["UE"], facts := [("the UDM has requested an acknowledgement", false)], deed := "sends a UL NAS Transport with UPU-MAC-IUE in a transparent container", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateIsNotAcknowledgedOtherwise.watch : Watch updateIsNotAcknowledgedOtherwise where read := onOccasion "receives a UPU transparent container" updateIsNotAcknowledgedOtherwiseCases

def amfReturnsTheUpdateCodeCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["the container holds UPU-MAC-IUE"], deeds := ["sends the UDM a Nudm_SDM_Info request with the transparent container"] }]

/-- The AMF forwards the container that holds UPU-MAC-IUE to the UDM. -/
abbrev amfReturnsTheUpdateCode : Rule (SecurityStep "receives a UL NAS Transport with a UPU transparent container") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfReturnsTheUpdateCodeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("the container holds UPU-MAC-IUE", true)], deed := "sends the UDM a Nudm_SDM_Info request with the transparent container", done := true }
  broken := { roles := ["AMF"], facts := [("the container holds UPU-MAC-IUE", true)], deed := "sends the UDM a Nudm_SDM_Info request with the transparent container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfReturnsTheUpdateCode.watch : Watch amfReturnsTheUpdateCode where read := onOccasion "receives a UL NAS Transport with a UPU transparent container" amfReturnsTheUpdateCodeCases

def udmComparesTheUpdateCodeCases : List SecurityCase :=
  [{ who := ["UDM"], so := ["the UDM indicated that the UE is to acknowledge"], deeds := ["compares the received UPU-MAC-IUE with the stored UPU-XMAC-IUE"] },
   { who := ["UDM"], so := ["the acknowledgement holds this capability"], deeds := ["stores the capability of the UE on UPU header protection"] }]

/-- The UDM that asked for it compares the code with the stored one, and stores the capability that the UE told. -/
abbrev udmComparesTheUpdateCode : Rule (SecurityStep "receives UPU-MAC-IUE") where
  sources := [⟨"33.501", "6.15.2.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmComparesTheUpdateCodeCases
  demands x := x.done = true
  respected := { roles := ["UDM"], facts := [("the UDM indicated that the UE is to acknowledge", true)], deed := "compares the received UPU-MAC-IUE with the stored UPU-XMAC-IUE", done := true }
  broken := { roles := ["UDM"], facts := [("the UDM indicated that the UE is to acknowledge", true)], deed := "compares the received UPU-MAC-IUE with the stored UPU-XMAC-IUE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmComparesTheUpdateCode.watch : Watch udmComparesTheUpdateCode where read := onOccasion "receives UPU-MAC-IUE" udmComparesTheUpdateCodeCases

end FiveG.Security
