import FiveG.Security.FurtherPackets

/-! Security of the optimizations for the Internet of Things (33.501 6.16): small data in NAS messages, a connection re-established without AS security, a connection that is suspended and resumed, the exposure of non-IP data, and the redirection of a UE to EPS. The radio node is an ng-eNB here. The source ng-eNB is the one that suspended the UE, the target ng-eNB the one where it comes back.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## small data over the control plane (33.501 6.16.1.1) -/

def smallDataGoInNasCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it is in CM-CONNECTED mode"], deeds := ["sends a Control Plane Service Request with a container for the data"] },
   { who := ["UE"], so := ["it is in CM-CONNECTED mode"], deeds := ["sends the data in a UL NAS Transport"] }]

/-- The UE puts small data in a container of a Control Plane Service Request, or in a UL NAS Transport once it is connected. -/
abbrev smallDataGoInNas : Rule (SecurityStep "has small user data or an SMS to send by the Control Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smallDataGoInNasCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is in CM-CONNECTED mode", false)], deed := "sends a Control Plane Service Request with a container for the data", done := true }
  broken := { roles := ["UE"], facts := [("it is in CM-CONNECTED mode", false)], deed := "sends a Control Plane Service Request with a container for the data", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallDataGoInNas.watch : Watch smallDataGoInNas where read := onSeenOccasion "has small user data or an SMS to send by the Control Plane CIoT 5GS Optimisation" smallDataGoInNasCases

def smallDataAreProtectedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["protects the integrity of the message with the current 5G NAS security context of the NAS connection"] },
   { who := ["UE"], no := ["it is in CM-CONNECTED mode"], deeds := ["ciphers the Control Plane Service Request partially with this context"] },
   { who := ["UE"], so := ["it is in CM-CONNECTED mode"], deeds := ["ciphers the UL NAS Transport with this context"] }]

/-- The current 5G NAS security context of this NAS connection protects the integrity of both messages. It ciphers a part of the service request, and the whole UL NAS Transport. -/
abbrev smallDataAreProtected : Rule (SecurityStep "has small user data or an SMS to send by the Control Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smallDataAreProtectedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "protects the integrity of the message with the current 5G NAS security context of the NAS connection", done := true }
  broken := { roles := ["UE"], deed := "protects the integrity of the message with the current 5G NAS security context of the NAS connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallDataAreProtected.watch : Watch smallDataAreProtected where read := onSeenOccasion "has small user data or an SMS to send by the Control Plane CIoT 5GS Optimisation" smallDataAreProtectedCases

def receivedSmallDataAreCheckedCases : List SecurityCase :=
  [{ who := ["AMF", "UE"], deeds := ["verifies the integrity of the whole message"] },
   { who := ["AMF"], so := ["it is a Control Plane Service Request"], deeds := ["deciphers the ciphered container"] },
   { who := ["AMF"], so := ["it is a UL NAS Transport"], deeds := ["deciphers the message"] },
   { who := ["UE"], so := ["it is a DL NAS Transport"], deeds := ["deciphers the message"] }]

/-- The receiver verifies the integrity of the whole message, and deciphers the container or the message to get the data. -/
abbrev receivedSmallDataAreChecked : Rule (SecurityStep "receives small user data or an SMS in a NAS message") where
  sources := [⟨"33.501", "6.16.1.1"⟩]
  strength := .must
  actors := ["AMF", "UE"]
  applies x := x.inCase receivedSmallDataAreCheckedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "verifies the integrity of the whole message", done := true }
  broken := { roles := ["AMF"], deed := "verifies the integrity of the whole message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedSmallDataAreChecked.watch : Watch receivedSmallDataAreChecked where read := onOccasion "receives small user data or an SMS in a NAS message" receivedSmallDataAreCheckedCases

def containerLengthIsTheInputCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["sets LENGTH to the length of the container contents"] }]

/-- Ciphering and deciphering take the length of the contents of the container as LENGTH. -/
abbrev containerLengthIsTheInput : Rule (SecurityStep "runs a NAS ciphering algorithm on the container of a Control Plane Service Request") where
  sources := [⟨"33.501", "6.16.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase containerLengthIsTheInputCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sets LENGTH to the length of the container contents", done := true }
  broken := { roles := ["UE"], deed := "sets LENGTH to the length of the container contents", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerLengthIsTheInput.watch : Watch containerLengthIsTheInput where read := onOccasion "runs a NAS ciphering algorithm on the container of a Control Plane Service Request" containerLengthIsTheInputCases

def downlinkSmallDataAreProtectedCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["sends the data in a DL NAS Transport", "ciphers the message with the current 5G NAS security context of the NAS connection", "protects the integrity of the message with the current 5G NAS security context of the NAS connection"] }]

/-- Towards the UE, the data go in a DL NAS Transport, ciphered and integrity protected with the same context. -/
abbrev downlinkSmallDataAreProtected : Rule (SecurityStep "has small user data or an SMS for a UE that uses the Control Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase downlinkSmallDataAreProtectedCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "sends the data in a DL NAS Transport", done := true }
  broken := { roles := ["AMF"], deed := "sends the data in a DL NAS Transport", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkSmallDataAreProtected.watch : Watch downlinkSmallDataAreProtected where read := onOccasion "has small user data or an SMS for a UE that uses the Control Plane CIoT 5GS Optimisation" downlinkSmallDataAreProtectedCases

/-! ## re-establishment without AS security (33.501 6.16.1.2) -/

def ueMayReestablishWithoutAsCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["triggers an RRCConnectionReestablishment procedure"] }]

/-- The AS layer of the UE may start a re-establishment, although there is no AS security. -/
abbrev ueMayReestablishWithoutAs : Rule (SecurityStep "has a radio link failure while it uses only the Control Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ueMayReestablishWithoutAsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "triggers an RRCConnectionReestablishment procedure", done := true }
  broken := { roles := ["UE"], deed := "triggers an RRCConnectionReestablishment procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayReestablishWithoutAs.watch : Watch ueMayReestablishWithoutAs where read := onOccasion "has a radio link failure while it uses only the Control Plane CIoT 5GS Optimisation" ueMayReestablishWithoutAsCases

def nasProtectsTheReestablishmentCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["has its NAS part provide UL_NAS_MAC and XDL_NAS_MAC"] }]

/-- The AS part of the UE has the NAS part provide two codes: UL_NAS_MAC shows who asks, and XDL_NAS_MAC lets the UE recognise a genuine network. -/
abbrev nasProtectsTheReestablishment : Rule (SecurityStep "re-establishes the RRC connection of a UE that uses only the Control Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nasProtectsTheReestablishmentCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "has its NAS part provide UL_NAS_MAC and XDL_NAS_MAC", done := true }
  broken := { roles := ["UE"], deed := "has its NAS part provide UL_NAS_MAC and XDL_NAS_MAC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasProtectsTheReestablishment.watch : Watch nasProtectsTheReestablishment where read := onOccasion "re-establishes the RRC connection of a UE that uses only the Control Plane CIoT 5GS Optimisation" nasProtectsTheReestablishmentCases

def asDoesNotProtectTheReestablishmentCases : List SecurityCase :=
  [{ who := ["UE", "ng-eNB"], deeds := ["protects the procedure as in 6.11"] }]

/-- The protection of 6.11 is not used: it needs AS security. -/
abbrev asDoesNotProtectTheReestablishment : Rule (SecurityStep "re-establishes the RRC connection of a UE that uses only the Control Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["UE", "ng-eNB"]
  applies x := x.inCase asDoesNotProtectTheReestablishmentCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "protects the procedure as in 6.11", done := false }
  broken := { roles := ["UE"], deed := "protects the procedure as in 6.11", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asDoesNotProtectTheReestablishment.watch : Watch asDoesNotProtectTheReestablishment where read := onOccasion "re-establishes the RRC connection of a UE that uses only the Control Plane CIoT 5GS Optimisation" asDoesNotProtectTheReestablishmentCases

def nasMacHasItsInputsCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["uses the NAS integrity algorithm in use", "uses KNASint as the key", "sets DIRECTION to 0", "takes the target Cell-ID as the message"] },
   { who := ["UE"], deeds := ["takes the uplink NAS COUNT of its next uplink NAS message"] },
   { who := ["AMF"], deeds := ["takes the uplink NAS COUNT estimated from the received least significant bits"] }]

/-- The UE and the AMF run the NAS integrity algorithm in use with KNASint, on the target Cell-ID, with DIRECTION 0 and an uplink NAS COUNT: for the UE that of its next NAS message, for the AMF the one that it estimates from the bits received. -/
abbrev nasMacHasItsInputs : Rule (SecurityStep "calculates NAS-MAC or XNAS-MAC for a re-establishment") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nasMacHasItsInputsCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses the NAS integrity algorithm in use", done := true }
  broken := { roles := ["UE"], deed := "uses the NAS integrity algorithm in use", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasMacHasItsInputs.watch : Watch nasMacHasItsInputs where read := onOccasion "calculates NAS-MAC or XNAS-MAC for a re-establishment" nasMacHasItsInputsCases

def nasMacIsCutInTwoCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["takes the first 16 bits as UL_NAS_MAC", "stores the last 16 bits as XDL_NAS_MAC", "increases its uplink NAS COUNT as if it had sent a NAS message"] }]

/-- The UE takes the first 16 bits as UL_NAS_MAC and stores the last 16 as XDL_NAS_MAC; its uplink NAS COUNT moves on as after a NAS message. -/
abbrev nasMacIsCutInTwo : Rule (SecurityStep "calculates NAS-MAC or XNAS-MAC for a re-establishment") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nasMacIsCutInTwoCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "takes the first 16 bits as UL_NAS_MAC", done := true }
  broken := { roles := ["UE"], deed := "takes the first 16 bits as UL_NAS_MAC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasMacIsCutInTwo.watch : Watch nasMacIsCutInTwo where read := onOccasion "calculates NAS-MAC or XNAS-MAC for a re-establishment" nasMacIsCutInTwoCases

def reestablishmentRequestNamesTheUeCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["sends the target ng-eNB an RRCConnectionReestablishmentRequest", "includes the Truncated 5G-S-TMSI", "includes the 5 least significant bits of the NAS COUNT used for NAS-MAC", "includes UL_NAS_MAC"] }]

/-- The request to the target ng-eNB holds the Truncated 5G-S-TMSI, the five last bits of the NAS COUNT of the code, and the code. -/
abbrev reestablishmentRequestNamesTheUe : Rule (SecurityStep "asks for a re-establishment while it uses only the Control Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reestablishmentRequestNamesTheUeCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "sends the target ng-eNB an RRCConnectionReestablishmentRequest", done := true }
  broken := { roles := ["UE"], deed := "sends the target ng-eNB an RRCConnectionReestablishmentRequest", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishmentRequestNamesTheUe.watch : Watch reestablishmentRequestNamesTheUe where read := onOccasion "asks for a re-establishment while it uses only the Control Plane CIoT 5GS Optimisation" reestablishmentRequestNamesTheUeCases

def ngEnbRelaysTheReestablishmentCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["the request has a Truncated 5G-S-TMSI"], deeds := ["treats the request as one of the Control Plane CIoT 5GS Optimisation", "recreates the 5G-S-TMSI from the Truncated 5G-S-TMSI", "sends the AMF that serves the UE a CP Relocation Indication", "gives the 5G-S-TMSI, the least significant bits of the NAS COUNT, UL_NAS_MAC and the target Cell-ID in it"] }]

/-- The Truncated 5G-S-TMSI shows what the request is about. The ng-eNB makes the 5G-S-TMSI of it again, and passes this identity, the bits of the NAS COUNT, the code and the target Cell-ID to the AMF that serves the UE. -/
abbrev ngEnbRelaysTheReestablishment : Rule (SecurityStep "receives an RRCConnectionReestablishmentRequest as the target ng-eNB") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbRelaysTheReestablishmentCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("the request has a Truncated 5G-S-TMSI", true)], deed := "treats the request as one of the Control Plane CIoT 5GS Optimisation", done := true }
  broken := { roles := ["ng-eNB"], facts := [("the request has a Truncated 5G-S-TMSI", true)], deed := "treats the request as one of the Control Plane CIoT 5GS Optimisation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbRelaysTheReestablishment.watch : Watch ngEnbRelaysTheReestablishment where read := onOccasion "receives an RRCConnectionReestablishmentRequest as the target ng-eNB" ngEnbRelaysTheReestablishmentCases

def amfVerifiesTheReestablishmentCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["estimates the full uplink NAS COUNT from its least significant bits", "calculates XNAS-MAC with the same inputs as the UE", "compares UL_NAS_MAC with the first 16 bits of XNAS-MAC"] }]

/-- The AMF estimates the full NAS COUNT, calculates XNAS-MAC as the UE did, and compares its first half with the code received. -/
abbrev amfVerifiesTheReestablishment : Rule (SecurityStep "receives a CP Relocation Indication") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfVerifiesTheReestablishmentCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "estimates the full uplink NAS COUNT from its least significant bits", done := true }
  broken := { roles := ["AMF"], deed := "estimates the full uplink NAS COUNT from its least significant bits", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfVerifiesTheReestablishment.watch : Watch amfVerifiesTheReestablishment where read := onOccasion "receives a CP Relocation Indication" amfVerifiesTheReestablishmentCases

def amfAnswersTheReestablishmentCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["UL_NAS_MAC equals the first 16 bits of XNAS-MAC"], deeds := ["sets its stored uplink NAS COUNT as if it had received a protected NAS message with the estimated one", "sets DL_NAS_MAC to the last 16 bits of XNAS-MAC", "sends the target ng-eNB DL_NAS_MAC in a Connection Establishment Indication"] }]

/-- If they are equal, the stored uplink NAS COUNT moves as for a NAS message received with protection, and the second half goes to the ng-eNB as DL_NAS_MAC. -/
abbrev amfAnswersTheReestablishment : Rule (SecurityStep "receives a CP Relocation Indication") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfAnswersTheReestablishmentCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("UL_NAS_MAC equals the first 16 bits of XNAS-MAC", true)], deed := "sets its stored uplink NAS COUNT as if it had received a protected NAS message with the estimated one", done := true }
  broken := { roles := ["AMF"], facts := [("UL_NAS_MAC equals the first 16 bits of XNAS-MAC", true)], deed := "sets its stored uplink NAS COUNT as if it had received a protected NAS message with the estimated one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAnswersTheReestablishment.watch : Watch amfAnswersTheReestablishment where read := onOccasion "receives a CP Relocation Indication" amfAnswersTheReestablishmentCases

def ngEnbPassesTheAnswerOnCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["sends the UE DL_NAS_MAC in an RRCConnectionReestablishment"] }]

/-- The ng-eNB gives DL_NAS_MAC to the UE. -/
abbrev ngEnbPassesTheAnswerOn : Rule (SecurityStep "receives DL_NAS_MAC in a Connection Establishment Indication") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbPassesTheAnswerOnCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "sends the UE DL_NAS_MAC in an RRCConnectionReestablishment", done := true }
  broken := { roles := ["ng-eNB"], deed := "sends the UE DL_NAS_MAC in an RRCConnectionReestablishment", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbPassesTheAnswerOn.watch : Watch ngEnbPassesTheAnswerOn where read := onOccasion "receives DL_NAS_MAC in a Connection Establishment Indication" ngEnbPassesTheAnswerOnCases

def ueRecognisesTheNetworkCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["checks whether DL_NAS_MAC equals the stored XDL_NAS_MAC"] },
   { who := ["UE"], so := ["DL_NAS_MAC equals the stored XDL_NAS_MAC"], deeds := ["completes the re-establishment procedure"] }]

/-- The UE compares it with what it stored, and completes the procedure if they are equal. -/
abbrev ueRecognisesTheNetwork : Rule (SecurityStep "receives an RRCConnectionReestablishment with DL_NAS_MAC") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueRecognisesTheNetworkCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "checks whether DL_NAS_MAC equals the stored XDL_NAS_MAC", done := true }
  broken := { roles := ["UE"], deed := "checks whether DL_NAS_MAC equals the stored XDL_NAS_MAC", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRecognisesTheNetwork.watch : Watch ueRecognisesTheNetwork where read := onOccasion "receives an RRCConnectionReestablishment with DL_NAS_MAC" ueRecognisesTheNetworkCases

def falseNetworkIsNotFollowedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["DL_NAS_MAC equals the stored XDL_NAS_MAC"], deeds := ["completes the re-establishment procedure"] }]

/-- If they differ, it does not complete it. -/
abbrev falseNetworkIsNotFollowed : Rule (SecurityStep "receives an RRCConnectionReestablishment with DL_NAS_MAC") where
  sources := [⟨"33.501", "6.16.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase falseNetworkIsNotFollowedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("DL_NAS_MAC equals the stored XDL_NAS_MAC", false)], deed := "completes the re-establishment procedure", done := false }
  broken := { roles := ["UE"], facts := [("DL_NAS_MAC equals the stored XDL_NAS_MAC", false)], deed := "completes the re-establishment procedure", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def falseNetworkIsNotFollowed.watch : Watch falseNetworkIsNotFollowed where read := onOccasion "receives an RRCConnectionReestablishment with DL_NAS_MAC" falseNetworkIsNotFollowedCases

/-! ## suspension of the RRC connection (33.501 6.16.2.1 and 6.16.2.2) -/

def ngEnbMaySuspendCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["suspends the RRC connection"] }]

/-- The ng-eNB may suspend the connection, for the UE to resume it later. -/
abbrev ngEnbMaySuspend : Rule (SecurityStep "has an RRC connection with a UE that uses the User Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.2.1"⟩]
  strength := .may
  actors := ["ng-eNB"]
  applies x := x.inCase ngEnbMaySuspendCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "suspends the RRC connection", done := true }
  broken := { roles := ["ng-eNB"], deed := "suspends the RRC connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ngEnbMaySuspend.watch : Watch ngEnbMaySuspend where read := onOccasion "has an RRC connection with a UE that uses the User Plane CIoT 5GS Optimisation" ngEnbMaySuspendCases

def ueMayResumeAnywhereCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["resumes the RRC connection at the same ng-eNB", "resumes the RRC connection at a different ng-eNB"] },
   { who := ["UE", "ng-eNB"], deeds := ["uses EDT", "uses PUR"] }]

/-- The UE may resume it at the same ng-eNB or at another, with early data transmission or preconfigured uplink resources if both use them. -/
abbrev ueMayResumeAnywhere : Rule (SecurityStep "has a connection suspended by the User Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.2.1"⟩]
  strength := .may
  actors := ["UE", "ng-eNB"]
  applies x := x.inCase ueMayResumeAnywhereCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "resumes the RRC connection at the same ng-eNB", done := true }
  broken := { roles := ["UE"], deed := "resumes the RRC connection at the same ng-eNB", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayResumeAnywhere.watch : Watch ueMayResumeAnywhere where read := onOccasion "has a connection suspended by the User Plane CIoT 5GS Optimisation" ueMayResumeAnywhereCases

def asContextSurvivesTheSuspensionCases : List SecurityCase :=
  [{ who := ["UE", "ng-eNB"], deeds := ["stores the AS security context at suspend", "reactivates the AS security context at resume"] }]

/-- Both sides store the AS security context at the suspension, and take it up again at the resumption. -/
abbrev asContextSurvivesTheSuspension : Rule (SecurityStep "goes through a suspend and resume of the User Plane CIoT 5GS Optimisation") where
  sources := [⟨"33.501", "6.16.2.1"⟩]
  strength := .must
  actors := ["UE", "ng-eNB"]
  applies x := x.inCase asContextSurvivesTheSuspensionCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "stores the AS security context at suspend", done := true }
  broken := { roles := ["UE"], deed := "stores the AS security context at suspend", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asContextSurvivesTheSuspension.watch : Watch asContextSurvivesTheSuspension where read := onOccasion "goes through a suspend and resume of the User Plane CIoT 5GS Optimisation" asContextSurvivesTheSuspensionCases

def suspendIsToldToTheAmfCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["sends the AMF an N2 Suspend Request"] }]

/-- The ng-eNB tells the AMF. -/
abbrev suspendIsToldToTheAmf : Rule (SecurityStep "initiates the Connection Suspend procedure") where
  sources := [⟨"33.501", "6.16.2.2"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase suspendIsToldToTheAmfCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "sends the AMF an N2 Suspend Request", done := true }
  broken := { roles := ["ng-eNB"], deed := "sends the AMF an N2 Suspend Request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendIsToldToTheAmf.watch : Watch suspendIsToldToTheAmf where read := onOccasion "initiates the Connection Suspend procedure" suspendIsToldToTheAmfCases

def amfLooksAtItsPolicyCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["checks its local policy"] }]

/-- At the suspension, and after a resumption at the same ng-eNB, the AMF looks in its policy whether a new NH is needed. -/
abbrev amfLooksAtItsPolicy : Rule (SecurityStep "receives an N2 Suspend Request or an N2 Resume Request") where
  sources := [⟨"33.501", "6.16.2.2"⟩, ⟨"33.501", "6.16.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfLooksAtItsPolicyCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "checks its local policy", done := true }
  broken := { roles := ["AMF"], deed := "checks its local policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfLooksAtItsPolicy.watch : Watch amfLooksAtItsPolicy where read := onOccasion "receives an N2 Suspend Request or an N2 Resume Request" amfLooksAtItsPolicyCases

def policyBringsAFreshNhCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["its local policy indicates that a new NH is needed"], deeds := ["increases its NCC by one", "computes a fresh NH as in A.10", "stores the fresh {NH, NCC} pair", "sends the ng-eNB the fresh {NH, NCC} pair in the response"] }]

/-- If so, it moves its NCC on by one, computes a fresh NH as in A.10, stores the pair and sends it in its response. -/
abbrev policyBringsAFreshNh : Rule (SecurityStep "receives an N2 Suspend Request or an N2 Resume Request") where
  sources := [⟨"33.501", "6.16.2.2"⟩, ⟨"33.501", "6.16.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase policyBringsAFreshNhCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("its local policy indicates that a new NH is needed", true)], deed := "increases its NCC by one", done := true }
  broken := { roles := ["AMF"], facts := [("its local policy indicates that a new NH is needed", true)], deed := "increases its NCC by one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyBringsAFreshNh.watch : Watch policyBringsAFreshNh where read := onOccasion "receives an N2 Suspend Request or an N2 Resume Request" policyBringsAFreshNhCases

def noFreshNhAgainstThePolicyCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["its local policy indicates that a new NH is needed"], deeds := ["increases its NCC by one", "computes a fresh NH as in A.10"] }]

/-- If not, there is no fresh NH. -/
abbrev noFreshNhAgainstThePolicy : Rule (SecurityStep "receives an N2 Suspend Request or an N2 Resume Request") where
  sources := [⟨"33.501", "6.16.2.2"⟩, ⟨"33.501", "6.16.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noFreshNhAgainstThePolicyCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("its local policy indicates that a new NH is needed", false)], deed := "increases its NCC by one", done := false }
  broken := { roles := ["AMF"], facts := [("its local policy indicates that a new NH is needed", false)], deed := "increases its NCC by one", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFreshNhAgainstThePolicy.watch : Watch noFreshNhAgainstThePolicy where read := onOccasion "receives an N2 Suspend Request or an N2 Resume Request" noFreshNhAgainstThePolicyCases

def freshPairReplacesTheOthersCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["it includes an {NH, NCC} pair"], deeds := ["stores the received {NH, NCC} pair", "removes the existing unused {NH, NCC} pairs"] }]

/-- A pair in the response is stored by the ng-eNB in place of any unused one. -/
abbrev freshPairReplacesTheOthers : Rule (SecurityStep "receives an N2 Suspend Response or an N2 Resume Response") where
  sources := [⟨"33.501", "6.16.2.2"⟩, ⟨"33.501", "6.16.2.4"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase freshPairReplacesTheOthersCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("it includes an {NH, NCC} pair", true)], deed := "stores the received {NH, NCC} pair", done := true }
  broken := { roles := ["ng-eNB"], facts := [("it includes an {NH, NCC} pair", true)], deed := "stores the received {NH, NCC} pair", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def freshPairReplacesTheOthers.watch : Watch freshPairReplacesTheOthers where read := onOccasion "receives an N2 Suspend Response or an N2 Resume Response" freshPairReplacesTheOthersCases

def suspendReleaseIsProtectedCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["sends the RRC Release ciphered and integrity protected in PDCP with the current AS security context", "includes a fresh I-RNTI", "gives the I-RNTI a UE ID part that differs from that of the previous suspend", "includes an NCC"] }]

/-- The release is ciphered and integrity protected with the current AS security context. It gives an NCC and a fresh I-RNTI, whose part for the UE changes from one suspension to the next. -/
abbrev suspendReleaseIsProtected : Rule (SecurityStep "suspends a UE by an RRC Release with releaseCause rrc-suspend") where
  sources := [⟨"33.501", "6.16.2.2"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase suspendReleaseIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "sends the RRC Release ciphered and integrity protected in PDCP with the current AS security context", done := true }
  broken := { roles := ["ng-eNB"], deed := "sends the RRC Release ciphered and integrity protected in PDCP with the current AS security context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendReleaseIsProtected.watch : Watch suspendReleaseIsProtected where read := onOccasion "suspends a UE by an RRC Release with releaseCause rrc-suspend" suspendReleaseIsProtectedCases

def suspendReleaseGivesTheRightNccCases : List SecurityCase :=
  [{ who := ["ng-eNB"], so := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["includes the NCC of the unused pair"] },
   { who := ["ng-eNB"], no := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["includes the NCC of the current KgNB"] }]

/-- The NCC is that of a fresh pair if the ng-eNB has one, and else that of the current KgNB. -/
abbrev suspendReleaseGivesTheRightNcc : Rule (SecurityStep "suspends a UE by an RRC Release with releaseCause rrc-suspend") where
  sources := [⟨"33.501", "6.16.2.2"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase suspendReleaseGivesTheRightNccCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], facts := [("it has a fresh and unused pair of {NCC, NH}", true)], deed := "includes the NCC of the unused pair", done := true }
  broken := { roles := ["ng-eNB"], facts := [("it has a fresh and unused pair of {NCC, NH}", true)], deed := "includes the NCC of the unused pair", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendReleaseGivesTheRightNcc.watch : Watch suspendReleaseGivesTheRightNcc where read := onOccasion "suspends a UE by an RRC Release with releaseCause rrc-suspend" suspendReleaseGivesTheRightNccCases

def keysAfterTheSuspendReleaseCases : List SecurityCase :=
  [{ who := ["ng-eNB"], deeds := ["deletes KRRCenc, and KUPenc and KUPint if it has them, after it has sent the RRC Release", "keeps KRRCint", "stores the I-RNTI with the UE context and the remainder of the AS security context"] },
   { who := ["ng-eNB"], so := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["saves the unused pair in the AS security context", "deletes the current KgNB"] },
   { who := ["ng-eNB"], no := ["it has a fresh and unused pair of {NCC, NH}"], deeds := ["keeps the current KgNB and its NCC"] }]

/-- After the release the ng-eNB deletes the keys for encryption and for user data and keeps KRRCint. With a fresh pair it saves the pair and deletes KgNB; without one it keeps KgNB and its NCC. The I-RNTI is stored with the rest. -/
abbrev keysAfterTheSuspendRelease : Rule (SecurityStep "suspends a UE by an RRC Release with releaseCause rrc-suspend") where
  sources := [⟨"33.501", "6.16.2.2"⟩]
  strength := .must
  actors := ["ng-eNB"]
  applies x := x.inCase keysAfterTheSuspendReleaseCases
  demands x := x.done = true
  respected := { roles := ["ng-eNB"], deed := "deletes KRRCenc, and KUPenc and KUPint if it has them, after it has sent the RRC Release", done := true }
  broken := { roles := ["ng-eNB"], deed := "deletes KRRCenc, and KUPenc and KUPint if it has them, after it has sent the RRC Release", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keysAfterTheSuspendRelease.watch : Watch keysAfterTheSuspendRelease where read := onOccasion "suspends a UE by an RRC Release with releaseCause rrc-suspend" keysAfterTheSuspendReleaseCases

def ueChecksTheSuspendReleaseCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["decrypts the message with KRRCenc", "verifies the PDCP MAC-I of the message"] },
   { who := ["UE"], so := ["the integrity of the message is valid"], deeds := ["saves the received NCC as stored NCC with its context"] }]

/-- The UE decrypts the release and verifies its PDCP MAC-I; if it is right, it stores the NCC with its context. -/
abbrev ueChecksTheSuspendRelease : Rule (SecurityStep "receives an RRC Release with releaseCause rrc-suspend") where
  sources := [⟨"33.501", "6.16.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueChecksTheSuspendReleaseCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "decrypts the message with KRRCenc", done := true }
  broken := { roles := ["UE"], deed := "decrypts the message with KRRCenc", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueChecksTheSuspendRelease.watch : Watch ueChecksTheSuspendRelease where read := onOccasion "receives an RRC Release with releaseCause rrc-suspend" ueChecksTheSuspendReleaseCases

def forgedSuspendNccIsNotStoredCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the integrity of the message is valid"], deeds := ["saves the received NCC as stored NCC with its context"] }]

/-- If it is wrong, it does not. -/
abbrev forgedSuspendNccIsNotStored : Rule (SecurityStep "receives an RRC Release with releaseCause rrc-suspend") where
  sources := [⟨"33.501", "6.16.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgedSuspendNccIsNotStoredCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the integrity of the message is valid", false)], deed := "saves the received NCC as stored NCC with its context", done := false }
  broken := { roles := ["UE"], facts := [("the integrity of the message is valid", false)], deed := "saves the received NCC as stored NCC with its context", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgedSuspendNccIsNotStored.watch : Watch forgedSuspendNccIsNotStored where read := onOccasion "receives an RRC Release with releaseCause rrc-suspend" forgedSuspendNccIsNotStoredCases

end FiveG.Security
