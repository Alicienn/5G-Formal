import FiveG.Nas.TransportReading

/-! The UE-initiated NAS transport at the UE (24.501 5.4.5.1, 5.4.5.2.1, 5.4.5.2.2, 5.4.5.2.6) and what the UL NAS TRANSPORT has (8.2.10). -/
namespace FiveG.Nas

def namesPayloadTypeCases : List StepCase :=
  [([toCarry n1SmInformation], [toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries n1SmInformation]),
   ([toCarry smsPayload], [toCarry n1SmInformation, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries smsPayload]),
   ([toCarry lppContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries lppContainer]),
   ([toCarry slppContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry multiplePayloads], [ulCarries slppContainer]),
   ([toCarry sorContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries sorContainer]),
   ([toCarry policyContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries policyContainer]),
   ([toCarry upuContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries upuContainer]),
   ([toCarry lcsContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries lcsContainer]),
   ([toCarry slaaContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries slaaContainer]),
   ([toCarry uppCmiContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry slppContainer, toCarry multiplePayloads], [ulCarries uppCmiContainer]),
   ([toCarry multiplePayloads], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer], [ulCarries multiplePayloads]),
   ([toCarry ciotContainer], [outsideLadnArea, toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulCarries ciotContainer])]
/-- The UE sends its payload in an UL NAS TRANSPORT whose Payload container type IE names the kind of payload: a 5GSM message as N1 SM information, then SMS, LPP, SLPP, SOR transparent container, UE policy container, UE parameters update transparent container, location services message, Service-level-AA, UPP-CMI or multiple payloads; CIoT user data as a CIoT user data container, unless the UE is outside the LADN service area of the PDU session for LADN. -/
abbrev namesPayloadType : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.1"⟩, ⟨"24.501", "5.4.5.2.1"⟩, ⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase namesPayloadTypeCases
  demands x := x.done = true
  respected := { facts := [(toCarry n1SmInformation, true), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false)], deed := ulCarries n1SmInformation, done := true }
  broken := { facts := [(toCarry n1SmInformation, true), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false)], deed := ulCarries n1SmInformation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namesPayloadType.watch : Watch namesPayloadType where read := transportAbout (namesPayloadTypeCases.flatMap (·.2.2)) isUe ulAtUe

def setsPayloadContentCases : List StepCase :=
  [([toCarry n1SmInformation], [toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulHolds smInPayload]),
   ([toCarry smsPayload], [toCarry n1SmInformation, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulHolds smsContent]),
   ([toCarry lppContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulHolds lppContent]),
   ([toCarry slppContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry multiplePayloads], [ulHolds slppContent]),
   ([toCarry policyContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulHolds policyContent]),
   ([toCarry lcsContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulHolds lcsContent]),
   ([toCarry slaaContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulHolds slaaContent]),
   ([toCarry uppCmiContainer], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry slppContainer, toCarry multiplePayloads], [ulHolds uppCmiContent]),
   ([toCarry ciotContainer], [outsideLadnArea, toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulHolds ciotContent])]
/-- The UE puts in the Payload container IE the payload itself: the 5GSM message, the SMS payload, the LPP or SLPP message payload, the contents of annex D for a UE policy container, the LCS message payload, the user data container, the Service-level-AA container, the UPP-CMI container. -/
abbrev setsPayloadContent : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase setsPayloadContentCases
  demands x := x.done = true
  respected := { facts := [(toCarry n1SmInformation, true), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false)], deed := ulHolds smInPayload, done := true }
  broken := { facts := [(toCarry n1SmInformation, true), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false)], deed := ulHolds smInPayload, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsPayloadContent.watch : Watch setsPayloadContent where read := transportAbout (setsPayloadContentCases.flatMap (·.2.2)) isUe ulAtUe

def givesRoutingInformationCases : List StepCase :=
  [([payloadIs lppContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes additionalInfoIe]),
   ([payloadIs slppContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs multiplePayloads], [ulIncludes additionalInfoIe]),
   ([payloadIs lcsContainer, hasRoutingInfo], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes additionalInfoIe]),
   ([payloadIs uppCmiContainer, hasRoutingInfo], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes additionalInfoIe])]
/-- With an LPP or SLPP message, the UE sets the Additional information IE to the routing information that the location services application gave; with a location services message or a UPP-CMI container, it does so when it has routing information. -/
abbrev givesRoutingInformation : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesRoutingInformationCases
  demands x := x.done = true
  respected := { facts := [(payloadIs lppContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes additionalInfoIe, done := true }
  broken := { facts := [(payloadIs lppContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes additionalInfoIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesRoutingInformation.watch : Watch givesRoutingInformation where read := transportAbout (givesRoutingInformationCases.flatMap (·.2.2)) isUe ulAtUe

def marksPruCases : List StepCase :=
  [([payloadIs lcsContainer, forPru], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes payloadInfoIe, ulHolds pruBit])]
/-- A location services message related to PRU goes with the Payload container information IE, its PRU bit set. -/
abbrev marksPru : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase marksPruCases
  demands x := x.done = true
  respected := { facts := [(payloadIs lcsContainer, true), (forPru, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes payloadInfoIe, done := true }
  broken := { facts := [(payloadIs lcsContainer, true), (forPru, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes payloadInfoIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marksPru.watch : Watch marksPru where read := transportAbout (marksPruCases.flatMap (·.2.2)) isUe ulAtUe

def givesCiotSessionCases : List StepCase :=
  [([payloadIs ciotContainer], [outsideLadnArea, payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes sessionIdIe]),
   ([payloadIs ciotContainer, hasForTransport raiIe], [outsideLadnArea, payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes raiIe])]
/-- With CIoT user data, when the UE is not outside the LADN service area of the PDU session for LADN, the UL NAS TRANSPORT has the PDU session ID, and the Release assistance indication if the UE has one. -/
abbrev givesCiotSession : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesCiotSessionCases
  demands x := x.done = true
  respected := { facts := [(payloadIs ciotContainer, true), (outsideLadnArea, false), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes sessionIdIe, done := true }
  broken := { facts := [(payloadIs ciotContainer, true), (outsideLadnArea, false), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes sessionIdIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesCiotSession.watch : Watch givesCiotSession where read := transportAbout (givesCiotSessionCases.flatMap (·.2.2)) isUe ulAtUe

def noCiotOutsideLadnCases : List StepCase :=
  [([toCarry ciotContainer, outsideLadnArea], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulSent])]
/-- Outside the LADN service area, the UE does not send CIoT user data via the control plane for a PDU session for LADN in an UL NAS TRANSPORT. -/
abbrev noCiotOutsideLadn : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCiotOutsideLadnCases
  demands x := x.done = false
  respected := { facts := [(toCarry ciotContainer, true), (outsideLadnArea, true), (toCarry n1SmInformation, false), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false)], deed := ulSent, done := false }
  broken := { facts := [(toCarry ciotContainer, true), (outsideLadnArea, true), (toCarry n1SmInformation, false), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false)], deed := ulSent, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCiotOutsideLadn.watch : Watch noCiotOutsideLadn where read := transportAbout (noCiotOutsideLadnCases.flatMap (·.2.2)) isUe ulAtUe

def fillsEntriesCases : List StepCase :=
  [([toCarry multiplePayloads], [toCarry n1SmInformation, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer], [performs entriesFilling])]
/-- For multiple payloads, the UE fills each payload container entry as it would fill the message for that single payload: its type, its contents, its optional IEs. -/
abbrev fillsEntries : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fillsEntriesCases
  demands x := x.done = true
  respected := { facts := [(toCarry multiplePayloads, true), (toCarry n1SmInformation, false), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false)], deed := performs entriesFilling, done := true }
  broken := { facts := [(toCarry multiplePayloads, true), (toCarry n1SmInformation, false), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false)], deed := performs entriesFilling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsEntries.watch : Watch fillsEntries where read := transportAbout (fillsEntriesCases.flatMap (·.2.2)) isUe ulAtUe

def smsOverPreferredAccessCases : List StepCase :=
  [([toCarry smsPayload, (prefersSmsOver .gpp), (registered .gpp), (registered .non), (smsAvailableOver .gpp)], [toCarry n1SmInformation, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [(ulSent.over .non)]),
   ([toCarry smsPayload, (prefersSmsOver .gpp), (registered .gpp), (registered .non)], [(smsAvailableOver .gpp), toCarry n1SmInformation, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [(ulSent.over .gpp)]),
   ([toCarry smsPayload, (prefersSmsOver .non), (registered .gpp), (registered .non), (smsAvailableOver .non)], [toCarry n1SmInformation, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [(ulSent.over .gpp)]),
   ([toCarry smsPayload, (prefersSmsOver .non), (registered .gpp), (registered .non)], [(smsAvailableOver .non), toCarry n1SmInformation, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [(ulSent.over .non)])]
/-- A UE registered over both accesses sends a mobile originated SMS over NAS over the access it prefers for it, not over the other one, unless SMS over NAS is not available over the preferred one: then not over the preferred one. -/
abbrev smsOverPreferredAccess : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smsOverPreferredAccessCases
  demands x := x.done = false
  respected := { facts := [(toCarry smsPayload, true), ((prefersSmsOver .gpp), true), ((registered .gpp), true), ((registered .non), true), ((smsAvailableOver .gpp), true), (toCarry n1SmInformation, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false)], deed := (ulSent.over .non), done := false }
  broken := { facts := [(toCarry smsPayload, true), ((prefersSmsOver .gpp), true), ((registered .gpp), true), ((registered .non), true), ((smsAvailableOver .gpp), true), (toCarry n1SmInformation, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false)], deed := (ulSent.over .non), done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smsOverPreferredAccess.watch : Watch smsOverPreferredAccess where read := transportAbout (smsOverPreferredAccessCases.flatMap (·.2.2)) isUe ulAtUe

def givesSessionInformationCases : List StepCase :=
  [([payloadIs n1SmInformation, hasForTransport sessionIdIe], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes sessionIdIe]),
   ([payloadIs n1SmInformation, hasForTransport oldSessionItem], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes oldSessionIdIe]),
   ([payloadIs n1SmInformation, hasForTransport asAlternative], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes alternativeIe]),
   ([payloadIs n1SmInformation, hasForTransport sliceIe, requestIs initialRequest], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes sliceIe]),
   ([payloadIs n1SmInformation, hasForTransport sliceIe, requestIs existingSession], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs initialRequest, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes sliceIe]),
   ([payloadIs n1SmInformation, hasForTransport sliceIe, requestIs maRequest], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest], [ulIncludes sliceIe]),
   ([payloadIs n1SmInformation, hasForTransport mappedItem, requestIs initialRequest], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes mappedSliceIe]),
   ([payloadIs n1SmInformation, hasForTransport mappedItem, requestIs existingSession], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs initialRequest, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes mappedSliceIe]),
   ([payloadIs n1SmInformation, hasForTransport mappedItem, requestIs maRequest], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest], [ulIncludes mappedSliceIe]),
   ([payloadIs n1SmInformation, hasForTransport dnnIe, requestIs initialRequest], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes dnnIe]),
   ([payloadIs n1SmInformation, hasForTransport dnnIe, requestIs existingSession], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs initialRequest, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes dnnIe]),
   ([payloadIs n1SmInformation, hasForTransport dnnIe, requestIs maRequest], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest], [ulIncludes dnnIe]),
   ([payloadIs n1SmInformation, hasForTransport requestItem, carriesSm (smName 0xc1)], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes requestTypeIe]),
   ([payloadIs n1SmInformation, hasForTransport maInfoIe, carriesSm (smName 0xc1), hasIe requestTypeIe], [requestIs initialEmergency, requestIs existingEmergency, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes maInfoIe]),
   ([payloadIs n1SmInformation, hasForTransport requestItem, carriesSm (smName 0xc9)], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes requestTypeIe]),
   ([payloadIs n1SmInformation, hasForTransport maInfoIe, carriesSm (smName 0xc9), hasIe requestTypeIe], [requestIs initialEmergency, requestIs existingEmergency, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes maInfoIe]),
   ([payloadIs n1SmInformation, hasForTransport napsItem, carriesSm (smName 0xc1)], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes napsIe])]
/-- With a 5GSM message, the UE gives the PDU session information that it has: PDU session ID, old PDU session ID, S-NSSAI, mapped S-NSSAI, DNN, request type, alternative S-NSSAI, MA PDU session information, non-3GPP access path switching indication; the S-NSSAI, mapped S-NSSAI and DNN only with the request types initial request, existing PDU session or MA PDU request and when not registered for onboarding services in SNPN, the request type and the MA PDU session information only with a PDU SESSION ESTABLISHMENT or MODIFICATION REQUEST, the latter only beside a request type other than the emergency ones, the path switching indication only with a PDU SESSION ESTABLISHMENT REQUEST. -/
abbrev givesSessionInformation : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩, ⟨"24.501", "8.2.10.5"⟩, ⟨"24.501", "8.2.10.6"⟩, ⟨"24.501", "8.2.10.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesSessionInformationCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (hasForTransport sessionIdIe, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes sessionIdIe, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (hasForTransport sessionIdIe, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes sessionIdIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSessionInformation.watch : Watch givesSessionInformation where read := transportAbout (givesSessionInformationCases.flatMap (·.2.2)) isUe ulAtUe

def setsSessionIdCases : List StepCase :=
  [([payloadIs n1SmInformation, hasIe sessionIdIe], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds itsSessionId])]
/-- The PDU session ID IE that goes with a 5GSM message holds the PDU session identity of that message. -/
abbrev setsSessionId : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase setsSessionIdCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (hasIe sessionIdIe, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds itsSessionId, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (hasIe sessionIdIe, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds itsSessionId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsSessionId.watch : Watch setsSessionId where read := transportAbout (setsSessionIdCases.flatMap (·.2.2)) isUe ulAtUe

def setsSessionValuesCases : List StepCase :=
  [([payloadIs n1SmInformation, hasIe oldSessionIdIe], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds oldValue]),
   ([payloadIs n1SmInformation, hasIe alternativeIe], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds alternativeValue]),
   ([payloadIs n1SmInformation, hasIe sliceIe], [hasIe alternativeIe, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds sliceValue]),
   ([payloadIs n1SmInformation, hasIe dnnIe], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds dnnValue]),
   ([payloadIs n1SmInformation, hasIe requestTypeIe], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds requestValue]),
   ([payloadIs n1SmInformation, hasIe maInfoIe], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds maValue])]
/-- Each element of PDU session information that the UE includes has its value: the old PDU session ID; the alternative S-NSSAI, with the S-NSSAI to be replaced in the S-NSSAI IE; the S-NSSAI chosen for the PDU session from the allowed NSSAI of the current PLMN or SNPN, with its mapped S-NSSAI; the DNN; the request type; the MA PDU session information. -/
abbrev setsSessionValues : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase setsSessionValuesCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (hasIe oldSessionIdIe, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds oldValue, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (hasIe oldSessionIdIe, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds oldValue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsSessionValues.watch : Watch setsSessionValues where read := transportAbout (setsSessionValuesCases.flatMap (·.2.2)) isUe ulAtUe

def elementsOnlyWithCases : List StepCase :=
  [([payloadIs n1SmInformation], [carriesSm (smName 0xc1), carriesSm (smName 0xc9), payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes requestTypeIe]),
   ([payloadIs n1SmInformation], [carriesSm (smName 0xc1), carriesSm (smName 0xc9), payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes maInfoIe]),
   ([payloadIs n1SmInformation], [carriesSm (smName 0xc1), payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes napsIe])]
/-- Only a PDU SESSION ESTABLISHMENT REQUEST or a PDU SESSION MODIFICATION REQUEST goes with a request type or MA PDU session information, and only a PDU SESSION ESTABLISHMENT REQUEST with the non-3GPP access path switching indication. -/
abbrev elementsOnlyWith : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase elementsOnlyWithCases
  demands x := x.done = false
  respected := { facts := [(payloadIs n1SmInformation, true), (carriesSm (smName 0xc1), false), (carriesSm (smName 0xc9), false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes requestTypeIe, done := false }
  broken := { facts := [(payloadIs n1SmInformation, true), (carriesSm (smName 0xc1), false), (carriesSm (smName 0xc9), false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes requestTypeIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsOnlyWith.watch : Watch elementsOnlyWith where read := transportAbout (elementsOnlyWithCases.flatMap (·.2.2)) isUe ulAtUe

def givesPathSwitchingCases : List StepCase :=
  [([payloadIs n1SmInformation, carriesSm (smName 0xc1), supportsNaps, amfSupportsNaps], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes napsIe, ulHolds napsBit])]
/-- When the UE supports non-3GPP access path switching for the PDU session and the AMF said it supports it too, the PDU SESSION ESTABLISHMENT REQUEST goes with the Non-3GPP access path switching indication IE, its NAPS bit set. -/
abbrev givesPathSwitching : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesPathSwitchingCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (carriesSm (smName 0xc1), true), (supportsNaps, true), (amfSupportsNaps, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes napsIe, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (carriesSm (smName 0xc1), true), (supportsNaps, true), (amfSupportsNaps, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes napsIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPathSwitching.watch : Watch givesPathSwitching where read := transportAbout (givesPathSwitchingCases.flatMap (·.2.2)) isUe ulAtUe

def acknowledgesSorCases : List StepCase :=
  [([payloadIs sorContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds sorAcknowledgement, ulHolds mssiBit]),
   ([payloadIs sorContainer, supportsCredentialsHolder, snpnMode], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds mssnpnsiBit]),
   ([payloadIs sorContainer, supportsLocalizedSnpn], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds mssnpnsilsBit])]
/-- A SOR transparent container that the UE sends is the acknowledgement of the steering of roaming information, with the ME support of SOR-CMCI indicator set; the ME support of SOR-SNPN-SI indicator set when the UE supports access to an SNPN with credentials from a credentials holder and operates in SNPN access operation mode; the ME support of SOR-SNPN-SI-LS indicator set when it supports access to an SNPN for localized services. -/
abbrev acknowledgesSor : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩, ⟨"24.501", "5.4.5.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase acknowledgesSorCases
  demands x := x.done = true
  respected := { facts := [(payloadIs sorContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds sorAcknowledgement, done := true }
  broken := { facts := [(payloadIs sorContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds sorAcknowledgement, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgesSor.watch : Watch acknowledgesSor where read := transportAbout (acknowledgesSorCases.flatMap (·.2.2)) isUe ulAtUe

def maySignalSnpnSiCases : List StepCase :=
  [([payloadIs sorContainer, supportsCredentialsHolder], [snpnMode, payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds mssnpnsiBit])]
/-- A UE that supports access to an SNPN with credentials from a credentials holder, and does not operate in SNPN access operation mode, may set the ME support of SOR-SNPN-SI indicator in its acknowledgement. -/
abbrev maySignalSnpnSi : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩, ⟨"24.501", "5.4.5.3.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase maySignalSnpnSiCases
  demands x := x.done = true
  respected := { facts := [(payloadIs sorContainer, true), (supportsCredentialsHolder, true), (snpnMode, false), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds mssnpnsiBit, done := true }
  broken := { facts := [(payloadIs sorContainer, true), (supportsCredentialsHolder, true), (snpnMode, false), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds mssnpnsiBit, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySignalSnpnSi.watch : Watch maySignalSnpnSi where read := transportAbout (maySignalSnpnSiCases.flatMap (·.2.2)) isUe ulAtUe

def acknowledgesUpuCases : List StepCase :=
  [([payloadIs upuContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds upuAcknowledgement]),
   ([payloadIs upuContainer, supportsUpuProtection], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulHolds uhpBit])]
/-- A UE parameters update transparent container that the UE sends is the acknowledgement of the UE parameters update data, with the UHP bit set when the UE supports UE parameters update header protection. -/
abbrev acknowledgesUpu : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase acknowledgesUpuCases
  demands x := x.done = true
  respected := { facts := [(payloadIs upuContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds upuAcknowledgement, done := true }
  broken := { facts := [(payloadIs upuContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulHolds upuAcknowledgement, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgesUpu.watch : Watch acknowledgesUpu where read := transportAbout (acknowledgesUpuCases.flatMap (·.2.2)) isUe ulAtUe

def ulHasSessionIdCases : List StepCase :=
  [([payloadIs n1SmInformation], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes sessionIdIe]),
   ([payloadIs ciotContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes sessionIdIe])]
/-- The UL NAS TRANSPORT has the PDU session ID IE when it carries N1 SM information or a CIoT user data container. -/
abbrev ulHasSessionId : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulHasSessionIdCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes sessionIdIe, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes sessionIdIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulHasSessionId.watch : Watch ulHasSessionId where read := transportAbout (ulHasSessionIdCases.flatMap (·.2.2)) isUe ulAtUe

def ulHasOldSessionIdCases : List StepCase :=
  [([payloadIs n1SmInformation, carriesSm (smName 0xc1), afterReactivation], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes oldSessionIdIe])]
/-- The UL NAS TRANSPORT has the Old PDU session ID IE when it carries a PDU SESSION ESTABLISHMENT REQUEST sent after a PDU SESSION MODIFICATION COMMAND with 5GSM cause #39 reactivation requested. -/
abbrev ulHasOldSessionId : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulHasOldSessionIdCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (carriesSm (smName 0xc1), true), (afterReactivation, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes oldSessionIdIe, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (carriesSm (smName 0xc1), true), (afterReactivation, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes oldSessionIdIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulHasOldSessionId.watch : Watch ulHasOldSessionId where read := transportAbout (ulHasOldSessionIdCases.flatMap (·.2.2)) isUe ulAtUe

def ulHasRequestTypeCases : List StepCase :=
  [([hasIe sessionIdIe, carriesSm (smName 0xc1)], [], [ulIncludes requestTypeIe]),
   ([hasIe sessionIdIe, carriesSm (smName 0xc9)], [dataOffChange], [ulIncludes requestTypeIe])]
/-- With the PDU session ID IE, the UL NAS TRANSPORT has the Request type IE when it carries a PDU SESSION ESTABLISHMENT REQUEST, or a PDU SESSION MODIFICATION REQUEST that does not indicate a change of 3GPP PS data off UE status. -/
abbrev ulHasRequestType : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulHasRequestTypeCases
  demands x := x.done = true
  respected := { facts := [(hasIe sessionIdIe, true), (carriesSm (smName 0xc1), true)], deed := ulIncludes requestTypeIe, done := true }
  broken := { facts := [(hasIe sessionIdIe, true), (carriesSm (smName 0xc1), true)], deed := ulIncludes requestTypeIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulHasRequestType.watch : Watch ulHasRequestType where read := transportAbout (ulHasRequestTypeCases.flatMap (·.2.2)) isUe ulAtUe

def ulMayHaveSliceAndDnnCases : List StepCase :=
  [([payloadIs n1SmInformation, requestIs initialRequest], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes sliceIe, ulIncludes dnnIe]),
   ([payloadIs n1SmInformation, requestIs existingSession], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs initialRequest, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes sliceIe, ulIncludes dnnIe]),
   ([payloadIs n1SmInformation, requestIs maRequest], [registeredForOnboarding, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest], [ulIncludes sliceIe, ulIncludes dnnIe])]
/-- With N1 SM information and the request type initial request, existing PDU session or MA PDU request, a UE not registered for onboarding services in SNPN may include the S-NSSAI IE and the DNN IE. -/
abbrev ulMayHaveSliceAndDnn : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.5"⟩, ⟨"24.501", "8.2.10.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ulMayHaveSliceAndDnnCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (requestIs initialRequest, true), (registeredForOnboarding, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false), (requestIs existingSession, false), (requestIs initialEmergency, false), (requestIs existingEmergency, false), (requestIs modificationRequest, false), (requestIs maRequest, false)], deed := ulIncludes sliceIe, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (requestIs initialRequest, true), (registeredForOnboarding, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false), (requestIs existingSession, false), (requestIs initialEmergency, false), (requestIs existingEmergency, false), (requestIs modificationRequest, false), (requestIs maRequest, false)], deed := ulIncludes sliceIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulMayHaveSliceAndDnn.watch : Watch ulMayHaveSliceAndDnn where read := transportAbout (ulMayHaveSliceAndDnnCases.flatMap (·.2.2)) isUe ulAtUe

def ulSliceAndDnnOnlyThenCases : List StepCase :=
  [([], [payloadIs n1SmInformation], [ulIncludes sliceIe, ulIncludes dnnIe]),
   ([payloadIs n1SmInformation], [requestIs initialRequest, requestIs existingSession, requestIs maRequest, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes sliceIe, ulIncludes dnnIe]),
   ([payloadIs n1SmInformation, registeredForOnboarding], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes sliceIe, ulIncludes dnnIe])]
/-- Otherwise the UL NAS TRANSPORT has neither S-NSSAI IE nor DNN IE: not with another payload than N1 SM information, nor with another request type or none, nor from a UE registered for onboarding services in SNPN. -/
abbrev ulSliceAndDnnOnlyThen : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.5"⟩, ⟨"24.501", "8.2.10.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulSliceAndDnnOnlyThenCases
  demands x := x.done = false
  respected := { facts := [(payloadIs n1SmInformation, false)], deed := ulIncludes sliceIe, done := false }
  broken := { facts := [(payloadIs n1SmInformation, false)], deed := ulIncludes sliceIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulSliceAndDnnOnlyThen.watch : Watch ulSliceAndDnnOnlyThen where read := transportAbout (ulSliceAndDnnOnlyThenCases.flatMap (·.2.2)) isUe ulAtUe

def ulHasAdditionalInformationCases : List StepCase :=
  [([payloadIs lppContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes additionalInfoIe]),
   ([payloadIs slppContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs multiplePayloads], [ulIncludes additionalInfoIe])]
/-- An UL NAS TRANSPORT with an LPP or SLPP message container has the Additional information IE. -/
abbrev ulHasAdditionalInformation : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulHasAdditionalInformationCases
  demands x := x.done = true
  respected := { facts := [(payloadIs lppContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes additionalInfoIe, done := true }
  broken := { facts := [(payloadIs lppContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes additionalInfoIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulHasAdditionalInformation.watch : Watch ulHasAdditionalInformation where read := transportAbout (ulHasAdditionalInformationCases.flatMap (·.2.2)) isUe ulAtUe

def ulMayHaveAdditionalInformationCases : List StepCase :=
  [([payloadIs lcsContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes additionalInfoIe]),
   ([payloadIs uppCmiContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes additionalInfoIe])]
/-- With a location services message container or a UPP-CMI container, the UL NAS TRANSPORT may have the Additional information IE. -/
abbrev ulMayHaveAdditionalInformation : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ulMayHaveAdditionalInformationCases
  demands x := x.done = true
  respected := { facts := [(payloadIs lcsContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes additionalInfoIe, done := true }
  broken := { facts := [(payloadIs lcsContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes additionalInfoIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulMayHaveAdditionalInformation.watch : Watch ulMayHaveAdditionalInformation where read := transportAbout (ulMayHaveAdditionalInformationCases.flatMap (·.2.2)) isUe ulAtUe

def ulAdditionalInformationOnlyThenCases : List StepCase :=
  [([], [payloadIs lppContainer, payloadIs slppContainer, payloadIs lcsContainer, payloadIs uppCmiContainer], [ulIncludes additionalInfoIe])]
/-- With another payload than these four, the UL NAS TRANSPORT has no Additional information IE. -/
abbrev ulAdditionalInformationOnlyThen : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulAdditionalInformationOnlyThenCases
  demands x := x.done = false
  respected := { facts := [(payloadIs lppContainer, false), (payloadIs slppContainer, false), (payloadIs lcsContainer, false), (payloadIs uppCmiContainer, false)], deed := ulIncludes additionalInfoIe, done := false }
  broken := { facts := [(payloadIs lppContainer, false), (payloadIs slppContainer, false), (payloadIs lcsContainer, false), (payloadIs uppCmiContainer, false)], deed := ulIncludes additionalInfoIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulAdditionalInformationOnlyThen.watch : Watch ulAdditionalInformationOnlyThen where read := transportAbout (ulAdditionalInformationOnlyThenCases.flatMap (·.2.2)) isUe ulAtUe

def ulMayHaveMaInformationCases : List StepCase :=
  [([hasIe requestTypeIe, carriesSm (smName 0xc1)], [requestIs initialEmergency, requestIs existingEmergency], [ulIncludes maInfoIe]),
   ([hasIe requestTypeIe, carriesSm (smName 0xc9)], [requestIs initialEmergency, requestIs existingEmergency], [ulIncludes maInfoIe])]
/-- The UE may include the MA PDU session information IE beside a Request type IE that is not one of the two emergency request types, and with a PDU SESSION ESTABLISHMENT or MODIFICATION REQUEST. -/
abbrev ulMayHaveMaInformation : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.8"⟩, ⟨"24.501", "5.4.5.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ulMayHaveMaInformationCases
  demands x := x.done = true
  respected := { facts := [(hasIe requestTypeIe, true), (carriesSm (smName 0xc1), true), (requestIs initialEmergency, false), (requestIs existingEmergency, false)], deed := ulIncludes maInfoIe, done := true }
  broken := { facts := [(hasIe requestTypeIe, true), (carriesSm (smName 0xc1), true), (requestIs initialEmergency, false), (requestIs existingEmergency, false)], deed := ulIncludes maInfoIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulMayHaveMaInformation.watch : Watch ulMayHaveMaInformation where read := transportAbout (ulMayHaveMaInformationCases.flatMap (·.2.2)) isUe ulAtUe

def ulMaInformationOnlyThenCases : List StepCase :=
  [([], [hasIe requestTypeIe], [ulIncludes maInfoIe]),
   ([requestIs initialEmergency], [requestIs initialRequest, requestIs existingSession, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes maInfoIe]),
   ([requestIs existingEmergency], [requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs modificationRequest, requestIs maRequest], [ulIncludes maInfoIe])]
/-- Without a Request type IE, or with an emergency request type, the UL NAS TRANSPORT has no MA PDU session information IE. -/
abbrev ulMaInformationOnlyThen : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulMaInformationOnlyThenCases
  demands x := x.done = false
  respected := { facts := [(hasIe requestTypeIe, false)], deed := ulIncludes maInfoIe, done := false }
  broken := { facts := [(hasIe requestTypeIe, false)], deed := ulIncludes maInfoIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulMaInformationOnlyThen.watch : Watch ulMaInformationOnlyThen where read := transportAbout (ulMaInformationOnlyThenCases.flatMap (·.2.2)) isUe ulAtUe

def ulMayHaveReleaseAssistanceCases : List StepCase :=
  [([], [], [ulIncludes raiIe])]
/-- The UE may include the Release assistance indication IE, to say that no further uplink or downlink data is expected, or that only a single downlink transmission is. -/
abbrev ulMayHaveReleaseAssistance : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.9"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ulMayHaveReleaseAssistanceCases
  demands x := x.done = true
  respected := { facts := [], deed := ulIncludes raiIe, done := true }
  broken := { facts := [], deed := ulIncludes raiIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulMayHaveReleaseAssistance.watch : Watch ulMayHaveReleaseAssistance where read := transportAbout (ulMayHaveReleaseAssistanceCases.flatMap (·.2.2)) isUe ulAtUe

def ulMayHavePathSwitchingCases : List StepCase :=
  [([payloadIs n1SmInformation, carriesSm (smName 0xc1)], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes napsIe])]
/-- With N1 SM information, a PDU SESSION ESTABLISHMENT REQUEST, the UE may include the Non-3GPP access path switching indication IE. -/
abbrev ulMayHavePathSwitching : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.10"⟩, ⟨"24.501", "5.4.5.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ulMayHavePathSwitchingCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (carriesSm (smName 0xc1), true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes napsIe, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (carriesSm (smName 0xc1), true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes napsIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulMayHavePathSwitching.watch : Watch ulMayHavePathSwitching where read := transportAbout (ulMayHavePathSwitchingCases.flatMap (·.2.2)) isUe ulAtUe

def ulPathSwitchingOnlyThenCases : List StepCase :=
  [([], [payloadIs n1SmInformation], [ulIncludes napsIe])]
/-- With another payload than N1 SM information, the UL NAS TRANSPORT has no Non-3GPP access path switching indication IE. -/
abbrev ulPathSwitchingOnlyThen : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulPathSwitchingOnlyThenCases
  demands x := x.done = false
  respected := { facts := [(payloadIs n1SmInformation, false)], deed := ulIncludes napsIe, done := false }
  broken := { facts := [(payloadIs n1SmInformation, false)], deed := ulIncludes napsIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulPathSwitchingOnlyThen.watch : Watch ulPathSwitchingOnlyThen where read := transportAbout (ulPathSwitchingOnlyThenCases.flatMap (·.2.2)) isUe ulAtUe

def ulHasAlternativeSliceCases : List StepCase :=
  [([payloadIs n1SmInformation, canGiveAlternative], [payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs lcsContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes alternativeIe])]
/-- A UE that can give an alternative S-NSSAI of the S-NSSAI to be replaced includes the Alternative S-NSSAI IE. -/
abbrev ulHasAlternativeSlice : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulHasAlternativeSliceCases
  demands x := x.done = true
  respected := { facts := [(payloadIs n1SmInformation, true), (canGiveAlternative, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes alternativeIe, done := true }
  broken := { facts := [(payloadIs n1SmInformation, true), (canGiveAlternative, true), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs lcsContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes alternativeIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulHasAlternativeSlice.watch : Watch ulHasAlternativeSlice where read := transportAbout (ulHasAlternativeSliceCases.flatMap (·.2.2)) isUe ulAtUe

def ulMayHavePayloadInformationCases : List StepCase :=
  [([payloadIs lcsContainer], [payloadIs n1SmInformation, payloadIs smsPayload, payloadIs lppContainer, payloadIs sorContainer, payloadIs policyContainer, payloadIs upuContainer, payloadIs ciotContainer, payloadIs slaaContainer, payloadIs eventNotification, payloadIs uppCmiContainer, payloadIs slppContainer, payloadIs multiplePayloads], [ulIncludes payloadInfoIe])]
/-- With a location services message container, the UE may include the Payload container information IE. -/
abbrev ulMayHavePayloadInformation : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.12"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ulMayHavePayloadInformationCases
  demands x := x.done = true
  respected := { facts := [(payloadIs lcsContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes payloadInfoIe, done := true }
  broken := { facts := [(payloadIs lcsContainer, true), (payloadIs n1SmInformation, false), (payloadIs smsPayload, false), (payloadIs lppContainer, false), (payloadIs sorContainer, false), (payloadIs policyContainer, false), (payloadIs upuContainer, false), (payloadIs ciotContainer, false), (payloadIs slaaContainer, false), (payloadIs eventNotification, false), (payloadIs uppCmiContainer, false), (payloadIs slppContainer, false), (payloadIs multiplePayloads, false)], deed := ulIncludes payloadInfoIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulMayHavePayloadInformation.watch : Watch ulMayHavePayloadInformation where read := transportAbout (ulMayHavePayloadInformationCases.flatMap (·.2.2)) isUe ulAtUe

def ulPayloadInformationOnlyThenCases : List StepCase :=
  [([], [payloadIs lcsContainer], [ulIncludes payloadInfoIe])]
/-- With another payload, the UL NAS TRANSPORT has no Payload container information IE. -/
abbrev ulPayloadInformationOnlyThen : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "8.2.10.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ulPayloadInformationOnlyThenCases
  demands x := x.done = false
  respected := { facts := [(payloadIs lcsContainer, false)], deed := ulIncludes payloadInfoIe, done := false }
  broken := { facts := [(payloadIs lcsContainer, false)], deed := ulIncludes payloadInfoIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulPayloadInformationOnlyThen.watch : Watch ulPayloadInformationOnlyThen where read := transportAbout (ulPayloadInformationOnlyThenCases.flatMap (·.2.2)) isUe ulAtUe

def barredSendsNothingCases : List StepCase :=
  [([transportBarredHere], [forSmsOnCategory6], [ulSent]),
   ([transportBarredHere, forSmsOnCategory6], [(registered .non)], [ulSent]),
   ([transportBarredHere, forSmsOnCategory6, (registered .gpp), (registered .non)], [], [(ulSent.over .gpp)])]
/-- While the access attempt is barred, also when barring holds for all access categories but 0, or 0 and 2, and the attempt is of another one, the UE does not start the UE-initiated NAS transport; for a mobile originated SMS of access category 6 when registered over both accesses, it may still send it over non-3GPP access. -/
abbrev barredSendsNothing : Rule (Step transportBarred) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase barredSendsNothingCases
  demands x := x.done = false
  respected := { facts := [(transportBarredHere, true), (forSmsOnCategory6, false)], deed := ulSent, done := false }
  broken := { facts := [(transportBarredHere, true), (forSmsOnCategory6, false)], deed := ulSent, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredSendsNothing.watch : Watch barredSendsNothing where read := transportAbout (barredSendsNothingCases.flatMap (·.2.2)) isUe transportBarred

def barredStaysInCellCases : List StepCase :=
  [([transportBarredHere], [], [performs staysInCell, performs cellReselection])]
/-- While the access attempt for the NAS transport is barred, the UE stays in the current serving cell and applies the normal cell reselection process. -/
abbrev barredStaysInCell : Rule (Step transportBarred) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase barredStaysInCellCases
  demands x := x.done = true
  respected := { facts := [(transportBarredHere, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(transportBarredHere, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredStaysInCell.watch : Watch barredStaysInCell where read := transportAbout (barredStaysInCellCases.flatMap (·.2.2)) isUe transportBarred

def barredSmsOverNon3gppCases : List StepCase :=
  [([transportBarredHere, forSmsOnCategory6, (registered .gpp), (registered .non), (smsAvailableOver .non)], [], [(ulSent.over .non)])]
/-- When the barred attempt is of access category 6 for a mobile originated SMS and the UE is registered over both accesses, it may send the UL NAS TRANSPORT over non-3GPP access, if available. -/
abbrev barredSmsOverNon3gpp : Rule (Step transportBarred) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase barredSmsOverNon3gppCases
  demands x := x.done = true
  respected := { facts := [(transportBarredHere, true), (forSmsOnCategory6, true), ((registered .gpp), true), ((registered .non), true), ((smsAvailableOver .non), true)], deed := (ulSent.over .non), done := true }
  broken := { facts := [(transportBarredHere, true), (forSmsOnCategory6, true), ((registered .gpp), true), ((registered .non), true), ((smsAvailableOver .non), true)], deed := (ulSent.over .non), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredSmsOverNon3gpp.watch : Watch barredSmsOverNon3gpp where read := transportAbout (barredSmsOverNon3gppCases.flatMap (·.2.2)) isUe transportBarred

def unbarredSendsCases : List StepCase :=
  [([freedBy freedByBarring], [freedBy freedByUpdate, freedBy freedByT3447, freedBy freedByT3346], [ulSent])]
/-- Once lower layers say that the barring is alleviated, the UE starts the UE-initiated NAS transport that it still has to perform. -/
abbrev unbarredSends : Rule (Step transportFreed) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unbarredSendsCases
  demands x := x.done = true
  respected := { facts := [(freedBy freedByBarring, true), (freedBy freedByUpdate, false), (freedBy freedByT3447, false), (freedBy freedByT3346, false)], deed := ulSent, done := true }
  broken := { facts := [(freedBy freedByBarring, true), (freedBy freedByUpdate, false), (freedBy freedByT3447, false), (freedBy freedByT3346, false)], deed := ulSent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unbarredSends.watch : Watch unbarredSends where read := transportAbout (unbarredSendsCases.flatMap (·.2.2)) isUe transportFreed

def suspendedAbortsCases : List StepCase :=
  [([], [], [aborts transportProcedure])]
/-- When lower layers say that the RRC connection is suspended, the UE aborts the UE-initiated NAS transport. -/
abbrev suspendedAborts : Rule (Step transportSuspended) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase suspendedAbortsCases
  demands x := x.done = true
  respected := { facts := [], deed := aborts transportProcedure, done := true }
  broken := { facts := [], deed := aborts transportProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedAborts.watch : Watch suspendedAborts where read := transportAbout (suspendedAbortsCases.flatMap (·.2.2)) isUe transportSuspended

def calculatesMacCases : List StepCase :=
  [([], [], [performs macCalculation, givesMacDown, increments uplinkCount])]
/-- When lower layers ask for a NAS MAC, the UE calculates it as 33.501 says, gives it to lower layers with the 5 least significant bits of the uplink NAS COUNT used, and then increments the uplink NAS COUNT by one. -/
abbrev calculatesMac : Rule (Step macAsked) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase calculatesMacCases
  demands x := x.done = true
  respected := { facts := [], deed := performs macCalculation, done := true }
  broken := { facts := [], deed := performs macCalculation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def calculatesMac.watch : Watch calculatesMac where read := transportAbout (calculatesMacCases.flatMap (·.2.2)) isUe macAsked

def holdsDuringT3447Cases : List StepCase :=
  [([(runs t3447)], [toCarry n1SmInformation, highPriority, pagedConnection, reachedWhileConnected, exceptionData], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation, requestIs initialRequest], [highPriority, pagedConnection, reachedWhileConnected, exceptionData, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation, requestIs existingSession], [highPriority, pagedConnection, reachedWhileConnected, exceptionData, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation, requestIs maRequest], [highPriority, pagedConnection, reachedWhileConnected, exceptionData, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation, requestIs modificationRequest], [emergencySession, highPriority, pagedConnection, reachedWhileConnected, exceptionData, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs maRequest], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation], [hasIe requestTypeIe, dataOffChange, highPriority, pagedConnection, reachedWhileConnected, exceptionData, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulSent]),
   ([(runs t3447)], [toCarry n1SmInformation, highPriority, pagedConnection, reachedWhileConnected, nbN1], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation, requestIs initialRequest], [highPriority, pagedConnection, reachedWhileConnected, nbN1, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation, requestIs existingSession], [highPriority, pagedConnection, reachedWhileConnected, nbN1, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation, requestIs maRequest], [highPriority, pagedConnection, reachedWhileConnected, nbN1, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation, requestIs modificationRequest], [emergencySession, highPriority, pagedConnection, reachedWhileConnected, nbN1, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs maRequest], [ulSent]),
   ([(runs t3447), toCarry n1SmInformation], [hasIe requestTypeIe, dataOffChange, highPriority, pagedConnection, reachedWhileConnected, nbN1, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulSent])]
/-- While T3447 runs, the UE sends no UL NAS TRANSPORT, unless it carries N1 SM information with an emergency request type, a modification request for an emergency PDU session, or no request type to indicate a change of 3GPP PS data off UE status; unless the UE is configured for high priority access, paging started the current connection, it receives mobile terminated signalling or downlink data in 5GMM-CONNECTED mode, or in NB-N1 mode it may use exception data reporting. -/
abbrev holdsDuringT3447 : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase holdsDuringT3447Cases
  demands x := x.done = false
  respected := { facts := [((runs t3447), true), (toCarry n1SmInformation, false), (highPriority, false), (pagedConnection, false), (reachedWhileConnected, false), (exceptionData, false)], deed := ulSent, done := false }
  broken := { facts := [((runs t3447), true), (toCarry n1SmInformation, false), (highPriority, false), (pagedConnection, false), (reachedWhileConnected, false), (exceptionData, false)], deed := ulSent, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdsDuringT3447.watch : Watch holdsDuringT3447 where read := transportAbout (holdsDuringT3447Cases.flatMap (·.2.2)) isUe ulAtUe

def holdsDuringT3346Cases : List StepCase :=
  [([(runs t3346)], [toCarry n1SmInformation, highPriority], [ulSent]),
   ([(runs t3346), toCarry n1SmInformation, requestIs initialRequest], [highPriority, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulSent]),
   ([(runs t3346), toCarry n1SmInformation, requestIs existingSession], [highPriority, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulSent]),
   ([(runs t3346), toCarry n1SmInformation, requestIs maRequest], [highPriority, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest], [ulSent]),
   ([(runs t3346), toCarry n1SmInformation, requestIs modificationRequest], [emergencySession, highPriority, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs maRequest], [ulSent]),
   ([(runs t3346), toCarry n1SmInformation], [hasIe requestTypeIe, dataOffChange, highPriority, toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads], [ulSent])]
/-- While T3346 runs, the UE sends no UL NAS TRANSPORT, unless it carries N1 SM information with an emergency request type, a modification request for an emergency PDU session, or no request type to indicate a change of 3GPP PS data off UE status, or unless the UE is configured for high priority access. -/
abbrev holdsDuringT3346 : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase holdsDuringT3346Cases
  demands x := x.done = false
  respected := { facts := [((runs t3346), true), (toCarry n1SmInformation, false), (highPriority, false)], deed := ulSent, done := false }
  broken := { facts := [((runs t3346), true), (toCarry n1SmInformation, false), (highPriority, false)], deed := ulSent, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdsDuringT3346.watch : Watch holdsDuringT3346 where read := transportAbout (holdsDuringT3346Cases.flatMap (·.2.2)) isUe ulAtUe

def holdsForEmergencyUpdateCases : List StepCase :=
  [([toCarry n1SmInformation, requestIs initialRequest, updatePendingForSlicing, hasEmergencySession], [toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest, requestIs maRequest], [ulSent]),
   ([toCarry n1SmInformation, requestIs maRequest, updatePendingForSlicing, hasEmergencySession], [toCarry smsPayload, toCarry lppContainer, toCarry sorContainer, toCarry policyContainer, toCarry upuContainer, toCarry lcsContainer, toCarry ciotContainer, toCarry slaaContainer, toCarry eventNotification, toCarry uppCmiContainer, toCarry slppContainer, toCarry multiplePayloads, requestIs initialRequest, requestIs existingSession, requestIs initialEmergency, requestIs existingEmergency, requestIs modificationRequest], [ulSent])]
/-- While a registration for mobility and periodic registration update is pending after new network slicing information with a re-registration request, and an emergency PDU session exists, the UE does not send an UL NAS TRANSPORT with N1 SM information and the request type initial request or MA PDU request. -/
abbrev holdsForEmergencyUpdate : Rule (Step ulAtUe) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase holdsForEmergencyUpdateCases
  demands x := x.done = false
  respected := { facts := [(toCarry n1SmInformation, true), (requestIs initialRequest, true), (updatePendingForSlicing, true), (hasEmergencySession, true), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false), (requestIs existingSession, false), (requestIs initialEmergency, false), (requestIs existingEmergency, false), (requestIs modificationRequest, false), (requestIs maRequest, false)], deed := ulSent, done := false }
  broken := { facts := [(toCarry n1SmInformation, true), (requestIs initialRequest, true), (updatePendingForSlicing, true), (hasEmergencySession, true), (toCarry smsPayload, false), (toCarry lppContainer, false), (toCarry sorContainer, false), (toCarry policyContainer, false), (toCarry upuContainer, false), (toCarry lcsContainer, false), (toCarry ciotContainer, false), (toCarry slaaContainer, false), (toCarry eventNotification, false), (toCarry uppCmiContainer, false), (toCarry slppContainer, false), (toCarry multiplePayloads, false), (requestIs existingSession, false), (requestIs initialEmergency, false), (requestIs existingEmergency, false), (requestIs modificationRequest, false), (requestIs maRequest, false)], deed := ulSent, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holdsForEmergencyUpdate.watch : Watch holdsForEmergencyUpdate where read := transportAbout (holdsForEmergencyUpdateCases.flatMap (·.2.2)) isUe ulAtUe

def maySendWhenFreedCases : List StepCase :=
  [([freedBy freedByUpdate], [freedBy freedByT3447, freedBy freedByT3346, freedBy freedByBarring], [ulSent]),
   ([freedBy freedByT3447], [freedBy freedByUpdate, freedBy freedByT3346, freedBy freedByBarring], [ulSent]),
   ([freedBy freedByT3346], [freedBy freedByUpdate, freedBy freedByT3447, freedBy freedByBarring], [ulSent])]
/-- An UL NAS TRANSPORT still needed can be sent after a successful registration for mobility and periodic registration update, when T3447 expires or is stopped, or when T3346 expires. -/
abbrev maySendWhenFreed : Rule (Step transportFreed) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase maySendWhenFreedCases
  demands x := x.done = true
  respected := { facts := [(freedBy freedByUpdate, true), (freedBy freedByT3447, false), (freedBy freedByT3346, false), (freedBy freedByBarring, false)], deed := ulSent, done := true }
  broken := { facts := [(freedBy freedByUpdate, true), (freedBy freedByT3447, false), (freedBy freedByT3346, false), (freedBy freedByBarring, false)], deed := ulSent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySendWhenFreed.watch : Watch maySendWhenFreed where read := transportAbout (maySendWhenFreedCases.flatMap (·.2.2)) isUe transportFreed

def failureElsewhereUpdatesCases : List StepCase :=
  [([taiChanged], [inTaiList], [aborts transportProcedure, (mobility (comesToSend registrationRequestName))]),
   ([taiChanged, inTaiList, inPartiallyAllowedSlice, outsideTasOfSlice], [], [aborts transportProcedure])]
/-- When the UL NAS TRANSPORT fails to be transmitted and the current TAI changed and is not in the TAI list, the UE aborts the UE-initiated NAS transport and initiates a registration for mobility and periodic registration update; if the TAI is still in the list, it aborts it when the 5GSM message is of an S-NSSAI of the partially allowed NSSAI and the TAI is not in the TAs where it is allowed. -/
abbrev failureElsewhereUpdates : Rule (Step transportFails) where
  sources := [⟨"24.501", "5.4.5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase failureElsewhereUpdatesCases
  demands x := x.done = true
  respected := { facts := [(taiChanged, true), (inTaiList, false)], deed := aborts transportProcedure, done := true }
  broken := { facts := [(taiChanged, true), (inTaiList, false)], deed := aborts transportProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureElsewhereUpdates.watch : Watch failureElsewhereUpdates where read := transportAbout (failureElsewhereUpdatesCases.flatMap (·.2.2)) isUe transportFails

end FiveG.Nas
