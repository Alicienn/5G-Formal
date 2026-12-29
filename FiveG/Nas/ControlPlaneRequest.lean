import FiveG.Nas.Reading

/-! What CONTROL PLANE SERVICE REQUEST contains (24.501 5.6.1.2.2). -/
namespace FiveG.Nas

/-- In cases a, b and p, the control plane service type is "mobile terminating request" (1). -/
abbrev controlTypeTerminating : Rule (Step (sendsControlPlane [caseA, caseB, caseP])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsControlPlaneType 1]
  demands x := x.done = true
  respected := { facts := [], deed := setsControlPlaneType 1, done := true }
  broken := { facts := [], deed := setsControlPlaneType 1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlTypeTerminating.watch : Watch controlTypeTerminating where read := fun es => onlyAbout [setsControlPlaneType 1] (ueSteps (sendsControlPlane [caseA, caseB, caseP]) .whole es)

/-- The control plane service type is "mobile originating request" (0) in cases i, j, m and o; in case c, unless it is, in WB-N1 mode, for emergency services; in cases d and k, unless the Uplink data status IE indicates an emergency PDU session. -/
abbrev controlTypeOriginating : Rule (Step (sendsControlPlane [caseC, caseD, caseI, caseJ, caseK, caseM, caseO])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isFor [caseI, caseJ, caseM, caseO] ∨ x.is (serviceFor caseC) ∧ (x.isNot forEmergency ∨ x.isNot wbN1) ∨ x.isFor [caseD, caseK] ∧ x.isNot uplinkForEmergency) ∧ x.concerns [setsControlPlaneType 0]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseI, true)], deed := setsControlPlaneType 0, done := true }
  broken := { facts := [(serviceFor caseI, true)], deed := setsControlPlaneType 0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlTypeOriginating.watch : Watch controlTypeOriginating where read := fun es => onlyAbout [setsControlPlaneType 0] (ueSteps (sendsControlPlane [caseC, caseD, caseI, caseJ, caseK, caseM, caseO]) .whole es)

/-- The control plane service type is "emergency services" (2) in case c, in WB-N1 mode, when upper layers request emergency services; and in cases d and k when user data is pending via the user plane and an emergency PDU session is indicated in the Uplink data status IE. -/
abbrev controlTypeEmergency : Rule (Step (sendsControlPlane [caseC, caseD, caseK])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (serviceFor caseC) ∧ x.is wbN1 ∧ x.is forEmergency ∨ x.isFor [caseD, caseK] ∧ x.is uplinkForEmergency) ∧ x.concerns [setsControlPlaneType 2]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseC, true), (wbN1, true), (forEmergency, true)], deed := setsControlPlaneType 2, done := true }
  broken := { facts := [(serviceFor caseC, true), (wbN1, true), (forEmergency, true)], deed := setsControlPlaneType 2, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlTypeEmergency.watch : Watch controlTypeEmergency where read := fun es => onlyAbout [setsControlPlaneType 2] (ueSteps (sendsControlPlane [caseC, caseD, caseK]) .whole es)

/-- In case h, in WB-N1 mode and without a PDU session associated with control plane only indication, the control plane service type is "emergency services fallback" (3). -/
abbrev controlTypeFallback : Rule (Step (sendsControlPlane [caseH])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is wbN1 ∧ x.isNot hasControlPlaneOnly ∧ x.concerns [setsControlPlaneType 3]
  demands x := x.done = true
  respected := { facts := [(wbN1, true), (hasControlPlaneOnly, false)], deed := setsControlPlaneType 3, done := true }
  broken := { facts := [(wbN1, true), (hasControlPlaneOnly, false)], deed := setsControlPlaneType 3, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlTypeFallback.watch : Watch controlTypeFallback where read := fun es => onlyAbout [setsControlPlaneType 3] (ueSteps (sendsControlPlane [caseH]) .whole es)

/-- If the UE only has CIoT user data or SMS to send or, in cases c, d and i, a location services message, of not more than 254 octets and with no other optional IE, it includes the CIoT small data container IE, and not the Payload container type and Payload container IEs. -/
abbrev smallContainerUsed : Rule (Step (sendsControlPlane [caseA, caseB, caseC, caseD, caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((∃ n ∈ [ciotUserData, smsData], x.is (onlyToSend n)) ∨ x.is (onlyToSend locationData) ∧ x.isFor [caseC, caseD, caseI]) ∧ x.is fitsSmallContainer ∧ x.concerns [includes 0x6f]
  demands x := x.done = true
  respected := { facts := [(onlyToSend ciotUserData, true), (fitsSmallContainer, true)], deed := includes 0x6f, done := true }
  broken := { facts := [(onlyToSend ciotUserData, true), (fitsSmallContainer, true)], deed := includes 0x6f, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallContainerUsed.watch : Watch smallContainerUsed where read := fun es => onlyAbout [includes 0x6f] (ueSteps (sendsControlPlane [caseA, caseB, caseC, caseD, caseI]) .whole es)

/-- The Data type field of the CIoT small data container IE says what it contains: "control plane user data" (0) for CIoT user data, "SMS" (1) for SMS, "Location services message container" (2) for a location services message. -/
abbrev smallContainerType : Rule (Step (sendsControlPlane [caseA, caseB, caseC, caseD, caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is fitsSmallContainer ∧ ∃ n ∈ [ciotUserData, smsData, locationData], x.is (onlyToSend n) ∧ x.deed = setsDataType n
  demands x := x.done = true
  respected := { facts := [(fitsSmallContainer, true), (onlyToSend smsData, true)], deed := setsDataType 1, done := true }
  broken := { facts := [(fitsSmallContainer, true), (onlyToSend smsData, true)], deed := setsDataType 1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallContainerType.watch : Watch smallContainerType where read := fun es => onlyAbout ([ciotUserData, smsData, locationData].map setsDataType) (ueSteps (sendsControlPlane [caseA, caseB, caseC, caseD, caseI]) .whole es)

/-- For CIoT user data and location services messages, the CIoT small data container IE includes the Downlink data expected (DDX), if available. -/
abbrev smallContainerDdx : Rule (Step (sendsControlPlane [caseA, caseB, caseC, caseD, caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is fitsSmallContainer ∧ (∃ n ∈ [ciotUserData, locationData], x.is (onlyToSend n)) ∧ ∃ d ∈ [1, 2], x.is (ddxAvailable d) ∧ x.deed = setsDdx d
  demands x := x.done = true
  respected := { facts := [(fitsSmallContainer, true), (onlyToSend ciotUserData, true), (ddxAvailable 1, true)], deed := setsDdx 1, done := true }
  broken := { facts := [(fitsSmallContainer, true), (onlyToSend ciotUserData, true), (ddxAvailable 1, true)], deed := setsDdx 1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallContainerDdx.watch : Watch smallContainerDdx where read := fun es => onlyAbout ([1, 2].map setsDdx) (ueSteps (sendsControlPlane [caseA, caseB, caseC, caseD, caseI]) .whole es)

/-- For a location services message, the length of additional information of the CIoT small data container IE is that of the routing information that upper layers provide, with the routing information as additional information. -/
abbrev smallContainerRouting : Rule (Step (sendsControlPlane [caseA, caseB, caseC, caseD, caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is fitsSmallContainer ∧ x.is (onlyToSend locationData) ∧ x.is hasRouting ∧ x.concerns [givesRouting]
  demands x := x.done = true
  respected := { facts := [(fitsSmallContainer, true), (onlyToSend locationData, true), (hasRouting, true)], deed := givesRouting, done := true }
  broken := { facts := [(fitsSmallContainer, true), (onlyToSend locationData, true), (hasRouting, true)], deed := givesRouting, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallContainerRouting.watch : Watch smallContainerRouting where read := fun es => onlyAbout [givesRouting] (ueSteps (sendsControlPlane [caseA, caseB, caseC, caseD, caseI]) .whole es)

/-- For a location services message without routing information from upper layers, the length of additional information of the CIoT small data container IE is zero, and there is no additional information. -/
abbrev smallContainerNoRouting : Rule (Step (sendsControlPlane [caseA, caseB, caseC, caseD, caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is fitsSmallContainer ∧ x.is (onlyToSend locationData) ∧ x.isNot hasRouting ∧ x.concerns [givesRouting]
  demands x := x.done = false
  respected := { facts := [(fitsSmallContainer, true), (onlyToSend locationData, true), (hasRouting, false)], deed := givesRouting, done := false }
  broken := { facts := [(fitsSmallContainer, true), (onlyToSend locationData, true), (hasRouting, false)], deed := givesRouting, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallContainerNoRouting.watch : Watch smallContainerNoRouting where read := fun es => onlyAbout [givesRouting] (ueSteps (sendsControlPlane [caseA, caseB, caseC, caseD, caseI]) .whole es)

/-- If this data has more than 254 octets, or there are other optional IEs to include, the UE includes the Payload container type and Payload container IEs, as 5.4.5.2.2 describes, with the PDU session ID IE for CIoT user data and, for a location services message, the Additional information IE if upper layers provide routing information. -/
abbrev payloadContainerUsed : Rule (Step (sendsControlPlane [caseA, caseB, caseC, caseD, caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((∃ n ∈ [ciotUserData, smsData], x.is (onlyToSend n)) ∨ x.is (onlyToSend locationData) ∧ x.isFor [caseC, caseD, caseI]) ∧ x.isNot fitsSmallContainer ∧ (x.otherThan (includes 0x12) ∨ x.is (onlyToSend ciotUserData)) ∧ (x.otherThan (includes 0x24) ∨ x.is (onlyToSend locationData) ∧ x.is hasRouting) ∧ x.concerns [includes 0x80, includes 0x7b, includes 0x12, includes 0x24]
  demands x := x.done = true
  respected := { facts := [(onlyToSend ciotUserData, true), (fitsSmallContainer, false)], deed := includes 0x80, done := true }
  broken := { facts := [(onlyToSend ciotUserData, true), (fitsSmallContainer, false)], deed := includes 0x80, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def payloadContainerUsed.watch : Watch payloadContainerUsed where read := fun es => onlyAbout [includes 0x80, includes 0x7b, includes 0x12, includes 0x24] (ueSteps (sendsControlPlane [caseA, caseB, caseC, caseD, caseI]) .whole es)

/-- The Payload container type IE says what the Payload container contains: "CIoT user data container" (8), "SMS" (2), or "Location services message container" (7). -/
abbrev payloadContainerType : Rule (Step (sendsControlPlane [caseA, caseB, caseC, caseD, caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot fitsSmallContainer ∧ ∃ n ∈ [(ciotUserData, 8), (smsData, 2), (locationData, 7)], x.is (onlyToSend n.1) ∧ x.deed = setsPayloadType n.2
  demands x := x.done = true
  respected := { facts := [(fitsSmallContainer, false), (onlyToSend smsData, true)], deed := setsPayloadType 2, done := true }
  broken := { facts := [(fitsSmallContainer, false), (onlyToSend smsData, true)], deed := setsPayloadType 2, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def payloadContainerType.watch : Watch payloadContainerType where read := fun es => onlyAbout ([8, 2, 7].map setsPayloadType) (ueSteps (sendsControlPlane [caseA, caseB, caseC, caseD, caseI]) .whole es)

/-- The CIoT small data container IE is not used when the data has more than 254 octets or there are other optional IEs, nor the Payload container when it fits the CIoT small data container. -/
abbrev oneContainerOnly : Rule (Step (sendsControlPlane [caseA, caseB, caseC, caseD, caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∃ n ∈ [ciotUserData, smsData, locationData], x.is (onlyToSend n)) ∧ (x.isNot fitsSmallContainer ∧ x.deed = includes 0x6f ∨ x.is fitsSmallContainer ∧ x.otherThan (includes 0x6f)) ∧ x.concerns [includes 0x6f, includes 0x80, includes 0x7b]
  demands x := x.done = false
  respected := { facts := [(onlyToSend smsData, true), (fitsSmallContainer, false)], deed := includes 0x6f, done := false }
  broken := { facts := [(onlyToSend smsData, true), (fitsSmallContainer, false)], deed := includes 0x6f, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneContainerOnly.watch : Watch oneContainerOnly where read := fun es => onlyAbout [includes 0x6f, includes 0x80, includes 0x7b] (ueSteps (sendsControlPlane [caseA, caseB, caseC, caseD, caseI]) .whole es)

/-- In case i, when the pending message carries neither SMS, nor a location services message, nor CIoT user data, the request does not include the CIoT small data container IE, and includes the NAS message container IE only if the UE has an optional IE to send. -/
abbrev pendingOtherMessage : Rule (Step (sendsControlPlane [caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∀ n ∈ [ciotUserData, smsData, locationData], x.isNot (onlyToSend n)) ∧ (x.deed = includes 0x6f ∨ x.isNot hasOptionalIe) ∧ x.concerns [includes 0x6f, includes 0x71]
  demands x := x.done = false
  respected := { facts := [(onlyToSend ciotUserData, false), (onlyToSend smsData, false), (onlyToSend locationData, false), (hasOptionalIe, false)], deed := includes 0x6f, done := false }
  broken := { facts := [(onlyToSend ciotUserData, false), (onlyToSend smsData, false), (onlyToSend locationData, false), (hasOptionalIe, false)], deed := includes 0x6f, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingOtherMessage.watch : Watch pendingOtherMessage where read := fun es => onlyAbout [includes 0x6f, includes 0x71] (ueSteps (sendsControlPlane [caseI]) .whole es)

/-- In case i, when the pending message carries neither SMS, nor a location services message, nor CIoT user data, and the UE has an optional IE to send, the request includes the NAS message container IE. -/
abbrev pendingWithOptionalIe : Rule (Step (sendsControlPlane [caseI])) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∀ n ∈ [ciotUserData, smsData, locationData], x.isNot (onlyToSend n)) ∧ x.is hasOptionalIe ∧ x.concerns [includes 0x71]
  demands x := x.done = true
  respected := { facts := [(onlyToSend ciotUserData, false), (onlyToSend smsData, false), (onlyToSend locationData, false), (hasOptionalIe, true)], deed := includes 0x71, done := true }
  broken := { facts := [(onlyToSend ciotUserData, false), (onlyToSend smsData, false), (onlyToSend locationData, false), (hasOptionalIe, true)], deed := includes 0x71, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingWithOptionalIe.watch : Watch pendingWithOptionalIe where read := fun es => onlyAbout [includes 0x71] (ueSteps (sendsControlPlane [caseI]) .whole es)

end FiveG.Nas
