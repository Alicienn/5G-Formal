import FiveG.Nas.Mobility.Vocabulary

/-! The establishment and re-establishment of the N1 NAS signalling connection (24.501 5.3.1.1, 5.3.1.2). -/
namespace FiveG.Nas

def asksRrcForInitialMessageCases : List StepCase :=
  [([], [connected .gpp, suspended], [asksRrc])]

/-- In 5GMM-IDLE mode over 3GPP access, without suspend indication, a UE that needs to transmit an initial NAS message asks the lower layers to establish an RRC connection. With suspend indication, 5.3.1.5 asks it to resume the connection instead. -/
abbrev asksRrcForInitialMessage : Rule (Step needsInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksRrcForInitialMessageCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), false), (suspended, false)], deed := asksRrc, done := true }
  broken := { facts := [((connected .gpp), false), (suspended, false)], deed := asksRrc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksRrcForInitialMessage.watch : Watch asksRrcForInitialMessage where read := fun es => onlyAbout (asksRrcForInitialMessageCases.flatMap (·.2.2)) (ueSteps needsInitialMessage .whole es)

def connectedOnceRrcEstablishedCases : List StepCase :=
  [([], [], [considersEstablished .gpp, entersConnected .gpp])]

/-- Once lower layers say that the RRC connection is established, the UE considers the N1 NAS signalling connection over 3GPP access established and enters 5GMM-CONNECTED mode over 3GPP access. -/
abbrev connectedOnceRrcEstablished : Rule (Step rrcEstablished) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase connectedOnceRrcEstablishedCases
  demands x := x.done = true
  respected := { facts := [], deed := considersEstablished .gpp, done := true }
  broken := { facts := [], deed := considersEstablished .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectedOnceRrcEstablished.watch : Watch connectedOnceRrcEstablished where read := fun es => onlyAbout (connectedOnceRrcEstablishedCases.flatMap (·.2.2)) (ueSteps rrcEstablished .whole es)

def connectedOnceNon3gppEstablishedCases : List StepCase :=
  [([], [connected .non], [sendsInitialMessage, considersEstablished .non, entersConnected .non])]

/-- In 5GMM-IDLE mode over non-3GPP access, once lower layers of this access say that the access stratum connection is established, the UE sends an initial NAS message, considers the N1 NAS signalling connection established and enters 5GMM-CONNECTED mode over non-3GPP access. -/
abbrev connectedOnceNon3gppEstablished : Rule (Step asEstablishedNon3gpp) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase connectedOnceNon3gppEstablishedCases
  demands x := x.done = true
  respected := { facts := [((connected .non), false)], deed := sendsInitialMessage, done := true }
  broken := { facts := [((connected .non), false)], deed := sendsInitialMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectedOnceNon3gppEstablished.watch : Watch connectedOnceNon3gppEstablished where read := fun es => onlyAbout (connectedOnceNon3gppEstablishedCases.flatMap (·.2.2)) (ueSteps asEstablishedNon3gpp .whole es)

def givesCoreNetworkTypeCases : List StepCase :=
  [([supportsN1AndS1, cellToBothCores, isInitialRegistration], [], [givesCoreType])]

/-- A UE capable of N1 mode and S1 mode, in an E-UTRA cell that lower layers say is connected to both EPC and 5GCN, gives the lower layers the selected core network type with the REGISTRATION REQUEST of an initial registration, for its routing. -/
abbrev givesCoreNetworkType : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesCoreNetworkTypeCases
  demands x := x.done = true
  respected := { facts := [(supportsN1AndS1, true), (cellToBothCores, true), (isInitialRegistration, true)], deed := givesCoreType, done := true }
  broken := { facts := [(supportsN1AndS1, true), (cellToBothCores, true), (isInitialRegistration, true)], deed := givesCoreType, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesCoreNetworkType.watch : Watch givesCoreNetworkType where read := fun es => onlyAbout (givesCoreNetworkTypeCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def noTemporaryIdentityAfterRequestedRegistrationCases : List StepCase :=
  [([holds5gGuti, afterRegistrationRequested], [], [givesSTmsi, givesRegisteredGuami]),
   ([holds4gGuti, afterRegistrationRequested], [], [givesSTmsi, givesRegisteredGuami])]

/-- When the last CONFIGURATION UPDATE COMMAND asked for the registration update, with no other parameter, with the allowed or the configured NSSAI or both, or with the network slicing subscription change, the UE holding a 5G-GUTI or a 4G-GUTI gives the lower layers neither the 5G-S-TMSI nor the registered GUAMI. -/
abbrev noTemporaryIdentityAfterRequestedRegistration : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTemporaryIdentityAfterRequestedRegistrationCases
  demands x := x.done = false
  respected := { facts := [(holds5gGuti, true), (afterRegistrationRequested, true)], deed := givesSTmsi, done := false }
  broken := { facts := [(holds5gGuti, true), (afterRegistrationRequested, true)], deed := givesSTmsi, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTemporaryIdentityAfterRequestedRegistration.watch : Watch noTemporaryIdentityAfterRequestedRegistration where read := fun es => onlyAbout (noTemporaryIdentityAfterRequestedRegistrationCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def guamiForServiceOverNon3gppCases : List StepCase :=
  [([holds5gGuti, isServiceMessage], [via3gpp, afterRegistrationRequested], [givesRegisteredGuami]),
   ([holds4gGuti, isServiceMessage], [via3gpp, afterRegistrationRequested], [givesRegisteredGuami])]

/-- For a service request initiated over non-3GPP access, the UE holding a 5G-GUTI or a 4G-GUTI gives the lower layers the registered GUAMI. -/
abbrev guamiForServiceOverNon3gpp : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase guamiForServiceOverNon3gppCases
  demands x := x.done = true
  respected := { facts := [(holds5gGuti, true), (isServiceMessage, true), (via3gpp, false), (afterRegistrationRequested, false)], deed := givesRegisteredGuami, done := true }
  broken := { facts := [(holds5gGuti, true), (isServiceMessage, true), (via3gpp, false), (afterRegistrationRequested, false)], deed := givesRegisteredGuami, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guamiForServiceOverNon3gpp.watch : Watch guamiForServiceOverNon3gpp where read := fun es => onlyAbout (guamiForServiceOverNon3gppCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def noTmsiOverNon3gppCases : List StepCase :=
  [([holds5gGuti, isServiceMessage], [via3gpp], [givesSTmsi]),
   ([holds4gGuti, isServiceMessage], [via3gpp], [givesSTmsi]),
   ([holds5gGuti, viaUntrusted], [via3gpp, isServiceMessage], [givesSTmsi]),
   ([holds4gGuti, viaUntrusted], [via3gpp, isServiceMessage], [givesSTmsi])]

/-- For a service request initiated over non-3GPP access, and for any other initial NAS message initiated over untrusted non-3GPP access, the UE holding a 5G-GUTI or a 4G-GUTI does not give the 5G-S-TMSI. -/
abbrev noTmsiOverNon3gpp : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTmsiOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [(holds5gGuti, true), (isServiceMessage, true), (via3gpp, false)], deed := givesSTmsi, done := false }
  broken := { facts := [(holds5gGuti, true), (isServiceMessage, true), (via3gpp, false)], deed := givesSTmsi, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTmsiOverNon3gpp.watch : Watch noTmsiOverNon3gpp where read := fun es => onlyAbout (noTmsiOverNon3gppCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def selectedGuamiOverUntrustedCases : List StepCase :=
  [([holds5gGuti, viaUntrusted], [isServiceMessage, afterRegistrationRequested, via3gpp], [givesSelectedGuami]),
   ([holds4gGuti, viaUntrusted], [isServiceMessage, afterRegistrationRequested, via3gpp], [givesSelectedGuami])]

/-- For an initial NAS message other than SERVICE REQUEST and CONTROL PLANE SERVICE REQUEST over untrusted non-3GPP access, the UE holding a 5G-GUTI or a 4G-GUTI gives the GUAMI of the 5G-GUTI selected as 5.5.1.2.2 and 5.5.1.3.2 say. -/
abbrev selectedGuamiOverUntrusted : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase selectedGuamiOverUntrustedCases
  demands x := x.done = true
  respected := { facts := [(holds5gGuti, true), (viaUntrusted, true), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesSelectedGuami, done := true }
  broken := { facts := [(holds5gGuti, true), (viaUntrusted, true), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesSelectedGuami, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedGuamiOverUntrusted.watch : Watch selectedGuamiOverUntrusted where read := fun es => onlyAbout (selectedGuamiOverUntrustedCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def gutiOverTrustedCases : List StepCase :=
  [([holds5gGuti, viaTrusted], [isServiceMessage, afterRegistrationRequested, via3gpp], [givesGuti])]

/-- For an initial NAS message other than SERVICE REQUEST and CONTROL PLANE SERVICE REQUEST over trusted non-3GPP access, the UE gives the 5G-GUTI if it has one. -/
abbrev gutiOverTrusted : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase gutiOverTrustedCases
  demands x := x.done = true
  respected := { facts := [(holds5gGuti, true), (viaTrusted, true), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesGuti, done := true }
  broken := { facts := [(holds5gGuti, true), (viaTrusted, true), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gutiOverTrusted.watch : Watch gutiOverTrusted where read := fun es => onlyAbout (gutiOverTrustedCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def suciOverTrustedCases : List StepCase :=
  [([holds4gGuti, viaTrusted], [holds5gGuti, isServiceMessage, afterRegistrationRequested, via3gpp], [givesSuci]),
   ([viaTrusted], [holds5gGuti, holds4gGuti, via3gpp], [givesSuci])]

/-- Over trusted non-3GPP access, without 5G-GUTI, the UE gives the SUCI: for an initial NAS message other than a service request when it holds a 4G-GUTI, and for any initial NAS message when it holds no 4G-GUTI either. -/
abbrev suciOverTrusted : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase suciOverTrustedCases
  demands x := x.done = true
  respected := { facts := [(holds4gGuti, true), (viaTrusted, true), (holds5gGuti, false), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesSuci, done := true }
  broken := { facts := [(holds4gGuti, true), (viaTrusted, true), (holds5gGuti, false), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesSuci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suciOverTrusted.watch : Watch suciOverTrusted where read := fun es => onlyAbout (suciOverTrustedCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def guamiOverWirelineCases : List StepCase :=
  [([is5gRg, viaWireline, holds5gGuti], [isServiceMessage, afterRegistrationRequested, via3gpp], [givesSelectedGuami])]

/-- The 5G-RG gives, for an initial NAS message other than a service request over wireline access, the GUAMI of the 5G-GUTI selected as 5.5.1.2.2 and 5.5.1.3.2 say, if it has a 5G-GUTI. -/
abbrev guamiOverWireline : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase guamiOverWirelineCases
  demands x := x.done = true
  respected := { facts := [(is5gRg, true), (viaWireline, true), (holds5gGuti, true), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesSelectedGuami, done := true }
  broken := { facts := [(is5gRg, true), (viaWireline, true), (holds5gGuti, true), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesSelectedGuami, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guamiOverWireline.watch : Watch guamiOverWireline where read := fun es => onlyAbout (guamiOverWirelineCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def noIdentityOverWirelineCases : List StepCase :=
  [([is5gRg, viaWireline, holds4gGuti], [holds5gGuti, isServiceMessage, afterRegistrationRequested, via3gpp], [givesAnyIdentity])]

/-- Without 5G-GUTI, the 5G-RG gives no UE identity at all for an initial NAS message other than a service request over wireline access. -/
abbrev noIdentityOverWireline : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase noIdentityOverWirelineCases
  demands x := x.done = false
  respected := { facts := [(is5gRg, true), (viaWireline, true), (holds4gGuti, true), (holds5gGuti, false), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesAnyIdentity, done := false }
  broken := { facts := [(is5gRg, true), (viaWireline, true), (holds4gGuti, true), (holds5gGuti, false), (isServiceMessage, false), (afterRegistrationRequested, false), (via3gpp, false)], deed := givesAnyIdentity, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIdentityOverWireline.watch : Watch noIdentityOverWireline where read := fun es => onlyAbout (noIdentityOverWirelineCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def mappedGuamiCases : List StepCase :=
  [([holds5gGuti, noGutiOfPlmn, mobilityFromS1], [afterRegistrationRequested], [givesMappedGuami]),
   ([holds4gGuti, noGutiOfPlmn, mobilityFromS1], [afterRegistrationRequested], [givesMappedGuami]),
   ([holds4gGuti, noGutiOfPlmn, initialFromS1], [afterRegistrationRequested], [givesMappedGuami])]

/-- Without a 5G-GUTI of the PLMN of the registration, in single-registration mode updating for mobility after a change from S1 mode, or registering initially after S1 mode as d) of the routing rules says, the UE gives the GUAMI part of the 5G-GUTI mapped from the 4G-GUTI, with the indication that it is mapped from EPS. -/
abbrev mappedGuami : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mappedGuamiCases
  demands x := x.done = true
  respected := { facts := [(holds5gGuti, true), (noGutiOfPlmn, true), (mobilityFromS1, true), (afterRegistrationRequested, false)], deed := givesMappedGuami, done := true }
  broken := { facts := [(holds5gGuti, true), (noGutiOfPlmn, true), (mobilityFromS1, true), (afterRegistrationRequested, false)], deed := givesMappedGuami, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedGuami.watch : Watch mappedGuami where read := fun es => onlyAbout (mappedGuamiCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def tmsiInRegistrationAreaCases : List StepCase :=
  [([holds5gGuti, via3gpp, taInArea], [afterRegistrationRequested, noGutiOfPlmn], [givesSTmsi]),
   ([holds4gGuti, via3gpp, taInArea], [afterRegistrationRequested, noGutiOfPlmn, dualRegistration], [givesSTmsi]),
   ([holds5gGuti, via3gpp, taInArea, noGutiOfPlmn], [afterRegistrationRequested, mobilityFromS1, initialFromS1], [givesSTmsi]),
   ([holds4gGuti, via3gpp, taInArea, noGutiOfPlmn], [afterRegistrationRequested, mobilityFromS1, initialFromS1, dualRegistration], [givesSTmsi])]

/-- Otherwise, over 3GPP access, in a tracking area of its registration area, the UE holding a 5G-GUTI or a 4G-GUTI gives the 5G-S-TMSI. In dual-registration mode, a 4G-GUTI alone does not count: the UE then gives no temporary identity, as the next rule says. -/
abbrev tmsiInRegistrationArea : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tmsiInRegistrationAreaCases
  demands x := x.done = true
  respected := { facts := [(holds5gGuti, true), (via3gpp, true), (taInArea, true), (afterRegistrationRequested, false), (noGutiOfPlmn, false)], deed := givesSTmsi, done := true }
  broken := { facts := [(holds5gGuti, true), (via3gpp, true), (taInArea, true), (afterRegistrationRequested, false), (noGutiOfPlmn, false)], deed := givesSTmsi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tmsiInRegistrationArea.watch : Watch tmsiInRegistrationArea where read := fun es => onlyAbout (tmsiInRegistrationAreaCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def noGuamiInRegistrationAreaCases : List StepCase :=
  [([holds5gGuti, via3gpp, taInArea], [afterRegistrationRequested, noGutiOfPlmn], [givesRegisteredGuami]),
   ([holds4gGuti, via3gpp, taInArea], [afterRegistrationRequested, noGutiOfPlmn, dualRegistration], [givesRegisteredGuami]),
   ([holds5gGuti, via3gpp, taInArea, noGutiOfPlmn], [afterRegistrationRequested, mobilityFromS1, initialFromS1], [givesRegisteredGuami]),
   ([holds4gGuti, via3gpp, taInArea, noGutiOfPlmn], [afterRegistrationRequested, mobilityFromS1, initialFromS1, dualRegistration], [givesRegisteredGuami])]

/-- In the same case, it does not give the registered GUAMI. In dual-registration mode, a 4G-GUTI alone does not count: the UE then gives no temporary identity, as the next rule says. -/
abbrev noGuamiInRegistrationArea : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noGuamiInRegistrationAreaCases
  demands x := x.done = false
  respected := { facts := [(holds5gGuti, true), (via3gpp, true), (taInArea, true), (afterRegistrationRequested, false), (noGutiOfPlmn, false)], deed := givesRegisteredGuami, done := false }
  broken := { facts := [(holds5gGuti, true), (via3gpp, true), (taInArea, true), (afterRegistrationRequested, false), (noGutiOfPlmn, false)], deed := givesRegisteredGuami, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noGuamiInRegistrationArea.watch : Watch noGuamiInRegistrationArea where read := fun es => onlyAbout (noGuamiInRegistrationAreaCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def selectedGuamiOutsideAreaCases : List StepCase :=
  [([holds5gGuti, via3gpp], [taInArea, afterRegistrationRequested, noGutiOfPlmn], [givesSelectedGuami]),
   ([holds4gGuti, via3gpp], [taInArea, afterRegistrationRequested, noGutiOfPlmn, dualRegistration], [givesSelectedGuami]),
   ([holds5gGuti, via3gpp, noGutiOfPlmn], [taInArea, afterRegistrationRequested, mobilityFromS1, initialFromS1], [givesSelectedGuami]),
   ([holds4gGuti, via3gpp, noGutiOfPlmn], [taInArea, afterRegistrationRequested, mobilityFromS1, initialFromS1, dualRegistration], [givesSelectedGuami])]

/-- Otherwise, over 3GPP access, outside its registration area, the UE holding a 5G-GUTI or a 4G-GUTI gives the GUAMI of the 5G-GUTI selected as 5.5.1.2.2 and 5.5.1.3.2 say. In dual-registration mode, a 4G-GUTI alone does not count: the UE then gives no temporary identity, as the next rule says. -/
abbrev selectedGuamiOutsideArea : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase selectedGuamiOutsideAreaCases
  demands x := x.done = true
  respected := { facts := [(holds5gGuti, true), (via3gpp, true), (taInArea, false), (afterRegistrationRequested, false), (noGutiOfPlmn, false)], deed := givesSelectedGuami, done := true }
  broken := { facts := [(holds5gGuti, true), (via3gpp, true), (taInArea, false), (afterRegistrationRequested, false), (noGutiOfPlmn, false)], deed := givesSelectedGuami, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedGuamiOutsideArea.watch : Watch selectedGuamiOutsideArea where read := fun es => onlyAbout (selectedGuamiOutsideAreaCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def noTmsiOutsideAreaCases : List StepCase :=
  [([holds5gGuti, via3gpp], [taInArea, afterRegistrationRequested, noGutiOfPlmn], [givesSTmsi]),
   ([holds4gGuti, via3gpp], [taInArea, afterRegistrationRequested, noGutiOfPlmn, dualRegistration], [givesSTmsi]),
   ([holds5gGuti, via3gpp, noGutiOfPlmn], [taInArea, afterRegistrationRequested, mobilityFromS1, initialFromS1], [givesSTmsi]),
   ([holds4gGuti, via3gpp, noGutiOfPlmn], [taInArea, afterRegistrationRequested, mobilityFromS1, initialFromS1, dualRegistration], [givesSTmsi])]

/-- In the same case, it does not give the 5G-S-TMSI. In dual-registration mode, a 4G-GUTI alone does not count: the UE then gives no temporary identity, as the next rule says. -/
abbrev noTmsiOutsideArea : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTmsiOutsideAreaCases
  demands x := x.done = false
  respected := { facts := [(holds5gGuti, true), (via3gpp, true), (taInArea, false), (afterRegistrationRequested, false), (noGutiOfPlmn, false)], deed := givesSTmsi, done := false }
  broken := { facts := [(holds5gGuti, true), (via3gpp, true), (taInArea, false), (afterRegistrationRequested, false), (noGutiOfPlmn, false)], deed := givesSTmsi, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTmsiOutsideArea.watch : Watch noTmsiOutsideArea where read := fun es => onlyAbout (noTmsiOutsideAreaCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def noTemporaryIdentityWithoutGutiCases : List StepCase :=
  [([via3gpp, singleRegistration], [holds5gGuti, holds4gGuti], [givesSTmsi, givesRegisteredGuami]),
   ([via3gpp, dualRegistration], [holds5gGuti], [givesSTmsi, givesRegisteredGuami]),
   ([viaUntrusted], [holds5gGuti, holds4gGuti, via3gpp], [givesSTmsi, givesRegisteredGuami])]

/-- Over 3GPP access, a UE in single-registration mode without 5G-GUTI and without 4G-GUTI, or in dual-registration mode without 5G-GUTI, gives neither the 5G-S-TMSI nor the registered GUAMI; so does a UE without 5G-GUTI and without 4G-GUTI over untrusted non-3GPP access. -/
abbrev noTemporaryIdentityWithoutGuti : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTemporaryIdentityWithoutGutiCases
  demands x := x.done = false
  respected := { facts := [(via3gpp, true), (singleRegistration, true), (holds5gGuti, false), (holds4gGuti, false)], deed := givesSTmsi, done := false }
  broken := { facts := [(via3gpp, true), (singleRegistration, true), (holds5gGuti, false), (holds4gGuti, false)], deed := givesSTmsi, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTemporaryIdentityWithoutGuti.watch : Watch noTemporaryIdentityWithoutGuti where read := fun es => onlyAbout (noTemporaryIdentityWithoutGutiCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def indicatesIabNodeCases : List StepCase :=
  [([via3gpp, iabNode, isRegistrationOrService], [], [givesIabIndication])]

/-- Over 3GPP access, a UE operating as an IAB-node that performs a registration or a service request tells the lower layers that the establishment of the NAS signalling connection is for an IAB-node. -/
abbrev indicatesIabNode : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesIabNodeCases
  demands x := x.done = true
  respected := { facts := [(via3gpp, true), (iabNode, true), (isRegistrationOrService, true)], deed := givesIabIndication, done := true }
  broken := { facts := [(via3gpp, true), (iabNode, true), (isRegistrationOrService, true)], deed := givesIabIndication, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesIabNode.watch : Watch indicatesIabNode where read := fun es => onlyAbout (indicatesIabNodeCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def givesSelectedNetworkCases : List StepCase :=
  [([], [snpnMode], [givesPlmnId]),
   ([snpnMode], [], [givesSnpnId])]

/-- The UE NAS gives the lower layers the identity of the selected PLMN out of SNPN access operation mode, and the SNPN identity of the selected SNPN in it. -/
abbrev givesSelectedNetwork : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesSelectedNetworkCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := givesPlmnId, done := true }
  broken := { facts := [(snpnMode, false)], deed := givesPlmnId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSelectedNetwork.watch : Watch givesSelectedNetwork where read := fun es => onlyAbout (givesSelectedNetworkCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def choosesInSharedNetworkCases : List StepCase :=
  [([sharedNetwork], [], [choosesSharedIdentity])]

/-- In a shared network, the UE chooses one of the PLMN or SNPN identities as 23.122 and 24.502 say. -/
abbrev choosesInSharedNetwork : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase choosesInSharedNetworkCases
  demands x := x.done = true
  respected := { facts := [(sharedNetwork, true)], deed := choosesSharedIdentity, done := true }
  broken := { facts := [(sharedNetwork, true)], deed := choosesSharedIdentity, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def choosesInSharedNetwork.watch : Watch choosesInSharedNetwork where read := fun es => onlyAbout (choosesInSharedNetworkCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def mayGiveNssaiCases : List StepCase :=
  [([], [], [givesNssaiAs4623])]

/-- The UE NAS may give the lower layers an NSSAI as 4.6.2.3 says. -/
abbrev mayGiveNssai : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveNssaiCases
  demands x := x.done = true
  respected := { facts := [], deed := givesNssaiAs4623, done := true }
  broken := { facts := [], deed := givesNssaiAs4623, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveNssai.watch : Watch mayGiveNssai where read := fun es => onlyAbout (mayGiveNssaiCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def indicatesOnboardingCases : List StepCase :=
  [([registeringForOnboarding], [], [givesOnboardingIndication]),
   ([registeredForOnboarding], [], [givesOnboardingIndication])]

/-- A UE that performs initial registration for onboarding services in SNPN, or is registered for them, tells the lower layers that the connection is for onboarding. -/
abbrev indicatesOnboarding : Rule (Step routesInitialMessage) where
  sources := [⟨"24.501", "5.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesOnboardingCases
  demands x := x.done = true
  respected := { facts := [(registeringForOnboarding, true)], deed := givesOnboardingIndication, done := true }
  broken := { facts := [(registeringForOnboarding, true)], deed := givesOnboardingIndication, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesOnboarding.watch : Watch indicatesOnboarding where read := fun es => onlyAbout (indicatesOnboardingCases.flatMap (·.2.2)) (ueSteps routesInitialMessage .whole es)

def fallbackWithNothingPendingCases : List StepCase :=
  [([connected .gpp, inAllowedArea], [rrcInactive, nasPending, uplinkDataPending, usedProseResources], [entersIdle, updateWithActive])]

/-- In 5GMM-CONNECTED mode over 3GPP access, without RRC inactive indication, in an allowed area or not in a non-allowed area, with no pending NAS procedure and no pending uplink user data, and not using network resources for 5G ProSe over PC5, the UE that gets a fallback indication enters 5GMM-IDLE mode and initiates a registration for mobility and periodic registration update with the Uplink data status IE of the sessions active before. -/
abbrev fallbackWithNothingPending : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackWithNothingPendingCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), true), (inAllowedArea, true), (rrcInactive, false), (nasPending, false), (uplinkDataPending, false), (usedProseResources, false)], deed := entersIdle, done := true }
  broken := { facts := [((connected .gpp), true), (inAllowedArea, true), (rrcInactive, false), (nasPending, false), (uplinkDataPending, false), (usedProseResources, false)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackWithNothingPending.watch : Watch fallbackWithNothingPending where read := fun es => onlyAbout (fallbackWithNothingPendingCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def fallbackWithPendingDataCases : List StepCase :=
  [([connected .gpp, inAllowedArea, uplinkDataPending], [rrcInactive, nasPending], [entersIdle, serviceWithActive]),
   ([connected .gpp, inAllowedArea, usedProseResources], [rrcInactive, nasPending, uplinkDataPending], [entersIdle, serviceWithActive])]

/-- With pending uplink user data but no pending NAS procedure; or with nothing pending but network resources used for 5G ProSe over PC5, it enters 5GMM-IDLE mode and initiates a service request with the Uplink data status IE of the sessions active before. -/
abbrev fallbackWithPendingData : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackWithPendingDataCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), true), (inAllowedArea, true), (uplinkDataPending, true), (rrcInactive, false), (nasPending, false)], deed := entersIdle, done := true }
  broken := { facts := [((connected .gpp), true), (inAllowedArea, true), (uplinkDataPending, true), (rrcInactive, false), (nasPending, false)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackWithPendingData.watch : Watch fallbackWithPendingData where read := fun es => onlyAbout (fallbackWithPendingDataCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def fallbackWithPendingProcedureCases : List StepCase :=
  [([connected .gpp, inAllowedArea, pendingRegistrationServiceOrDeregistration], [rrcInactive], [entersIdle, proceedsPending]),
   ([connected .gpp, inAllowedArea, pendingRegistrationServiceOrDeregistration, pendingWithoutRelease], [rrcInactive], [uplinkStatusWithPending])]

/-- With a pending registration, service request or de-registration procedure, it enters 5GMM-IDLE mode and proceeds with it; if this is a service request or a registration whose message does not ask for the release of the NAS signalling connection, the message has the Uplink data status IE of the sessions active before and of those with pending data. -/
abbrev fallbackWithPendingProcedure : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackWithPendingProcedureCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), true), (inAllowedArea, true), (pendingRegistrationServiceOrDeregistration, true), (rrcInactive, false)], deed := entersIdle, done := true }
  broken := { facts := [((connected .gpp), true), (inAllowedArea, true), (pendingRegistrationServiceOrDeregistration, true), (rrcInactive, false)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackWithPendingProcedure.watch : Watch fallbackWithPendingProcedure where read := fun es => onlyAbout (fallbackWithPendingProcedureCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def fallbackWithOtherProcedureCases : List StepCase :=
  [([connected .gpp, inAllowedArea, pendingOtherProcedure], [rrcInactive, pendingRegistrationServiceOrDeregistration], [entersIdle, serviceWithActive, proceedsAfterService])]

/-- With another pending NAS procedure, it enters 5GMM-IDLE mode, initiates a service request with the Uplink data status IE of the sessions active before, and proceeds with the pending procedure once the service request succeeds. -/
abbrev fallbackWithOtherProcedure : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackWithOtherProcedureCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), true), (inAllowedArea, true), (pendingOtherProcedure, true), (rrcInactive, false), (pendingRegistrationServiceOrDeregistration, false)], deed := entersIdle, done := true }
  broken := { facts := [((connected .gpp), true), (inAllowedArea, true), (pendingOtherProcedure, true), (rrcInactive, false), (pendingRegistrationServiceOrDeregistration, false)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackWithOtherProcedure.watch : Watch fallbackWithOtherProcedure where read := fun es => onlyAbout (fallbackWithOtherProcedureCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def fallbackOnlyInsideNsAosCases : List StepCase :=
  [([connected .gpp, supportsLocationValidity, givenLocationValidity], [], [indicatesOutsideNsAos])]

/-- A UE that supports S-NSSAI location validity information and has received some from the AMF indicates in the Uplink data status IE after a fallback indication only the sessions whose S-NSSAI NS-AoS it is inside. -/
abbrev fallbackOnlyInsideNsAos : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackOnlyInsideNsAosCases
  demands x := x.done = false
  respected := { facts := [((connected .gpp), true), (supportsLocationValidity, true), (givenLocationValidity, true)], deed := indicatesOutsideNsAos, done := false }
  broken := { facts := [((connected .gpp), true), (supportsLocationValidity, true), (givenLocationValidity, true)], deed := indicatesOutsideNsAos, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackOnlyInsideNsAos.watch : Watch fallbackOnlyInsideNsAos where read := fun es => onlyAbout (fallbackOnlyInsideNsAosCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def fallbackInNonAllowedAreaCases : List StepCase :=
  [([connected .gpp, nonAllowedHere], [signallingPending, rrcInactive], [entersIdle, initiatesUpdate])]

/-- In a non-allowed area or not in an allowed area, in 5GMM-CONNECTED mode over 3GPP access without signalling pending, the UE that gets a fallback indication enters 5GMM-IDLE mode and initiates a registration for mobility and periodic registration update. -/
abbrev fallbackInNonAllowedArea : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackInNonAllowedAreaCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), true), (nonAllowedHere, true), (signallingPending, false), (rrcInactive, false)], deed := entersIdle, done := true }
  broken := { facts := [((connected .gpp), true), (nonAllowedHere, true), (signallingPending, false), (rrcInactive, false)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackInNonAllowedArea.watch : Watch fallbackInNonAllowedArea where read := fun es => onlyAbout (fallbackInNonAllowedAreaCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def fallbackInNonAllowedAreaWithoutUplinkStatusCases : List StepCase :=
  [([connected .gpp, nonAllowedHere], [signallingPending, rrcInactive, emergencySessionActive, highPriority], [includesUplinkInUpdate])]

/-- This REGISTRATION REQUEST has no Uplink data status IE, unless the PDU session with active user-plane resources is an emergency PDU session or the UE is configured for high priority access in the selected PLMN or SNPN. -/
abbrev fallbackInNonAllowedAreaWithoutUplinkStatus : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackInNonAllowedAreaWithoutUplinkStatusCases
  demands x := x.done = false
  respected := { facts := [((connected .gpp), true), (nonAllowedHere, true), (signallingPending, false), (rrcInactive, false), (emergencySessionActive, false), (highPriority, false)], deed := includesUplinkInUpdate, done := false }
  broken := { facts := [((connected .gpp), true), (nonAllowedHere, true), (signallingPending, false), (rrcInactive, false), (emergencySessionActive, false), (highPriority, false)], deed := includesUplinkInUpdate, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackInNonAllowedAreaWithoutUplinkStatus.watch : Watch fallbackInNonAllowedAreaWithoutUplinkStatus where read := fun es => onlyAbout (fallbackInNonAllowedAreaWithoutUplinkStatusCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def fallbackAsServiceAreaSaysCases : List StepCase :=
  [([connected .gpp, nonAllowedHere], [], [handling535])]

/-- In all these cases, a UE in a non-allowed area or not in an allowed area behaves as 5.3.5 says. -/
abbrev fallbackAsServiceAreaSays : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackAsServiceAreaSaysCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), true), (nonAllowedHere, true)], deed := handling535, done := true }
  broken := { facts := [((connected .gpp), true), (nonAllowedHere, true)], deed := handling535, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackAsServiceAreaSays.watch : Watch fallbackAsServiceAreaSays where read := fun es => onlyAbout (fallbackAsServiceAreaSaysCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

end FiveG.Nas
