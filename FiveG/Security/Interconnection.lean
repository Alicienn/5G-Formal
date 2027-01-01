import FiveG.Security.Events

/-! What 33.501 asks between networks: the SEPP, the Roaming Hub, the IPUPS and the header that names the originating network (5.9.3), and the monitoring of signalling (5.9.4).
Which network is named when several are possible, and what the receiving NF does with the name, is a matter of configuration for the text: no rule says it.
A rule holds in each case of its table `…Cases`: who acts, the circumstances that hold (`so`), those that are known not to hold (`no`), and the deeds asked for, allowed or forbidden. -/
namespace FiveG.Security

/-! ## what a SEPP supports (33.501 5.9.3.1 to 5.9.3.2a) -/

def interconnectionIsCoveredCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["covers the interfaces used for roaming", "supports changes of message elements by Roaming Intermediaries", "protects the specified message elements from SEPP to SEPP", "determines the authenticity of the source network", "prevents replay", "negotiates algorithms and prevents bidding down"] }]

/-- The security between two core networks covers the interfaces used for roaming. It lets Roaming Intermediaries add, delete and modify elements of a message, those apart that the document excepts; it keeps the elements that the document names confidential, or whole, from one SEPP to the other; the destination can tell that the source network is the true one; replay is prevented, algorithms are negotiated, and bidding down is prevented. -/
abbrev interconnectionIsCovered : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.3.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase interconnectionIsCoveredCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "covers the interfaces used for roaming", done := true }
  broken := { roles := ["SEPP"], deed := "covers the interfaces used for roaming", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interconnectionIsCovered.watch : Watch interconnectionIsCovered where read := onOccasion "declares what it supports" interconnectionIsCoveredCases

def protectedElementsAreNotChangedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the change touches an element that no intermediary may change"], deeds := ["accepts the change"] }]

/-- The elements that the document excepts are not open to changes by Roaming Intermediaries. -/
abbrev protectedElementsAreNotChanged : Rule (SecurityStep "receives a message that a Roaming Intermediary changed") where
  sources := [⟨"33.501", "5.9.3.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase protectedElementsAreNotChangedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the change touches an element that no intermediary may change", true)], deed := "accepts the change", done := false }
  broken := { roles := ["SEPP"], facts := [("the change touches an element that no intermediary may change", true)], deed := "accepts the change", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def protectedElementsAreNotChanged.watch : Watch protectedElementsAreNotChanged where read := onOccasion "receives a message that a Roaming Intermediary changed" protectedElementsAreNotChangedCases

def seppStandsAtTheEdgeCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["stands at the edge of its network"] }]

/-- A SEPP that serves this security stands at the edge of the network, in the source network as in the destination network. -/
abbrev seppStandsAtTheEdge : Rule (SecurityStep "is put into service") where
  sources := [⟨"33.501", "5.9.3.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppStandsAtTheEdgeCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "stands at the edge of its network", done := true }
  broken := { roles := ["SEPP"], deed := "stands at the edge of its network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppStandsAtTheEdge.watch : Watch seppStandsAtTheEdge where read := onOccasion "is put into service" seppStandsAtTheEdgeCases

def seppSupportsCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["can verify that the sending SEPP is authorised to use the PLMN ID or SNPN ID", "can identify the changes that Roaming Intermediaries made", "tells the certificates of SEPPs from those of Roaming Intermediaries", "supports multiple trust anchors", "can use one or more PLMN IDs or SNPN IDs"] }]

/-- What each SEPP can do: check that the SEPP that sends may use the PLMN ID or SNPN ID of an N32 message; tell which changes Roaming Intermediaries made; keep the certificates of peer SEPPs apart from those of intermediaries; hold several trust anchors; use one or more PLMN IDs or SNPN IDs. -/
abbrev seppSupports : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppSupportsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "can verify that the sending SEPP is authorised to use the PLMN ID or SNPN ID", done := true }
  broken := { roles := ["SEPP"], deed := "can verify that the sending SEPP is authorised to use the PLMN ID or SNPN ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppSupports.watch : Watch seppSupports where read := onOccasion "declares what it supports" seppSupportsCases

def seppDefendsItselfCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["limits the rate of control plane signalling", "limits the rate of the signalling from other SEPPs", "validates source and destination addresses and identifiers across layers"] }]

/-- The SEPP limits the rate of signalling, that from other SEPPs included, to defend itself and the NFs behind it; and it has means against spoofing that compare source and destination, addresses and identifiers, across the layers. -/
abbrev seppDefendsItself : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppDefendsItselfCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "limits the rate of control plane signalling", done := true }
  broken := { roles := ["SEPP"], deed := "limits the rate of control plane signalling", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppDefendsItself.watch : Watch seppDefendsItself where read := onOccasion "declares what it supports" seppDefendsItselfCases

def olderSeppMaySupportHubsCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it is a SEPP of Release 16 or 17"], deeds := ["supports PRINS with Roaming Intermediaries"] }]

/-- A SEPP of Release 16 or 17 may support Roaming Intermediaries with PRINS as Release 18 introduced it. -/
abbrev olderSeppMaySupportHubs : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase olderSeppMaySupportHubsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it is a SEPP of Release 16 or 17", true)], deed := "supports PRINS with Roaming Intermediaries", done := true }
  broken := { roles := ["SEPP"], facts := [("it is a SEPP of Release 16 or 17", true)], deed := "supports PRINS with Roaming Intermediaries", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def olderSeppMaySupportHubs.watch : Watch olderSeppMaySupportHubs where read := onOccasion "declares what it supports" olderSeppMaySupportHubsCases

def seppMaySendErrorsToHubsCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the policy of the PLMN allows error messages to a Roaming Hub"], deeds := ["can send error messages to a Roaming Hub"] }]

/-- If the policy of the PLMN allows it, the SEPP can send error messages over N32 to a Roaming Hub. -/
abbrev seppMaySendErrorsToHubs : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppMaySendErrorsToHubsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the policy of the PLMN allows error messages to a Roaming Hub", true)], deed := "can send error messages to a Roaming Hub", done := true }
  broken := { roles := ["SEPP"], facts := [("the policy of the PLMN allows error messages to a Roaming Hub", true)], deed := "can send error messages to a Roaming Hub", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppMaySendErrorsToHubs.watch : Watch seppMaySendErrorsToHubs where read := onOccasion "declares what it supports" seppMaySendErrorsToHubsCases

def hubErrorsAreSupportedCases : List SecurityCase :=
  [{ who := ["SEPP", "Roaming Hub"], deeds := ["supports the error: an element is encrypted that was expected in the clear", "supports the error: an element is in the clear without need", "supports the error: no N32 connection for contractual reasons", "supports the error: no N32 connection for lack of connectivity", "supports the error: message not delivered for contractual reasons"] }]

/-- Five errors concern Roaming Hubs, and are supported: an element encrypted where it should be readable, one readable where it need not be, a connection refused by contract, a connection that cannot be made, a message held back by contract. -/
abbrev hubErrorsAreSupported : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.3.2"⟩, ⟨"33.501", "5.9.3.2a"⟩]
  strength := .must
  actors := ["SEPP", "Roaming Hub"]
  applies x := x.inCase hubErrorsAreSupportedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "supports the error: an element is encrypted that was expected in the clear", done := true }
  broken := { roles := ["SEPP"], deed := "supports the error: an element is encrypted that was expected in the clear", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubErrorsAreSupported.watch : Watch hubErrorsAreSupported where read := onOccasion "declares what it supports" hubErrorsAreSupportedCases

def seppHandlesIntermediaryErrorsCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it uses Roaming Intermediaries"], deeds := ["handles the error messages of Roaming Intermediaries"] }]

/-- A SEPP that goes through Roaming Intermediaries can handle the errors that they generate and that come over N32. -/
abbrev seppHandlesIntermediaryErrors : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.3.2a"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppHandlesIntermediaryErrorsCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it uses Roaming Intermediaries", true)], deed := "handles the error messages of Roaming Intermediaries", done := true }
  broken := { roles := ["SEPP"], facts := [("it uses Roaming Intermediaries", true)], deed := "handles the error messages of Roaming Intermediaries", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppHandlesIntermediaryErrors.watch : Watch seppHandlesIntermediaryErrors where read := onOccasion "declares what it supports" seppHandlesIntermediaryErrorsCases

def hubMayRejectCases : List SecurityCase :=
  [{ who := ["Roaming Hub"], deeds := ["can generate control plane messages that reject traffic"] }]

/-- A Roaming Hub is able to generate application layer messages of the control plane in order to reject traffic. -/
abbrev hubMayReject : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.3.2a"⟩]
  strength := .must
  actors := ["Roaming Hub"]
  applies x := x.inCase hubMayRejectCases
  demands x := x.done = true
  respected := { roles := ["Roaming Hub"], deed := "can generate control plane messages that reject traffic", done := true }
  broken := { roles := ["Roaming Hub"], deed := "can generate control plane messages that reject traffic", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubMayReject.watch : Watch hubMayReject where read := onOccasion "declares what it supports" hubMayRejectCases

/-! ## what a SEPP does on N32 (33.501 5.9.3.2 to 5.9.3.5) -/

def seppConnectsToItsPeerCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["authenticates the other SEPP and is authenticated", "negotiates the cipher suites", "sets up the keys for N32"] }]

/-- The two SEPPs authenticate each other, agree on cipher suites, and manage the keys that protect their messages. -/
abbrev seppConnectsToItsPeer : Rule (SecurityStep "connects to the SEPP of another network") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppConnectsToItsPeerCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "authenticates the other SEPP and is authenticated", done := true }
  broken := { roles := ["SEPP"], deed := "authenticates the other SEPP and is authenticated", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppConnectsToItsPeer.watch : Watch seppConnectsToItsPeer where read := onOccasion "connects to the SEPP of another network" seppConnectsToItsPeerCases

def seppIsANonTransparentProxyCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["acts as a non-transparent proxy", "protects the application layer message", "hides the internal topology from the other network", "is the single point of access to the internal NFs"] }]

/-- Between NFs of two PLMNs or SNPNs, the SEPP is a proxy that is not transparent: it protects the application layer messages, shows others little of how its network is made, and is the single point through which the NFs inside are reached and controlled. -/
abbrev seppIsANonTransparentProxy : Rule (SecurityStep "passes a control plane message between two networks") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppIsANonTransparentProxyCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "acts as a non-transparent proxy", done := true }
  broken := { roles := ["SEPP"], deed := "acts as a non-transparent proxy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppIsANonTransparentProxy.watch : Watch seppIsANonTransparentProxy where read := onOccasion "passes a control plane message between two networks" seppIsANonTransparentProxyCases

def upToTwoIntermediariesCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["goes through one or two Roaming Intermediaries"] }]

/-- The way from one SEPP to the other may go through one or two Roaming Intermediaries. -/
abbrev upToTwoIntermediaries : Rule (SecurityStep "sends a message over N32") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase upToTwoIntermediariesCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "goes through one or two Roaming Intermediaries", done := true }
  broken := { roles := ["SEPP"], deed := "goes through one or two Roaming Intermediaries", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upToTwoIntermediaries.watch : Watch upToTwoIntermediaries where read := onOccasion "sends a message over N32" upToTwoIntermediariesCases

def noThirdIntermediaryCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["goes through more than two Roaming Intermediaries"] }]

/-- It does not go through more than two. -/
abbrev noThirdIntermediary : Rule (SecurityStep "sends a message over N32") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase noThirdIntermediaryCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], deed := "goes through more than two Roaming Intermediaries", done := false }
  broken := { roles := ["SEPP"], deed := "goes through more than two Roaming Intermediaries", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noThirdIntermediary.watch : Watch noThirdIntermediary where read := onOccasion "sends a message over N32" noThirdIntermediaryCases

def malformedN32IsDiscardedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message is malformed"], deeds := ["discards the message"] }]

/-- The SEPP discards an N32 message that is malformed. -/
abbrev malformedN32IsDiscarded : Rule (SecurityStep "receives a message over N32") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase malformedN32IsDiscardedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message is malformed", true)], deed := "discards the message", done := true }
  broken := { roles := ["SEPP"], facts := [("the message is malformed", true)], deed := "discards the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def malformedN32IsDiscarded.watch : Watch malformedN32IsDiscarded where read := onOccasion "receives a message over N32" malformedN32IsDiscardedCases

def movedBlockIndexIsRejectedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["a Roaming Intermediary inserted or relocated an encBlockIndex"], deeds := ["rejects the message"] }]

/-- The SEPP rejects a message in which a Roaming Intermediary inserted or moved a reference to an encrypted block. -/
abbrev movedBlockIndexIsRejected : Rule (SecurityStep "receives a message over N32") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase movedBlockIndexIsRejectedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("a Roaming Intermediary inserted or relocated an encBlockIndex", true)], deed := "rejects the message", done := true }
  broken := { roles := ["SEPP"], facts := [("a Roaming Intermediary inserted or relocated an encBlockIndex", true)], deed := "rejects the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def movedBlockIndexIsRejected.watch : Watch movedBlockIndexIsRejected where read := onOccasion "receives a message over N32" movedBlockIndexIsRejectedCases

def blockIndexFromAnNfIsRejectedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the JSON of the message holds encBlockIndex"], deeds := ["rejects the message"] }]

/-- The SEPP that sends rejects a message of an NF, direct or through an SCP, whose JSON holds "encBlockIndex", however this JSON is encoded. -/
abbrev blockIndexFromAnNfIsRejected : Rule (SecurityStep "receives from an NF or an SCP a message for another network") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase blockIndexFromAnNfIsRejectedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the JSON of the message holds encBlockIndex", true)], deed := "rejects the message", done := true }
  broken := { roles := ["SEPP"], facts := [("the JSON of the message holds encBlockIndex", true)], deed := "rejects the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def blockIndexFromAnNfIsRejected.watch : Watch blockIndexFromAnNfIsRejected where read := onOccasion "receives from an NF or an SCP a message for another network" blockIndexFromAnNfIsRejectedCases

def oneConnectionForOneNetworkCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["they belong to one PLMN or SNPN"], deeds := ["uses the same N32 connection for them"] }]

/-- A PLMN or SNPN with several identifiers may use one N32 connection for all of them with each of its partners. -/
abbrev oneConnectionForOneNetwork : Rule (SecurityStep "uses an N32 connection for several of its network identifiers") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.inCase oneConnectionForOneNetworkCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("they belong to one PLMN or SNPN", true)], deed := "uses the same N32 connection for them", done := true }
  broken := { roles := ["SEPP"], facts := [("they belong to one PLMN or SNPN", true)], deed := "uses the same N32 connection for them", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneConnectionForOneNetwork.watch : Watch oneConnectionForOneNetwork where read := onOccasion "uses an N32 connection for several of its network identifiers" oneConnectionForOneNetworkCases

def oneConnectionPerPairCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["they belong to one PLMN or SNPN"], deeds := ["uses the same N32 connection for them"] }]

/-- When the identifiers stand for different PLMNs or SNPNs, each pair of home and visited network has its own N32 connection. -/
abbrev oneConnectionPerPair : Rule (SecurityStep "uses an N32 connection for several of its network identifiers") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase oneConnectionPerPairCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("they belong to one PLMN or SNPN", false)], deed := "uses the same N32 connection for them", done := false }
  broken := { roles := ["SEPP"], facts := [("they belong to one PLMN or SNPN", false)], deed := "uses the same N32 connection for them", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneConnectionPerPair.watch : Watch oneConnectionPerPair where read := onOccasion "uses an N32 connection for several of its network identifiers" oneConnectionPerPairCases

def errorsMayBeOriginatedCases : List SecurityCase :=
  [{ who := ["SEPP", "Roaming Hub"], deeds := ["originates an error message"] }]

/-- A SEPP or a Roaming Hub may itself originate an error message to the SEPP or the Roaming Hub next to it. -/
abbrev errorsMayBeOriginated : Rule (SecurityStep "has an error to tell to an adjacent SEPP or Roaming Hub") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .may
  actors := ["SEPP", "Roaming Hub"]
  applies x := x.inCase errorsMayBeOriginatedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "originates an error message", done := true }
  broken := { roles := ["SEPP"], deed := "originates an error message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorsMayBeOriginated.watch : Watch errorsMayBeOriginated where read := onOccasion "has an error to tell to an adjacent SEPP or Roaming Hub" errorsMayBeOriginatedCases

def hubErrorNeedsThePolicyCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["the policy of the PLMN allows error messages to a Roaming Hub"], deeds := ["sends an error message to a Roaming Hub"] }]

/-- Without the consent of the policy of its PLMN, the SEPP sends no error message to a Roaming Hub. -/
abbrev hubErrorNeedsThePolicy : Rule (SecurityStep "has an error to tell to an adjacent SEPP or Roaming Hub") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase hubErrorNeedsThePolicyCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the policy of the PLMN allows error messages to a Roaming Hub", false)], deed := "sends an error message to a Roaming Hub", done := false }
  broken := { roles := ["SEPP"], facts := [("the policy of the PLMN allows error messages to a Roaming Hub", false)], deed := "sends an error message to a Roaming Hub", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubErrorNeedsThePolicy.watch : Watch hubErrorNeedsThePolicy where read := onOccasion "has an error to tell to an adjacent SEPP or Roaming Hub" hubErrorNeedsThePolicyCases

def errorOriginIsIdentifiableCases : List SecurityCase :=
  [{ who := ["SEPP", "Roaming Hub"], deeds := ["makes the originator of the error identifiable"] }]

/-- One can tell who originated the error message. -/
abbrev errorOriginIsIdentifiable : Rule (SecurityStep "originates an error message to an adjacent SEPP or Roaming Hub") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP", "Roaming Hub"]
  applies x := x.inCase errorOriginIsIdentifiableCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "makes the originator of the error identifiable", done := true }
  broken := { roles := ["SEPP"], deed := "makes the originator of the error identifiable", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def errorOriginIsIdentifiable.watch : Watch errorOriginIsIdentifiable where read := onOccasion "originates an error message to an adjacent SEPP or Roaming Hub" errorOriginIsIdentifiableCases

def sendingSeppComparesTheHeaderCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has the 3gpp-Sbi-Originating-Network-Id header"], deeds := ["compares the network of the header with its certificate"] }]

/-- When the NF or the SCP put in the header, the SEPP that sends compares its PLMN ID or SNPN ID with those that its certificate says it represents. -/
abbrev sendingSeppComparesTheHeader : Rule (SecurityStep "receives from an NF or an SCP a message for another network") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase sendingSeppComparesTheHeaderCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true)], deed := "compares the network of the header with its certificate", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true)], deed := "compares the network of the header with its certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendingSeppComparesTheHeader.watch : Watch sendingSeppComparesTheHeader where read := onOccasion "receives from an NF or an SCP a message for another network" sendingSeppComparesTheHeaderCases

def foreignHeaderIsDiscardedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has the 3gpp-Sbi-Originating-Network-Id header"], no := ["the network of the header is one that the SEPP represents by its certificate"], deeds := ["discards the message"] }]

/-- The header names a network that this SEPP does not represent: it discards the message. -/
abbrev foreignHeaderIsDiscarded : Rule (SecurityStep "receives from an NF or an SCP a message for another network") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase foreignHeaderIsDiscardedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header is one that the SEPP represents by its certificate", false)], deed := "discards the message", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header is one that the SEPP represents by its certificate", false)], deed := "discards the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foreignHeaderIsDiscarded.watch : Watch foreignHeaderIsDiscarded where read := onOccasion "receives from an NF or an SCP a message for another network" foreignHeaderIsDiscardedCases

def foreignHeaderIsNotForwardedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has the 3gpp-Sbi-Originating-Network-Id header"], no := ["the network of the header is one that the SEPP represents by its certificate"], deeds := ["forwards the message to the receiving SEPP"] }]

/-- A message discarded for its header does not go to the other SEPP. -/
abbrev foreignHeaderIsNotForwarded : Rule (SecurityStep "receives from an NF or an SCP a message for another network") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase foreignHeaderIsNotForwardedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header is one that the SEPP represents by its certificate", false)], deed := "forwards the message to the receiving SEPP", done := false }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header is one that the SEPP represents by its certificate", false)], deed := "forwards the message to the receiving SEPP", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foreignHeaderIsNotForwarded.watch : Watch foreignHeaderIsNotForwarded where read := onOccasion "receives from an NF or an SCP a message for another network" foreignHeaderIsNotForwardedCases

def ownHeaderIsForwardedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has the 3gpp-Sbi-Originating-Network-Id header", "the network of the header is one that the SEPP represents by its certificate"], no := ["the JSON of the message holds encBlockIndex"], deeds := ["forwards the message to the receiving SEPP"] }]

/-- The header names a network that this SEPP represents: it forwards the message to the SEPP that receives. -/
abbrev ownHeaderIsForwarded : Rule (SecurityStep "receives from an NF or an SCP a message for another network") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase ownHeaderIsForwardedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header is one that the SEPP represents by its certificate", true), ("the JSON of the message holds encBlockIndex", false)], deed := "forwards the message to the receiving SEPP", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header is one that the SEPP represents by its certificate", true), ("the JSON of the message holds encBlockIndex", false)], deed := "forwards the message to the receiving SEPP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownHeaderIsForwarded.watch : Watch ownHeaderIsForwarded where read := onOccasion "receives from an NF or an SCP a message for another network" ownHeaderIsForwardedCases

def missingHeaderIsAddedCases : List SecurityCase :=
  [{ who := ["SEPP"], no := ["the message has the 3gpp-Sbi-Originating-Network-Id header", "the JSON of the message holds encBlockIndex"], deeds := ["includes the 3gpp-Sbi-Originating-Network-Id header", "sends the updated message to the receiving SEPP"] }]

/-- Neither the NF nor the SCP put in the header: the SEPP puts it in, and sends the message so completed to the SEPP that receives. -/
abbrev missingHeaderIsAdded : Rule (SecurityStep "receives from an NF or an SCP a message for another network") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase missingHeaderIsAddedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", false), ("the JSON of the message holds encBlockIndex", false)], deed := "includes the 3gpp-Sbi-Originating-Network-Id header", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", false), ("the JSON of the message holds encBlockIndex", false)], deed := "includes the 3gpp-Sbi-Originating-Network-Id header", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingHeaderIsAdded.watch : Watch missingHeaderIsAdded where read := onOccasion "receives from an NF or an SCP a message for another network" missingHeaderIsAddedCases

def addedHeaderHasTheOnlyIdCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the SEPP represents a single PLMN ID or SNPN ID"], no := ["the message has the 3gpp-Sbi-Originating-Network-Id header", "the JSON of the message holds encBlockIndex"], deeds := ["gives this only PLMN ID or SNPN ID in the header"] }]

/-- A SEPP that represents one network only puts the identifier of this network in the header that it adds. With several, configuration decides. -/
abbrev addedHeaderHasTheOnlyId : Rule (SecurityStep "receives from an NF or an SCP a message for another network") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase addedHeaderHasTheOnlyIdCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the SEPP represents a single PLMN ID or SNPN ID", true), ("the message has the 3gpp-Sbi-Originating-Network-Id header", false), ("the JSON of the message holds encBlockIndex", false)], deed := "gives this only PLMN ID or SNPN ID in the header", done := true }
  broken := { roles := ["SEPP"], facts := [("the SEPP represents a single PLMN ID or SNPN ID", true), ("the message has the 3gpp-Sbi-Originating-Network-Id header", false), ("the JSON of the message holds encBlockIndex", false)], deed := "gives this only PLMN ID or SNPN ID in the header", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addedHeaderHasTheOnlyId.watch : Watch addedHeaderHasTheOnlyId where read := onOccasion "receives from an NF or an SCP a message for another network" addedHeaderHasTheOnlyIdCases

def receivingSeppVerifiesTheHeaderCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has the 3gpp-Sbi-Originating-Network-Id header"], deeds := ["checks the network of the header against the N32-f context, the certificate or a configured list"] }]

/-- The SEPP that receives checks that the network that the header names is one of the sending SEPP, against the N32-f context, the certificate of this SEPP, or a list configured on the spot. -/
abbrev receivingSeppVerifiesTheHeader : Rule (SecurityStep "receives a message over N32") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase receivingSeppVerifiesTheHeaderCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true)], deed := "checks the network of the header against the N32-f context, the certificate or a configured list", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true)], deed := "checks the network of the header against the N32-f context, the certificate or a configured list", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivingSeppVerifiesTheHeader.watch : Watch receivingSeppVerifiesTheHeader where read := onOccasion "receives a message over N32" receivingSeppVerifiesTheHeaderCases

def wrongHeaderIsDiscardedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has the 3gpp-Sbi-Originating-Network-Id header"], no := ["the network of the header belongs to the sending SEPP"], deeds := ["discards the message"] }]

/-- The header names a network that is not one of the sending SEPP: the message is discarded. -/
abbrev wrongHeaderIsDiscarded : Rule (SecurityStep "receives a message over N32") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase wrongHeaderIsDiscardedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header belongs to the sending SEPP", false)], deed := "discards the message", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header belongs to the sending SEPP", false)], deed := "discards the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongHeaderIsDiscarded.watch : Watch wrongHeaderIsDiscarded where read := onOccasion "receives a message over N32" wrongHeaderIsDiscardedCases

def wrongHeaderIsNotForwardedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has the 3gpp-Sbi-Originating-Network-Id header"], no := ["the network of the header belongs to the sending SEPP"], deeds := ["forwards the message to the target NF"] }]

/-- Such a message does not reach the NF that it was for. -/
abbrev wrongHeaderIsNotForwarded : Rule (SecurityStep "receives a message over N32") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase wrongHeaderIsNotForwardedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header belongs to the sending SEPP", false)], deed := "forwards the message to the target NF", done := false }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header belongs to the sending SEPP", false)], deed := "forwards the message to the target NF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wrongHeaderIsNotForwarded.watch : Watch wrongHeaderIsNotForwarded where read := onOccasion "receives a message over N32" wrongHeaderIsNotForwardedCases

def rightHeaderIsForwardedCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the message has the 3gpp-Sbi-Originating-Network-Id header", "the network of the header belongs to the sending SEPP"], no := ["the message is malformed", "a Roaming Intermediary inserted or relocated an encBlockIndex"], deeds := ["forwards the message to the target NF"] }]

/-- The header names a network of the sending SEPP: the message goes on to the NF that it is for. A malformed message, or one whose references to encrypted blocks were touched, is apart. -/
abbrev rightHeaderIsForwarded : Rule (SecurityStep "receives a message over N32") where
  sources := [⟨"33.501", "5.9.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase rightHeaderIsForwardedCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header belongs to the sending SEPP", true), ("the message is malformed", false), ("a Roaming Intermediary inserted or relocated an encBlockIndex", false)], deed := "forwards the message to the target NF", done := true }
  broken := { roles := ["SEPP"], facts := [("the message has the 3gpp-Sbi-Originating-Network-Id header", true), ("the network of the header belongs to the sending SEPP", true), ("the message is malformed", false), ("a Roaming Intermediary inserted or relocated an encBlockIndex", false)], deed := "forwards the message to the target NF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rightHeaderIsForwarded.watch : Watch rightHeaderIsForwarded where read := onOccasion "receives a message over N32" rightHeaderIsForwardedCases

def n32cNamesBothNetworksCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["gives the identities of the initiating PLMN and of the target PLMN"] }]

/-- What the SEPP sends tells the target network and the Roaming Intermediaries which network starts the connection and which one it is for. -/
abbrev n32cNamesBothNetworks : Rule (SecurityStep "sets up N32-c through Roaming Intermediaries") where
  sources := [⟨"33.501", "5.9.3.2a"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase n32cNamesBothNetworksCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "gives the identities of the initiating PLMN and of the target PLMN", done := true }
  broken := { roles := ["SEPP"], deed := "gives the identities of the initiating PLMN and of the target PLMN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n32cNamesBothNetworks.watch : Watch n32cNamesBothNetworks where read := onOccasion "sets up N32-c through Roaming Intermediaries" n32cNamesBothNetworksCases

def hubMayUseServiceMessagesCases : List SecurityCase :=
  [{ who := ["Roaming Hub"], deeds := ["generates a message that rejects a registration", "generates a message that terminates a session", "generates a message that deregisters the UE"] }]

/-- A Roaming Hub may generate control plane messages in order to reject a registration, to end sessions or to deregister the UE. -/
abbrev hubMayUseServiceMessages : Rule (SecurityStep "decides to reject traffic") where
  sources := [⟨"33.501", "5.9.3.2a"⟩]
  strength := .may
  actors := ["Roaming Hub"]
  applies x := x.inCase hubMayUseServiceMessagesCases
  demands x := x.done = true
  respected := { roles := ["Roaming Hub"], deed := "generates a message that rejects a registration", done := true }
  broken := { roles := ["Roaming Hub"], deed := "generates a message that rejects a registration", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubMayUseServiceMessages.watch : Watch hubMayUseServiceMessages where read := onOccasion "decides to reject traffic" hubMayUseServiceMessagesCases

def hubUsesTheServiceOperationCases : List SecurityCase :=
  [{ who := ["Roaming Hub"], deeds := ["sends it with the corresponding NF service operation"] }]

/-- The Roaming Hub sends such a message with the service operation that the NF has for it. -/
abbrev hubUsesTheServiceOperation : Rule (SecurityStep "generates a control plane message for an NF") where
  sources := [⟨"33.501", "5.9.3.2a"⟩]
  strength := .must
  actors := ["Roaming Hub"]
  applies x := x.inCase hubUsesTheServiceOperationCases
  demands x := x.done = true
  respected := { roles := ["Roaming Hub"], deed := "sends it with the corresponding NF service operation", done := true }
  broken := { roles := ["Roaming Hub"], deed := "sends it with the corresponding NF service operation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hubUsesTheServiceOperation.watch : Watch hubUsesTheServiceOperation where read := onOccasion "generates a control plane message for an NF" hubUsesTheServiceOperationCases

def seppTreatsHubMessagesAlikeCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["handles it as a message without Roaming Intermediaries"] }]

/-- The SEPP does with such a message what it does with any message of N32-f that no intermediary has to do with. -/
abbrev seppTreatsHubMessagesAlike : Rule (SecurityStep "receives over N32-f a control plane message that a Roaming Hub generated") where
  sources := [⟨"33.501", "5.9.3.2a"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppTreatsHubMessagesAlikeCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "handles it as a message without Roaming Intermediaries", done := true }
  broken := { roles := ["SEPP"], deed := "handles it as a message without Roaming Intermediaries", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppTreatsHubMessagesAlike.watch : Watch seppTreatsHubMessagesAlike where read := onOccasion "receives over N32-f a control plane message that a Roaming Hub generated" seppTreatsHubMessagesAlikeCases

def n32fAttributesHaveIntegrityCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["protects the integrity of each attribute"] }]

/-- Every attribute that goes over N32-f is protected in integrity. -/
abbrev n32fAttributesHaveIntegrity : Rule (SecurityStep "sends attributes over N32-f") where
  sources := [⟨"33.501", "5.9.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase n32fAttributesHaveIntegrityCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "protects the integrity of each attribute", done := true }
  broken := { roles := ["SEPP"], deed := "protects the integrity of each attribute", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n32fAttributesHaveIntegrity.watch : Watch n32fAttributesHaveIntegrity where read := onOccasion "sends attributes over N32-f" n32fAttributesHaveIntegrityCases

def sensitiveAttributesAreCipheredCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the data-type encryption policy names the attribute"], deeds := ["ciphers the attribute"] },
   { who := ["SEPP"], so := ["it is an authentication vector"], deeds := ["ciphers the attribute"] },
   { who := ["SEPP"], so := ["it is cryptographic material"], deeds := ["ciphers the attribute"] },
   { who := ["SEPP"], so := ["it is location data"], deeds := ["ciphers the attribute"] },
   { who := ["SEPP"], so := ["it is the content of an SMS over SBI"], deeds := ["ciphers the attribute"] },
   { who := ["SEPP"], so := ["it is an authorisation token"], deeds := ["ciphers the attribute"] }]

/-- These attributes are ciphered over N32-f: those that the data-type encryption policy of the SEPP names, and, whatever this policy, authentication vectors, cryptographic material, location data, the content of an SMS over SBI, and authorisation tokens. -/
abbrev sensitiveAttributesAreCiphered : Rule (SecurityStep "sends attributes over N32-f") where
  sources := [⟨"33.501", "5.9.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase sensitiveAttributesAreCipheredCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the data-type encryption policy names the attribute", true)], deed := "ciphers the attribute", done := true }
  broken := { roles := ["SEPP"], facts := [("the data-type encryption policy names the attribute", true)], deed := "ciphers the attribute", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sensitiveAttributesAreCiphered.watch : Watch sensitiveAttributesAreCiphered where read := onOccasion "sends attributes over N32-f" sensitiveAttributesAreCipheredCases

def supiIsCipheredOnN32fCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["it is a SUPI"], deeds := ["ciphers the attribute"] }]

/-- The SUPI should be ciphered over N32-f. -/
abbrev supiIsCipheredOnN32f : Rule (SecurityStep "sends attributes over N32-f") where
  sources := [⟨"33.501", "5.9.3.3"⟩]
  strength := .should
  actors := ["SEPP"]
  applies x := x.inCase supiIsCipheredOnN32fCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("it is a SUPI", true)], deed := "ciphers the attribute", done := true }
  broken := { roles := ["SEPP"], facts := [("it is a SUPI", true)], deed := "ciphers the attribute", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supiIsCipheredOnN32f.watch : Watch supiIsCipheredOnN32f where read := onOccasion "sends attributes over N32-f" supiIsCipheredOnN32fCases

def ipupsForwardsActiveSessionsOnlyCases : List SecurityCase :=
  [{ who := ["IPUPS"], no := ["its F-TEID belongs to an active PDU session"], deeds := ["forwards the packet"] }]

/-- The IPUPS forwards no GTP-U packet whose F-TEID belongs to no active PDU session. -/
abbrev ipupsForwardsActiveSessionsOnly : Rule (SecurityStep "receives a GTP-U packet") where
  sources := [⟨"33.501", "5.9.3.4"⟩]
  strength := .must
  actors := ["IPUPS"]
  applies x := x.inCase ipupsForwardsActiveSessionsOnlyCases
  demands x := x.done = false
  respected := { roles := ["IPUPS"], facts := [("its F-TEID belongs to an active PDU session", false)], deed := "forwards the packet", done := false }
  broken := { roles := ["IPUPS"], facts := [("its F-TEID belongs to an active PDU session", false)], deed := "forwards the packet", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipupsForwardsActiveSessionsOnly.watch : Watch ipupsForwardsActiveSessionsOnly where read := onOccasion "receives a GTP-U packet" ipupsForwardsActiveSessionsOnlyCases

def ipupsDiscardsTheRestCases : List SecurityCase :=
  [{ who := ["IPUPS"], no := ["its F-TEID belongs to an active PDU session"], deeds := ["discards the packet"] },
   { who := ["IPUPS"], so := ["the GTP-U message is malformed"], deeds := ["discards the packet"] }]

/-- The IPUPS discards a GTP-U packet whose F-TEID belongs to no active PDU session, and one that is malformed. -/
abbrev ipupsDiscardsTheRest : Rule (SecurityStep "receives a GTP-U packet") where
  sources := [⟨"33.501", "5.9.3.4"⟩]
  strength := .must
  actors := ["IPUPS"]
  applies x := x.inCase ipupsDiscardsTheRestCases
  demands x := x.done = true
  respected := { roles := ["IPUPS"], facts := [("its F-TEID belongs to an active PDU session", false)], deed := "discards the packet", done := true }
  broken := { roles := ["IPUPS"], facts := [("its F-TEID belongs to an active PDU session", false)], deed := "discards the packet", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipupsDiscardsTheRest.watch : Watch ipupsDiscardsTheRest where read := onOccasion "receives a GTP-U packet" ipupsDiscardsTheRestCases

def nfNamesItsNetworkCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["gives its PLMN ID or SNPN ID in the 3gpp-Sbi-Originating-Network-Id header"] }]

/-- The NF that sends a service or subscription request, or a notification, gives its PLMN ID or SNPN ID in the 3gpp-Sbi-Originating-Network-Id header. -/
abbrev nfNamesItsNetwork : Rule (SecurityStep "sends a request or a notification to another NF") where
  sources := [⟨"33.501", "5.9.3.5"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase nfNamesItsNetworkCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "gives its PLMN ID or SNPN ID in the 3gpp-Sbi-Originating-Network-Id header", done := true }
  broken := { roles := ["NF"], deed := "gives its PLMN ID or SNPN ID in the 3gpp-Sbi-Originating-Network-Id header", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfNamesItsNetwork.watch : Watch nfNamesItsNetwork where read := onOccasion "sends a request or a notification to another NF" nfNamesItsNetworkCases

def nfNamesTheNetworkItActsForCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the NF supports several PLMN IDs or SNPN IDs"], deeds := ["gives the PLMN ID or SNPN ID on behalf of which it sends"] }]

/-- An NF with several PLMN IDs or SNPN IDs gives the one on behalf of which it sends the message. -/
abbrev nfNamesTheNetworkItActsFor : Rule (SecurityStep "sends a request or a notification to another NF") where
  sources := [⟨"33.501", "5.9.3.5"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase nfNamesTheNetworkItActsForCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the NF supports several PLMN IDs or SNPN IDs", true)], deed := "gives the PLMN ID or SNPN ID on behalf of which it sends", done := true }
  broken := { roles := ["NF"], facts := [("the NF supports several PLMN IDs or SNPN IDs", true)], deed := "gives the PLMN ID or SNPN ID on behalf of which it sends", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfNamesTheNetworkItActsFor.watch : Watch nfNamesTheNetworkItActsFor where read := onOccasion "sends a request or a notification to another NF" nfNamesTheNetworkItActsForCases

/-! ## monitoring of signalling (33.501 5.9.4) -/

def monitoringConfigurationIsProtectedCases : List SecurityCase :=
  [{ who := ["STM Management Producer", "STM Management Consumer"], deeds := ["supports mutual authentication for the management of monitoring", "supports integrity protection for the management of monitoring", "supports replay protection for the management of monitoring", "supports confidentiality protection for the management of monitoring"] },
   { who := ["STM Management Producer"], deeds := ["supports the authorisation of the STM Management Consumer"] }]

/-- Between the producer and the consumer of the management of signalling monitoring, mutual authentication, integrity, replay and confidentiality protection are supported, and the consumer can be authorised. -/
abbrev monitoringConfigurationIsProtected : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.4.1"⟩]
  strength := .must
  actors := ["STM Management Producer", "STM Management Consumer"]
  applies x := x.inCase monitoringConfigurationIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["STM Management Producer"], deed := "supports mutual authentication for the management of monitoring", done := true }
  broken := { roles := ["STM Management Producer"], deed := "supports mutual authentication for the management of monitoring", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringConfigurationIsProtected.watch : Watch monitoringConfigurationIsProtected where read := onOccasion "declares what it supports" monitoringConfigurationIsProtectedCases

def monitoringStreamIsProtectedCases : List SecurityCase :=
  [{ who := ["STM Data Producer"], deeds := ["supports mutual authentication with the STM Data Consumer"] }]

/-- Between the producer of the monitoring data in the 5GC and its consumer, mutual authentication is supported. -/
abbrev monitoringStreamIsProtected : Rule (SecurityStep "declares what it supports") where
  sources := [⟨"33.501", "5.9.4.2"⟩]
  strength := .must
  actors := ["STM Data Producer"]
  applies x := x.inCase monitoringStreamIsProtectedCases
  demands x := x.done = true
  respected := { roles := ["STM Data Producer"], deed := "supports mutual authentication with the STM Data Consumer", done := true }
  broken := { roles := ["STM Data Producer"], deed := "supports mutual authentication with the STM Data Consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringStreamIsProtected.watch : Watch monitoringStreamIsProtected where read := onOccasion "declares what it supports" monitoringStreamIsProtectedCases

def monitoringStreamIsSafeCases : List SecurityCase :=
  [{ who := ["STM Data Producer"], deeds := ["protects the confidentiality of the stream", "protects the integrity of the stream", "protects the stream against replay"] }]

/-- The stream of monitoring data is protected in confidentiality, in integrity and against replay. -/
abbrev monitoringStreamIsSafe : Rule (SecurityStep "streams copies of signalling for monitoring") where
  sources := [⟨"33.501", "5.9.4.2"⟩]
  strength := .must
  actors := ["STM Data Producer"]
  applies x := x.inCase monitoringStreamIsSafeCases
  demands x := x.done = true
  respected := { roles := ["STM Data Producer"], deed := "protects the confidentiality of the stream", done := true }
  broken := { roles := ["STM Data Producer"], deed := "protects the confidentiality of the stream", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoringStreamIsSafe.watch : Watch monitoringStreamIsSafe where read := onOccasion "streams copies of signalling for monitoring" monitoringStreamIsSafeCases

def storedKeysAreNotMonitoredCases : List SecurityCase :=
  [{ who := ["STM Data Producer", "NF"], deeds := ["lets a stored key leave the secure environment of the NF"] }]

/-- Monitoring takes no key out of the secure environment of the NF where it is stored. -/
abbrev storedKeysAreNotMonitored : Rule (SecurityStep "streams copies of signalling for monitoring") where
  sources := [⟨"33.501", "5.9.4.2"⟩]
  strength := .must
  actors := ["STM Data Producer", "NF"]
  applies x := x.inCase storedKeysAreNotMonitoredCases
  demands x := x.done = false
  respected := { roles := ["STM Data Producer"], deed := "lets a stored key leave the secure environment of the NF", done := false }
  broken := { roles := ["STM Data Producer"], deed := "lets a stored key leave the secure environment of the NF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedKeysAreNotMonitored.watch : Watch storedKeysAreNotMonitored where read := onOccasion "streams copies of signalling for monitoring" storedKeysAreNotMonitoredCases

def monitoredKeysAreMaskedCases : List SecurityCase :=
  [{ who := ["STM Data Producer"], so := ["the copied message carries a key"], deeds := ["masks the key with a string of the same length"] }]

/-- A key that a copied message carries is replaced by a string of the same length. -/
abbrev monitoredKeysAreMasked : Rule (SecurityStep "streams copies of signalling for monitoring") where
  sources := [⟨"33.501", "5.9.4.2"⟩]
  strength := .must
  actors := ["STM Data Producer"]
  applies x := x.inCase monitoredKeysAreMaskedCases
  demands x := x.done = true
  respected := { roles := ["STM Data Producer"], facts := [("the copied message carries a key", true)], deed := "masks the key with a string of the same length", done := true }
  broken := { roles := ["STM Data Producer"], facts := [("the copied message carries a key", true)], deed := "masks the key with a string of the same length", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoredKeysAreMasked.watch : Watch monitoredKeysAreMasked where read := onOccasion "streams copies of signalling for monitoring" monitoredKeysAreMaskedCases

end FiveG.Security
