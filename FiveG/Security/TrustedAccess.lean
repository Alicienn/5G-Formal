import FiveG.Security.Events

/-! Access to the 5GC over a trusted non-3GPP network, through a TNAP and a TNGF (33.501 7A.1 to 7A.2.3), the move from one access point to another (7A.2.1.2, and 7A.2.4.2 with a TWIF), and the choice between two nodes of access for the slices of the UE (7.2.1 and 7A.2.1.1).
The policy of the home operator on what it trusts is no rule. That the UE receives an IP configuration happens to it and asks nothing of it. "R0KH" is the role of the node that holds the root key of Fast BSS Transition (FT). -/
namespace FiveG.Security

/-! ## A node of access that does not suit the slices (33.501 7.2.1, 7A.2.1.1) -/

def amfMayCheckTheAccessNodeCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["determines whether the node is appropriate for the selected slice"] }]

/-- The AMF may look whether the N3IWF or the TNGF is right for the slices selected, as 23.502 says. -/
abbrev amfMayCheckTheAccessNode : Rule (SecurityStep "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfMayCheckTheAccessNodeCases
  demands x := x.done = true
  respected := { roles := ["AMF"], deed := "determines whether the node is appropriate for the selected slice", done := true }
  broken := { roles := ["AMF"], deed := "determines whether the node is appropriate for the selected slice", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayCheckTheAccessNode.watch : Watch amfMayCheckTheAccessNode where read := onOccasion "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF" amfMayCheckTheAccessNodeCases

def suitedNodeGetsTheAcceptCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it found the node unsuited to the selected slice"], deeds := ["sends the NAS Registration Accept over N2 towards the node"] }]

/-- Unless it found the node unsuited, the AMF sends the Registration Accept to it over N2. -/
abbrev suitedNodeGetsTheAccept : Rule (SecurityStep "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase suitedNodeGetsTheAcceptCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", false)], deed := "sends the NAS Registration Accept over N2 towards the node", done := true }
  broken := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", false)], deed := "sends the NAS Registration Accept over N2 towards the node", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suitedNodeGetsTheAccept.watch : Watch suitedNodeGetsTheAccept where read := onOccasion "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF" suitedNodeGetsTheAcceptCases

def unsuitedNodeGetsNoAcceptCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it found the node unsuited to the selected slice"], deeds := ["sends the NAS Registration Accept over N2 towards the node"] }]

/-- With an unsuited node there is no Registration Accept. -/
abbrev unsuitedNodeGetsNoAccept : Rule (SecurityStep "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unsuitedNodeGetsNoAcceptCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", true)], deed := "sends the NAS Registration Accept over N2 towards the node", done := false }
  broken := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", true)], deed := "sends the NAS Registration Accept over N2 towards the node", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsuitedNodeGetsNoAccept.watch : Watch unsuitedNodeGetsNoAccept where read := onOccasion "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF" unsuitedNodeGetsNoAcceptCases

def unsuitedNodeBringsARejectCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it found the node unsuited to the selected slice"], deeds := ["sends a Registration Reject to the UE via the node as in 23.502", "ciphers the Registration Reject", "protects the integrity of the Registration Reject"] }]

/-- The UE then gets a Registration Reject through this node, ciphered and with its integrity protected. -/
abbrev unsuitedNodeBringsAReject : Rule (SecurityStep "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase unsuitedNodeBringsARejectCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", true)], deed := "sends a Registration Reject to the UE via the node as in 23.502", done := true }
  broken := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", true)], deed := "sends a Registration Reject to the UE via the node as in 23.502", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsuitedNodeBringsAReject.watch : Watch unsuitedNodeBringsAReject where read := onOccasion "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF" unsuitedNodeBringsARejectCases

def suitedNodeBringsNoRejectCases : List SecurityCase :=
  [{ who := ["AMF"], no := ["it found the node unsuited to the selected slice"], deeds := ["sends a Registration Reject to the UE via the node as in 23.502"] }]

/-- A node that the AMF did not find unsuited is no reason for this reject. -/
abbrev suitedNodeBringsNoReject : Rule (SecurityStep "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase suitedNodeBringsNoRejectCases
  demands x := x.done = false
  respected := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", false)], deed := "sends a Registration Reject to the UE via the node as in 23.502", done := false }
  broken := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", false)], deed := "sends a Registration Reject to the UE via the node as in 23.502", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suitedNodeBringsNoReject.watch : Watch suitedNodeBringsNoReject where read := onOccasion "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF" suitedNodeBringsNoRejectCases

def policyMayBeUpdatedBeforeTheRejectCases : List SecurityCase :=
  [{ who := ["AMF"], so := ["it found the node unsuited to the selected slice"], deeds := ["triggers the UE policy update procedure"] }]

/-- Before that, the AMF may have the policy of the UE updated as 23.502 says. -/
abbrev policyMayBeUpdatedBeforeTheReject : Rule (SecurityStep "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase policyMayBeUpdatedBeforeTheRejectCases
  demands x := x.done = true
  respected := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", true)], deed := "triggers the UE policy update procedure", done := true }
  broken := { roles := ["AMF"], facts := [("it found the node unsuited to the selected slice", true)], deed := "triggers the UE policy update procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyMayBeUpdatedBeforeTheReject.watch : Watch policyMayBeUpdatedBeforeTheReject where read := onOccasion "receives the NGAP Initial Context Setup Response of an N3IWF or TNGF" policyMayBeUpdatedBeforeTheRejectCases

def ueVerifiesTheRejectCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["deciphers the Registration Reject", "verifies the integrity of the Registration Reject"] }]

/-- The UE deciphers the reject and verifies its integrity. -/
abbrev ueVerifiesTheReject : Rule (SecurityStep "receives a Registration Reject via an N3IWF or TNGF unsuited to the slice") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueVerifiesTheRejectCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "deciphers the Registration Reject", done := true }
  broken := { roles := ["UE"], deed := "deciphers the Registration Reject", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueVerifiesTheReject.watch : Watch ueVerifiesTheReject where read := onOccasion "receives a Registration Reject via an N3IWF or TNGF unsuited to the slice" ueVerifiesTheRejectCases

def verifiedRejectBringsANewNodeCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the integrity of the reject is verified with success"], deeds := ["selects a new N3IWF or TNGF and sends the AMF a Registration Request via it"] }]

/-- If this succeeds, it registers again through another node that it selects, of the same kind as the first. -/
abbrev verifiedRejectBringsANewNode : Rule (SecurityStep "receives a Registration Reject via an N3IWF or TNGF unsuited to the slice") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase verifiedRejectBringsANewNodeCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the integrity of the reject is verified with success", true)], deed := "selects a new N3IWF or TNGF and sends the AMF a Registration Request via it", done := true }
  broken := { roles := ["UE"], facts := [("the integrity of the reject is verified with success", true)], deed := "selects a new N3IWF or TNGF and sends the AMF a Registration Request via it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verifiedRejectBringsANewNode.watch : Watch verifiedRejectBringsANewNode where read := onOccasion "receives a Registration Reject via an N3IWF or TNGF unsuited to the slice" verifiedRejectBringsANewNodeCases

def falseRejectIsNotFollowedCases : List SecurityCase :=
  [{ who := ["UE"], no := ["the integrity of the reject is verified with success"], deeds := ["selects a new N3IWF or TNGF and sends the AMF a Registration Request via it"] }]

/-- A reject that fails the check does not send the UE to another node. -/
abbrev falseRejectIsNotFollowed : Rule (SecurityStep "receives a Registration Reject via an N3IWF or TNGF unsuited to the slice") where
  sources := [⟨"33.501", "7.2.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase falseRejectIsNotFollowedCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("the integrity of the reject is verified with success", false)], deed := "selects a new N3IWF or TNGF and sends the AMF a Registration Request via it", done := false }
  broken := { roles := ["UE"], facts := [("the integrity of the reject is verified with success", false)], deed := "selects a new N3IWF or TNGF and sends the AMF a Registration Request via it", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def falseRejectIsNotFollowed.watch : Watch falseRejectIsNotFollowed where read := onOccasion "receives a Registration Reject via an N3IWF or TNGF unsuited to the slice" falseRejectIsNotFollowedCases

/-! ## Registration over trusted access: as far as the keys (33.501 7A.1, 7A.2.1.1) -/

def ueSelectsATnanCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["selects a PLMN and a TNAN by the procedure of 23.501 6.3.12", "discovers the PLMNs with which the TNAN supports trusted connectivity"] }]

/-- The UE selects a PLMN and a TNAN for it by the procedure of 23.501, in which it learns for which PLMNs the TNAN has trusted connectivity. -/
abbrev ueSelectsATnan : Rule (SecurityStep "decides to register over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSelectsATnanCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "selects a PLMN and a TNAN by the procedure of 23.501 6.3.12", done := true }
  broken := { roles := ["UE"], deed := "selects a PLMN and a TNAN by the procedure of 23.501 6.3.12", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSelectsATnan.watch : Watch ueSelectsATnan where read := onOccasion "decides to register over trusted non-3GPP access" ueSelectsATnanCases

def layerTwoConnectionComesFirstCases : List SecurityCase :=
  [{ who := ["UE", "TNAP"], so := ["the access is IEEE 802.11"], deeds := ["performs an IEEE 802.11 association"] },
   { who := ["UE", "TNAP"], so := ["the access is PPP"], deeds := ["performs a PPP LCP negotiation"] }]

/-- The connection to the TNAP is an association for IEEE 802.11, and a negotiation of LCP for PPP. Another technology may need none. -/
abbrev layerTwoConnectionComesFirst : Rule (SecurityStep "connects at layer 2 over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNAP"]
  applies x := x.inCase layerTwoConnectionComesFirstCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the access is IEEE 802.11", true)], deed := "performs an IEEE 802.11 association", done := true }
  broken := { roles := ["UE"], facts := [("the access is IEEE 802.11", true)], deed := "performs an IEEE 802.11 association", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def layerTwoConnectionComesFirst.watch : Watch layerTwoConnectionComesFirst where read := onOccasion "connects at layer 2 over trusted non-3GPP access" layerTwoConnectionComesFirstCases

def ueAuthenticatesWithTheTnanCases : List SecurityCase :=
  [{ who := ["UE", "TNGF", "AMF"], deeds := ["executes the EAP-5G procedure of 7.2.1 with the changes of 7A.2.1.1"] }]

/-- The registration to the 5GC is at the same time the authentication with the TNAN, by the EAP-5G procedure of 7.2.1 with the changes of this clause. -/
abbrev ueAuthenticatesWithTheTnan : Rule (SecurityStep "registers over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNGF", "AMF"]
  applies x := x.inCase ueAuthenticatesWithTheTnanCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "executes the EAP-5G procedure of 7.2.1 with the changes of 7A.2.1.1", done := true }
  broken := { roles := ["UE"], deed := "executes the EAP-5G procedure of 7.2.1 with the changes of 7A.2.1.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAuthenticatesWithTheTnan.watch : Watch ueAuthenticatesWithTheTnan where read := onOccasion "registers over trusted non-3GPP access" ueAuthenticatesWithTheTnanCases

def ueNaiLeadsToATngfCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["provides a NAI that triggers an AAA request to a TNGF"] }]

/-- The UE gives a NAI that makes the TNAP turn to a TNGF. -/
abbrev ueNaiLeadsToATngf : Rule (SecurityStep "registers over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueNaiLeadsToATngfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "provides a NAI that triggers an AAA request to a TNGF", done := true }
  broken := { roles := ["UE"], deed := "provides a NAI that triggers an AAA request to a TNGF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueNaiLeadsToATngf.watch : Watch ueNaiLeadsToATngf where read := onOccasion "registers over trusted non-3GPP access" ueNaiLeadsToATngfCases

def eapGoesInLayerTwoCases : List SecurityCase :=
  [{ who := ["UE", "TNAP"], deeds := ["encapsulates the EAP message into layer-2 packets"] }]

/-- EAP messages between the UE and the TNAP are in packets of layer 2. -/
abbrev eapGoesInLayerTwo : Rule (SecurityStep "sends an EAP message between a UE and a TNAP") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNAP"]
  applies x := x.inCase eapGoesInLayerTwoCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "encapsulates the EAP message into layer-2 packets", done := true }
  broken := { roles := ["UE"], deed := "encapsulates the EAP message into layer-2 packets", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapGoesInLayerTwo.watch : Watch eapGoesInLayerTwo where read := onOccasion "sends an EAP message between a UE and a TNAP" eapGoesInLayerTwoCases

def tnapAsksTheTngfCases : List SecurityCase :=
  [{ who := ["TNAP"], deeds := ["sends an AAA request to a TNGF"] }]

/-- The TNAP sends a AAA request to a TNGF. -/
abbrev tnapAsksTheTngf : Rule (SecurityStep "receives the NAI of a UE for trusted access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["TNAP"]
  applies x := x.inCase tnapAsksTheTngfCases
  demands x := x.done = true
  respected := { roles := ["TNAP"], deed := "sends an AAA request to a TNGF", done := true }
  broken := { roles := ["TNAP"], deed := "sends an AAA request to a TNGF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tnapAsksTheTngf.watch : Watch tnapAsksTheTngf where read := onOccasion "receives the NAI of a UE for trusted access" tnapAsksTheTngfCases

def eapGoesInAaaCases : List SecurityCase :=
  [{ who := ["TNAP", "TNGF"], deeds := ["encapsulates the EAP packet into an AAA message"] }]

/-- Between the TNAP and the TNGF, EAP packets are in AAA messages. -/
abbrev eapGoesInAaa : Rule (SecurityStep "sends an EAP packet between a TNAP and a TNGF") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["TNAP", "TNGF"]
  applies x := x.inCase eapGoesInAaaCases
  demands x := x.done = true
  respected := { roles := ["TNAP"], deed := "encapsulates the EAP packet into an AAA message", done := true }
  broken := { roles := ["TNAP"], deed := "encapsulates the EAP packet into an AAA message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eapGoesInAaa.watch : Watch eapGoesInAaa where read := onOccasion "sends an EAP packet between a TNAP and a TNGF" eapGoesInAaaCases

def tngfTerminatesEapFiveGCases : List SecurityCase :=
  [{ who := ["TNGF"], deeds := ["terminates the EAP-5G signalling", "forwards the NAS message to the 5GC"] }]

/-- The TNGF is the end of the EAP-5G signalling, and passes the NAS message on to the 5GC. -/
abbrev tngfTerminatesEapFiveG : Rule (SecurityStep "receives an EAP-5G packet with a NAS message of a UE") where
  sources := [⟨"33.501", "7A.1"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase tngfTerminatesEapFiveGCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], deed := "terminates the EAP-5G signalling", done := true }
  broken := { roles := ["TNGF"], deed := "terminates the EAP-5G signalling", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tngfTerminatesEapFiveG.watch : Watch tngfTerminatesEapFiveG where read := onOccasion "receives an EAP-5G packet with a NAS message of a UE" tngfTerminatesEapFiveGCases

def trustedEapIsNotInIkev2Cases : List SecurityCase :=
  [{ who := ["UE", "TNGF"], deeds := ["encapsulates the EAP-5G packet into IKEv2 packets"] }]

/-- Over trusted access, EAP-5G packets do not travel in IKEv2. -/
abbrev trustedEapIsNotInIkev2 : Rule (SecurityStep "sends an EAP-5G packet over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNGF"]
  applies x := x.inCase trustedEapIsNotInIkev2Cases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "encapsulates the EAP-5G packet into IKEv2 packets", done := false }
  broken := { roles := ["UE"], deed := "encapsulates the EAP-5G packet into IKEv2 packets", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trustedEapIsNotInIkev2.watch : Watch trustedEapIsNotInIkev2 where read := onOccasion "sends an EAP-5G packet over trusted non-3GPP access" trustedEapIsNotInIkev2Cases

def ueIdIsInTheAnParametersCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["includes a 5G-GUTI or a SUCI as UE Id in the AN parameters"] }]

/-- The AN parameters have a UE Id, which is a 5G-GUTI or a SUCI. -/
abbrev ueIdIsInTheAnParameters : Rule (SecurityStep "sends its Registration Request over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueIdIsInTheAnParametersCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "includes a 5G-GUTI or a SUCI as UE Id in the AN parameters", done := true }
  broken := { roles := ["UE"], deed := "includes a 5G-GUTI or a SUCI as UE Id in the AN parameters", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIdIsInTheAnParameters.watch : Watch ueIdIsInTheAnParameters where read := onOccasion "sends its Registration Request over trusted non-3GPP access" ueIdIsInTheAnParametersCases

def tngfStoresTheUeIdCases : List SecurityCase :=
  [{ who := ["TNGF"], deeds := ["stores the UE Id as key identifier"] }]

/-- The TNGF stores its value: it will identify the key in the IKE exchange. -/
abbrev tngfStoresTheUeId : Rule (SecurityStep "receives the UE Id in the AN parameters") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase tngfStoresTheUeIdCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], deed := "stores the UE Id as key identifier", done := true }
  broken := { roles := ["TNGF"], deed := "stores the UE Id as key identifier", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tngfStoresTheUeId.watch : Watch tngfStoresTheUeId where read := onOccasion "receives the UE Id in the AN parameters" tngfStoresTheUeIdCases

def ktngfIsCreatedCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["creates KTNGF as in A.9"] },
   { who := ["AMF"], deeds := ["creates KTNGF as in A.9", "transfers KTNGF to the TNGF in the N2 Initial Context Setup Request"] }]

/-- After the success, the UE and the AMF create KTNGF as annex A.9 says, and the AMF gives it to the TNGF in the INITIAL CONTEXT SETUP REQUEST. -/
abbrev ktngfIsCreated : Rule (SecurityStep "has run a successful authentication over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase ktngfIsCreatedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "creates KTNGF as in A.9", done := true }
  broken := { roles := ["UE"], deed := "creates KTNGF as in A.9", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ktngfIsCreated.watch : Watch ktngfIsCreated where read := onOccasion "has run a successful authentication over trusted non-3GPP access" ktngfIsCreatedCases

def tngfMakesKtnapCases : List SecurityCase :=
  [{ who := ["TNGF"], deeds := ["generates KTNAP as in A.22", "transfers KTNAP to the TNAP in an AAA message"] }]

/-- The TNGF generates KTNAP as annex A.22 says and gives it to the TNAP in a AAA message. -/
abbrev tngfMakesKtnap : Rule (SecurityStep "receives KTNGF from the AMF") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase tngfMakesKtnapCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], deed := "generates KTNAP as in A.22", done := true }
  broken := { roles := ["TNGF"], deed := "generates KTNAP as in A.22", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tngfMakesKtnap.watch : Watch tngfMakesKtnap where read := onOccasion "receives KTNGF from the AMF" tngfMakesKtnapCases

def tngfTellsItsAddressCases : List SecurityCase :=
  [{ who := ["TNGF"], deeds := ["sends the UE an EAP-Request/5G-Notification with the TNGF Contact Info", "includes the IP address of the TNGF in the TNGF Contact Info"] }]

/-- It sends the UE an EAP-Request/5G-Notification with its contact information, its IP address among it. -/
abbrev tngfTellsItsAddress : Rule (SecurityStep "receives KTNGF from the AMF") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase tngfTellsItsAddressCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], deed := "sends the UE an EAP-Request/5G-Notification with the TNGF Contact Info", done := true }
  broken := { roles := ["TNGF"], deed := "sends the UE an EAP-Request/5G-Notification with the TNGF Contact Info", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tngfTellsItsAddress.watch : Watch tngfTellsItsAddress where read := onOccasion "receives KTNGF from the AMF" tngfTellsItsAddressCases

def notifiedUeGetsTheSuccessCases : List SecurityCase :=
  [{ who := ["TNGF"], so := ["it received the EAP-Response/5G-Notification"], deeds := ["sends the message with the EAP-Success"] }]

/-- After the EAP-Response/5G-Notification of the UE, the TNGF sends the EAP-Success. -/
abbrev notifiedUeGetsTheSuccess : Rule (SecurityStep "has sent a UE the EAP-Request/5G-Notification") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase notifiedUeGetsTheSuccessCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], facts := [("it received the EAP-Response/5G-Notification", true)], deed := "sends the message with the EAP-Success", done := true }
  broken := { roles := ["TNGF"], facts := [("it received the EAP-Response/5G-Notification", true)], deed := "sends the message with the EAP-Success", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiedUeGetsTheSuccess.watch : Watch notifiedUeGetsTheSuccess where read := onOccasion "has sent a UE the EAP-Request/5G-Notification" notifiedUeGetsTheSuccessCases

def noSuccessBeforeTheNotificationCases : List SecurityCase :=
  [{ who := ["TNGF"], no := ["it received the EAP-Response/5G-Notification"], deeds := ["sends the message with the EAP-Success"] }]

/-- It does not send it before this response. -/
abbrev noSuccessBeforeTheNotification : Rule (SecurityStep "has sent a UE the EAP-Request/5G-Notification") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase noSuccessBeforeTheNotificationCases
  demands x := x.done = false
  respected := { roles := ["TNGF"], facts := [("it received the EAP-Response/5G-Notification", false)], deed := "sends the message with the EAP-Success", done := false }
  broken := { roles := ["TNGF"], facts := [("it received the EAP-Response/5G-Notification", false)], deed := "sends the message with the EAP-Success", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSuccessBeforeTheNotification.watch : Watch noSuccessBeforeTheNotification where read := onOccasion "has sent a UE the EAP-Request/5G-Notification" noSuccessBeforeTheNotificationCases

/-! ## Registration over trusted access: the two layers of protection (33.501 7A.1, 7A.2.1.1) -/

def ktnapSecuresLayerTwoCases : List SecurityCase :=
  [{ who := ["UE", "TNAP"], so := ["they carry out the step that secures layer 2"], deeds := ["derives security keys from KTNAP according to the non-3GPP technology", "establishes a security association to protect all subsequent traffic"] }]

/-- From the common KTNAP, the UE and the TNAP derive keys in the way of the technology used, and set up a security association that protects all the traffic that follows. Whether they take this step at all is left open by a note; the rule speaks of those that do. -/
abbrev ktnapSecuresLayerTwo : Rule (SecurityStep "has KTNAP for a UE and a TNAP") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNAP"]
  applies x := x.inCase ktnapSecuresLayerTwoCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("they carry out the step that secures layer 2", true)], deed := "derives security keys from KTNAP according to the non-3GPP technology", done := true }
  broken := { roles := ["UE"], facts := [("they carry out the step that secures layer 2", true)], deed := "derives security keys from KTNAP according to the non-3GPP technology", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ktnapSecuresLayerTwo.watch : Watch ktnapSecuresLayerTwo where read := onOccasion "has KTNAP for a UE and a TNAP" ktnapSecuresLayerTwoCases

def ktnapIsThePmkCases : List SecurityCase :=
  [{ who := ["UE", "TNAP"], so := ["the access is IEEE 802.11", "they carry out the step that secures layer 2"], deeds := ["uses KTNAP as the Pairwise Master Key", "executes a 4-way handshake"] }]

/-- For IEEE 802.11, KTNAP is the pairwise master key of a 4-way handshake, if layer 2 is secured at all: a note leaves this open. -/
abbrev ktnapIsThePmk : Rule (SecurityStep "has KTNAP for a UE and a TNAP") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNAP"]
  applies x := x.inCase ktnapIsThePmkCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the access is IEEE 802.11", true), ("they carry out the step that secures layer 2", true)], deed := "uses KTNAP as the Pairwise Master Key", done := true }
  broken := { roles := ["UE"], facts := [("the access is IEEE 802.11", true), ("they carry out the step that secures layer 2", true)], deed := "uses KTNAP as the Pairwise Master Key", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ktnapIsThePmk.watch : Watch ktnapIsThePmk where read := onOccasion "has KTNAP for a UE and a TNAP" ktnapIsThePmkCases

def layerTwoIsProtectedFromThenCases : List SecurityCase :=
  [{ who := ["UE", "TNAP"], deeds := ["encrypts the message", "protects the integrity of the message"] }]

/-- Each message between them is encrypted from then on and has its integrity protected. -/
abbrev layerTwoIsProtectedFromThen : Rule (SecurityStep "sends a message between a UE and a TNAP after the layer-2 security association") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNAP"]
  applies x := x.inCase layerTwoIsProtectedFromThenCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "encrypts the message", done := true }
  broken := { roles := ["UE"], deed := "encrypts the message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def layerTwoIsProtectedFromThen.watch : Watch layerTwoIsProtectedFromThen where read := onOccasion "sends a message between a UE and a TNAP after the layer-2 security association" layerTwoIsProtectedFromThenCases

def ueOpensIkeWithTheTngfCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["initiates an IKE_INIT exchange with the TNGF", "initiates an IKE_AUTH exchange", "includes the UE Id that it gave in the AN parameters"] }]

/-- The UE opens IKE_INIT with the TNGF at the address received, then IKE_AUTH, where it gives the same UE Id as in its AN parameters. -/
abbrev ueOpensIkeWithTheTngf : Rule (SecurityStep "has received the address of the TNGF and the EAP-Success") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueOpensIkeWithTheTngfCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "initiates an IKE_INIT exchange with the TNGF", done := true }
  broken := { roles := ["UE"], deed := "initiates an IKE_INIT exchange with the TNGF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueOpensIkeWithTheTngf.watch : Watch ueOpensIkeWithTheTngf where read := onOccasion "has received the address of the TNGF and the EAP-Success" ueOpensIkeWithTheTngfCases

def ktipsecAuthenticatesBothCases : List SecurityCase :=
  [{ who := ["UE", "TNGF"], deeds := ["derives KTIPSec as in A.22", "uses KTIPSec for mutual authentication", "negotiates NULL encryption"] }]

/-- KTIPSec, derived as annex A.22 says, serves for the mutual authentication, and the encryption negotiated is the NULL one of RFC 2410. -/
abbrev ktipsecAuthenticatesBoth : Rule (SecurityStep "sets up the IPsec SA between a UE and a TNGF") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNGF"]
  applies x := x.inCase ktipsecAuthenticatesBothCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "derives KTIPSec as in A.22", done := true }
  broken := { roles := ["UE"], deed := "derives KTIPSec as in A.22", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ktipsecAuthenticatesBoth.watch : Watch ktipsecAuthenticatesBoth where read := onOccasion "sets up the IPsec SA between a UE and a TNGF" ktipsecAuthenticatesBothCases

def nwtProtectsIntegrityOnlyCases : List SecurityCase :=
  [{ who := ["UE", "TNGF"], deeds := ["protects the integrity of the traffic with the IPsec SA"] }]

/-- This SA protects integrity. -/
abbrev nwtProtectsIntegrityOnly : Rule (SecurityStep "sends traffic over the IPsec SA between a UE and a TNGF") where
  sources := [⟨"33.501", "7A.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNGF"]
  applies x := x.inCase nwtProtectsIntegrityOnlyCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "protects the integrity of the traffic with the IPsec SA", done := true }
  broken := { roles := ["UE"], deed := "protects the integrity of the traffic with the IPsec SA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwtProtectsIntegrityOnly.watch : Watch nwtProtectsIntegrityOnly where read := onOccasion "sends traffic over the IPsec SA between a UE and a TNGF" nwtProtectsIntegrityOnlyCases

def nwtDoesNotEncryptCases : List SecurityCase :=
  [{ who := ["UE", "TNGF"], deeds := ["encrypts the traffic with the IPsec SA"] }]

/-- It applies no encryption: layer 2 does. -/
abbrev nwtDoesNotEncrypt : Rule (SecurityStep "sends traffic over the IPsec SA between a UE and a TNGF") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNGF"]
  applies x := x.inCase nwtDoesNotEncryptCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "encrypts the traffic with the IPsec SA", done := false }
  broken := { roles := ["UE"], deed := "encrypts the traffic with the IPsec SA", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwtDoesNotEncrypt.watch : Watch nwtDoesNotEncrypt where read := onOccasion "sends traffic over the IPsec SA between a UE and a TNGF" nwtDoesNotEncryptCases

def mobikeMayBeNegotiatedCases : List SecurityCase :=
  [{ who := ["UE", "TNGF"], deeds := ["negotiates the support of MOBIKE of RFC 4555"] }]

/-- The UE and the TNGF may negotiate MOBIKE, to bring the IPsec connection back quickly later. -/
abbrev mobikeMayBeNegotiated : Rule (SecurityStep "runs the IKE negotiation of trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.1"⟩]
  strength := .may
  actors := ["UE", "TNGF"]
  applies x := x.inCase mobikeMayBeNegotiatedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "negotiates the support of MOBIKE of RFC 4555", done := true }
  broken := { roles := ["UE"], deed := "negotiates the support of MOBIKE of RFC 4555", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobikeMayBeNegotiated.watch : Watch mobikeMayBeNegotiated where read := onOccasion "runs the IKE negotiation of trusted non-3GPP access" mobikeMayBeNegotiatedCases

def separateSasMayBeUsedCases : List SecurityCase :=
  [{ who := ["UE", "TNGF"], deeds := ["uses separate IPsec SAs for NAS and for the PDU sessions"] }]

/-- NAS and the PDU sessions may have IPsec SAs of their own. -/
abbrev separateSasMayBeUsed : Rule (SecurityStep "has NAS messages and PDU sessions over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.1"⟩]
  strength := .may
  actors := ["UE", "TNGF"]
  applies x := x.inCase separateSasMayBeUsedCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses separate IPsec SAs for NAS and for the PDU sessions", done := true }
  broken := { roles := ["UE"], deed := "uses separate IPsec SAs for NAS and for the PDU sessions", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def separateSasMayBeUsed.watch : Watch separateSasMayBeUsed where read := onOccasion "has NAS messages and PDU sessions over trusted non-3GPP access" separateSasMayBeUsedCases

def sessionGetsItsChildSaCases : List SecurityCase :=
  [{ who := ["TNGF"], deeds := ["initiates at least one IPsec child SA for the PDU session"] }]

/-- When the UE establishes a PDU session, the TNGF starts the establishment of at least one IPsec child SA for it. -/
abbrev sessionGetsItsChildSa : Rule (SecurityStep "has a PDU session established by a UE over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.1"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase sessionGetsItsChildSaCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], deed := "initiates at least one IPsec child SA for the PDU session", done := true }
  broken := { roles := ["TNGF"], deed := "initiates at least one IPsec child SA for the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionGetsItsChildSa.watch : Watch sessionGetsItsChildSa where read := onOccasion "has a PDU session established by a UE over trusted non-3GPP access" sessionGetsItsChildSaCases

def sessionMayHaveSeveralSasCases : List SecurityCase :=
  [{ who := ["TNGF"], deeds := ["establishes several IPsec child SAs for the PDU session"] }]

/-- There may be several for one session. -/
abbrev sessionMayHaveSeveralSas : Rule (SecurityStep "has a PDU session established by a UE over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .may
  actors := ["TNGF"]
  applies x := x.inCase sessionMayHaveSeveralSasCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], deed := "establishes several IPsec child SAs for the PDU session", done := true }
  broken := { roles := ["TNGF"], deed := "establishes several IPsec child SAs for the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMayHaveSeveralSas.watch : Watch sessionMayHaveSeveralSas where read := onOccasion "has a PDU session established by a UE over trusted non-3GPP access" sessionMayHaveSeveralSasCases

def sessionFollowsTheProcedureCases : List SecurityCase :=
  [{ who := ["UE", "AMF", "TNGF"], deeds := ["follows the procedure of 23.502 4.12a.5"] }]

/-- The establishment is done exactly as 23.502 4.12a.5 says. -/
abbrev sessionFollowsTheProcedure : Rule (SecurityStep "establishes a PDU session over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF", "TNGF"]
  applies x := x.inCase sessionFollowsTheProcedureCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "follows the procedure of 23.502 4.12a.5", done := true }
  broken := { roles := ["UE"], deed := "follows the procedure of 23.502 4.12a.5", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionFollowsTheProcedure.watch : Watch sessionFollowsTheProcedure where read := onOccasion "establishes a PDU session over trusted non-3GPP access" sessionFollowsTheProcedureCases

def userDataGoesInTheChildSaCases : List SecurityCase :=
  [{ who := ["UE", "TNGF"], deeds := ["transports the data inside the established IPsec child SA"] }]

/-- User data of the session goes between the UE and the TNGF inside the child SA. -/
abbrev userDataGoesInTheChildSa : Rule (SecurityStep "sends user data of a PDU session over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.1"⟩, ⟨"33.501", "7A.2.1.1"⟩]
  strength := .must
  actors := ["UE", "TNGF"]
  applies x := x.inCase userDataGoesInTheChildSaCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "transports the data inside the established IPsec child SA", done := true }
  broken := { roles := ["UE"], deed := "transports the data inside the established IPsec child SA", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userDataGoesInTheChildSa.watch : Watch userDataGoesInTheChildSa where read := onOccasion "sends user data of a PDU session over trusted non-3GPP access" userDataGoesInTheChildSaCases

/-! ## Keys under KTNGF (33.501 7A.2.3) -/

def eachPurposeHasItsKeyCases : List SecurityCase :=
  [{ who := ["UE", "TNGF"], so := ["it is for the IPsec SAs"], deeds := ["uses KTIPSec"] },
   { who := ["UE", "TNGF", "TNAP"], so := ["it is for the security of the access"], deeds := ["uses KTNAP"] },
   { who := ["UE", "TNGF", "R0KH"], so := ["it is the root key for FT"], deeds := ["uses KFT"] }]

/-- KTNGF serves three purposes through three keys derived from it: KTIPSec for the IPsec SAs, KTNAP for the security of the access, and KFT as root key of FT. -/
abbrev eachPurposeHasItsKey : Rule (SecurityStep "uses a key of trusted non-3GPP access derived from KTNGF") where
  sources := [⟨"33.501", "7A.2.3"⟩]
  strength := .must
  actors := ["UE", "TNGF", "TNAP", "R0KH"]
  applies x := x.inCase eachPurposeHasItsKeyCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it is for the IPsec SAs", true)], deed := "uses KTIPSec", done := true }
  broken := { roles := ["UE"], facts := [("it is for the IPsec SAs", true)], deed := "uses KTIPSec", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachPurposeHasItsKey.watch : Watch eachPurposeHasItsKey where read := onOccasion "uses a key of trusted non-3GPP access derived from KTNGF" eachPurposeHasItsKeyCases

def purposesDoNotShareAKeyCases : List SecurityCase :=
  [{ who := ["UE", "TNGF", "TNAP", "R0KH"], no := ["it is for the IPsec SAs"], deeds := ["uses KTIPSec"] },
   { who := ["UE", "TNGF", "TNAP", "R0KH"], no := ["it is for the security of the access"], deeds := ["uses KTNAP"] },
   { who := ["UE", "TNGF", "TNAP", "R0KH"], no := ["it is the root key for FT"], deeds := ["uses KFT"] }]

/-- The keys are kept apart: what belongs to one purpose does not serve another. -/
abbrev purposesDoNotShareAKey : Rule (SecurityStep "uses a key of trusted non-3GPP access derived from KTNGF") where
  sources := [⟨"33.501", "7A.2.3"⟩]
  strength := .must
  actors := ["UE", "TNGF", "TNAP", "R0KH"]
  applies x := x.inCase purposesDoNotShareAKeyCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it is for the IPsec SAs", false)], deed := "uses KTIPSec", done := false }
  broken := { roles := ["UE"], facts := [("it is for the IPsec SAs", false)], deed := "uses KTIPSec", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def purposesDoNotShareAKey.watch : Watch purposesDoNotShareAKey where read := onOccasion "uses a key of trusted non-3GPP access derived from KTNGF" purposesDoNotShareAKeyCases

/-! ## From one access point to another of the same TNGF or TWIF (33.501 7A.2.1.2, 7A.2.4.2) -/

def ftIsAdvertisedCases : List SecurityCase :=
  [{ who := ["TNAP"], so := ["the TNAP supports FT", "the TNGF or TWIF supports FT"], deeds := ["advertises the FT capability"] }]

/-- The access point advertises the FT capability, as IEEE 802.11 has it, if it supports FT and its TNGF or TWIF does too. -/
abbrev ftIsAdvertised : Rule (SecurityStep "serves as access point a device that associates with a trusted network") where
  sources := [⟨"33.501", "7A.2.1.2"⟩, ⟨"33.501", "7A.2.4.2"⟩]
  strength := .must
  actors := ["TNAP"]
  applies x := x.inCase ftIsAdvertisedCases
  demands x := x.done = true
  respected := { roles := ["TNAP"], facts := [("the TNAP supports FT", true), ("the TNGF or TWIF supports FT", true)], deed := "advertises the FT capability", done := true }
  broken := { roles := ["TNAP"], facts := [("the TNAP supports FT", true), ("the TNGF or TWIF supports FT", true)], deed := "advertises the FT capability", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ftIsAdvertised.watch : Watch ftIsAdvertised where read := onOccasion "serves as access point a device that associates with a trusted network" ftIsAdvertisedCases

def ftIsNotAdvertisedWithoutSupportCases : List SecurityCase :=
  [{ who := ["TNAP"], no := ["the TNAP supports FT"], deeds := ["advertises the FT capability"] },
   { who := ["TNAP"], no := ["the TNGF or TWIF supports FT"], deeds := ["advertises the FT capability"] }]

/-- It does not if one of the two lacks FT. -/
abbrev ftIsNotAdvertisedWithoutSupport : Rule (SecurityStep "serves as access point a device that associates with a trusted network") where
  sources := [⟨"33.501", "7A.2.1.2"⟩, ⟨"33.501", "7A.2.4.2"⟩]
  strength := .must
  actors := ["TNAP"]
  applies x := x.inCase ftIsNotAdvertisedWithoutSupportCases
  demands x := x.done = false
  respected := { roles := ["TNAP"], facts := [("the TNAP supports FT", false)], deed := "advertises the FT capability", done := false }
  broken := { roles := ["TNAP"], facts := [("the TNAP supports FT", false)], deed := "advertises the FT capability", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ftIsNotAdvertisedWithoutSupport.watch : Watch ftIsNotAdvertisedWithoutSupport where read := onOccasion "serves as access point a device that associates with a trusted network" ftIsNotAdvertisedWithoutSupportCases

def mobikeIsIndicatedCases : List SecurityCase :=
  [{ who := ["UE"], so := ["it supports MOBIKE"], deeds := ["indicates MOBIKE"] }]

/-- A UE that supports MOBIKE says so during IKE. -/
abbrev mobikeIsIndicated : Rule (SecurityStep "runs IKE with a TNGF over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mobikeIsIndicatedCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("it supports MOBIKE", true)], deed := "indicates MOBIKE", done := true }
  broken := { roles := ["UE"], facts := [("it supports MOBIKE", true)], deed := "indicates MOBIKE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobikeIsIndicated.watch : Watch mobikeIsIndicated where read := onOccasion "runs IKE with a TNGF over trusted non-3GPP access" mobikeIsIndicatedCases

def mobikeIsNotIndicatedWithoutSupportCases : List SecurityCase :=
  [{ who := ["UE"], no := ["it supports MOBIKE"], deeds := ["indicates MOBIKE"] }]

/-- A UE without MOBIKE does not. -/
abbrev mobikeIsNotIndicatedWithoutSupport : Rule (SecurityStep "runs IKE with a TNGF over trusted non-3GPP access") where
  sources := [⟨"33.501", "7A.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mobikeIsNotIndicatedWithoutSupportCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("it supports MOBIKE", false)], deed := "indicates MOBIKE", done := false }
  broken := { roles := ["UE"], facts := [("it supports MOBIKE", false)], deed := "indicates MOBIKE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobikeIsNotIndicatedWithoutSupport.watch : Watch mobikeIsNotIndicatedWithoutSupport where read := onOccasion "runs IKE with a TNGF over trusted non-3GPP access" mobikeIsNotIndicatedWithoutSupportCases

def mobikeIsAcknowledgedCases : List SecurityCase :=
  [{ who := ["TNGF"], so := ["it supports MOBIKE"], deeds := ["acknowledges MOBIKE"] }]

/-- The TNGF acknowledges it if it supports MOBIKE too. -/
abbrev mobikeIsAcknowledged : Rule (SecurityStep "receives the MOBIKE indication of a UE") where
  sources := [⟨"33.501", "7A.2.1.2"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase mobikeIsAcknowledgedCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], facts := [("it supports MOBIKE", true)], deed := "acknowledges MOBIKE", done := true }
  broken := { roles := ["TNGF"], facts := [("it supports MOBIKE", true)], deed := "acknowledges MOBIKE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobikeIsAcknowledged.watch : Watch mobikeIsAcknowledged where read := onOccasion "receives the MOBIKE indication of a UE" mobikeIsAcknowledgedCases

def mobikeIsNotAcknowledgedWithoutSupportCases : List SecurityCase :=
  [{ who := ["TNGF"], no := ["it supports MOBIKE"], deeds := ["acknowledges MOBIKE"] }]

/-- It does not if it lacks MOBIKE. -/
abbrev mobikeIsNotAcknowledgedWithoutSupport : Rule (SecurityStep "receives the MOBIKE indication of a UE") where
  sources := [⟨"33.501", "7A.2.1.2"⟩]
  strength := .must
  actors := ["TNGF"]
  applies x := x.inCase mobikeIsNotAcknowledgedWithoutSupportCases
  demands x := x.done = false
  respected := { roles := ["TNGF"], facts := [("it supports MOBIKE", false)], deed := "acknowledges MOBIKE", done := false }
  broken := { roles := ["TNGF"], facts := [("it supports MOBIKE", false)], deed := "acknowledges MOBIKE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobikeIsNotAcknowledgedWithoutSupport.watch : Watch mobikeIsNotAcknowledgedWithoutSupport where read := onOccasion "receives the MOBIKE indication of a UE" mobikeIsNotAcknowledgedWithoutSupportCases

def networkDerivesKftCases : List SecurityCase :=
  [{ who := ["TNGF"], deeds := ["derives a fresh KFT from KTNGF as in A.22"] },
   { who := ["TWIF"], deeds := ["derives a fresh KFT from KTWIF as in A.22"] }]

/-- For an access point with FT, the TNGF derives a fresh KFT from KTNGF, and a TWIF from KTWIF, as annex A.22 says. -/
abbrev networkDerivesKft : Rule (SecurityStep "serves a device through an access point that supports FT") where
  sources := [⟨"33.501", "7A.2.1.2"⟩, ⟨"33.501", "7A.2.4.2"⟩]
  strength := .must
  actors := ["TNGF", "TWIF"]
  applies x := x.inCase networkDerivesKftCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], deed := "derives a fresh KFT from KTNGF as in A.22", done := true }
  broken := { roles := ["TNGF"], deed := "derives a fresh KFT from KTNGF as in A.22", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkDerivesKft.watch : Watch networkDerivesKft where read := onOccasion "serves a device through an access point that supports FT" networkDerivesKftCases

def kftGoesToItsHolderCases : List SecurityCase :=
  [{ who := ["TNGF", "TWIF"], so := ["it acts as the R0KH"], deeds := ["keeps KFT"] },
   { who := ["TNGF", "TWIF"], no := ["it acts as the R0KH"], deeds := ["sends KFT to the R0KH"] }]

/-- It keeps KFT if it is itself the R0KH, and sends it to the R0KH if not. -/
abbrev kftGoesToItsHolder : Rule (SecurityStep "serves a device through an access point that supports FT") where
  sources := [⟨"33.501", "7A.2.1.2"⟩, ⟨"33.501", "7A.2.4.2"⟩]
  strength := .must
  actors := ["TNGF", "TWIF"]
  applies x := x.inCase kftGoesToItsHolderCases
  demands x := x.done = true
  respected := { roles := ["TNGF"], facts := [("it acts as the R0KH", true)], deed := "keeps KFT", done := true }
  broken := { roles := ["TNGF"], facts := [("it acts as the R0KH", true)], deed := "keeps KFT", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kftGoesToItsHolder.watch : Watch kftGoesToItsHolder where read := onOccasion "serves a device through an access point that supports FT" kftGoesToItsHolderCases

def deviceDerivesKftCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the TNAN supports FT"], deeds := ["enables the re-authentication based on the FT procedure", "derives KFT from KTNGF as in A.22"] },
   { who := ["N5CW device"], so := ["the trusted network supports FT"], deeds := ["enables the re-authentication based on the FT procedure", "derives KFT from KTWIF as in A.22"] }]

/-- If the network supports FT too, the device decides to enable the re-authentication by FT and derives KFT in the same way. -/
abbrev deviceDerivesKft : Rule (SecurityStep "connects to a trusted network as a device that supports FT") where
  sources := [⟨"33.501", "7A.2.1.2"⟩, ⟨"33.501", "7A.2.4.2"⟩]
  strength := .must
  actors := ["UE", "N5CW device"]
  applies x := x.inCase deviceDerivesKftCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the TNAN supports FT", true)], deed := "enables the re-authentication based on the FT procedure", done := true }
  broken := { roles := ["UE"], facts := [("the TNAN supports FT", true)], deed := "enables the re-authentication based on the FT procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceDerivesKft.watch : Watch deviceDerivesKft where read := onOccasion "connects to a trusted network as a device that supports FT" deviceDerivesKftCases

def kftIsTheMasterPmkCases : List SecurityCase :=
  [{ who := ["UE", "N5CW device", "R0KH"], deeds := ["uses KFT as the Master PMK"] }]

/-- The device and the R0KH take KFT as the master PMK from which IEEE 802.11 builds the keys of FT. -/
abbrev kftIsTheMasterPmk : Rule (SecurityStep "builds the FT key hierarchy") where
  sources := [⟨"33.501", "7A.2.1.2"⟩, ⟨"33.501", "7A.2.4.2"⟩]
  strength := .must
  actors := ["UE", "N5CW device", "R0KH"]
  applies x := x.inCase kftIsTheMasterPmkCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "uses KFT as the Master PMK", done := true }
  broken := { roles := ["UE"], deed := "uses KFT as the Master PMK", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kftIsTheMasterPmk.watch : Watch kftIsTheMasterPmk where read := onOccasion "builds the FT key hierarchy" kftIsTheMasterPmkCases

def deviceSwitchesByFtCases : List SecurityCase :=
  [{ who := ["UE", "N5CW device"], deeds := ["performs the FT procedure of IEEE 802.11"] }]

/-- The move itself is done by the FT procedure of IEEE 802.11. -/
abbrev deviceSwitchesByFt : Rule (SecurityStep "moves to another access point of the same mobility domain and the same TNGF or TWIF, with FT enabled") where
  sources := [⟨"33.501", "7A.2.1.2"⟩, ⟨"33.501", "7A.2.4.2"⟩]
  strength := .must
  actors := ["UE", "N5CW device"]
  applies x := x.inCase deviceSwitchesByFtCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "performs the FT procedure of IEEE 802.11", done := true }
  broken := { roles := ["UE"], deed := "performs the FT procedure of IEEE 802.11", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceSwitchesByFt.watch : Watch deviceSwitchesByFt where read := onOccasion "moves to another access point of the same mobility domain and the same TNGF or TWIF, with FT enabled" deviceSwitchesByFtCases

def newAccessPointGetsItsKeyCases : List SecurityCase :=
  [{ who := ["R0KH"], deeds := ["derives PMK-R1 from PMK-R0", "provides PMK-R1 to the new TNAP"] }]

/-- The R0KH derives PMK-R1 from PMK-R0 and provides it to the new access point during this procedure. -/
abbrev newAccessPointGetsItsKey : Rule (SecurityStep "serves as R0KH a device that moves to another access point") where
  sources := [⟨"33.501", "7A.2.1.2"⟩, ⟨"33.501", "7A.2.4.2"⟩]
  strength := .must
  actors := ["R0KH"]
  applies x := x.inCase newAccessPointGetsItsKeyCases
  demands x := x.done = true
  respected := { roles := ["R0KH"], deed := "derives PMK-R1 from PMK-R0", done := true }
  broken := { roles := ["R0KH"], deed := "derives PMK-R1 from PMK-R0", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAccessPointGetsItsKey.watch : Watch newAccessPointGetsItsKey where read := onOccasion "serves as R0KH a device that moves to another access point" newAccessPointGetsItsKeyCases

def ipsecMayBeRestoredCases : List SecurityCase :=
  [{ who := ["UE"], so := ["MOBIKE is supported"], deeds := ["requests by RFC 4555 that the IPsec connectivity be restored"] }]

/-- After the move, a UE may ask by MOBIKE that the IPsec connection and its SAs be restored, if MOBIKE is supported. -/
abbrev ipsecMayBeRestored : Rule (SecurityStep "has completed its move to another TNAP of the same TNGF") where
  sources := [⟨"33.501", "7A.2.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase ipsecMayBeRestoredCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("MOBIKE is supported", true)], deed := "requests by RFC 4555 that the IPsec connectivity be restored", done := true }
  broken := { roles := ["UE"], facts := [("MOBIKE is supported", true)], deed := "requests by RFC 4555 that the IPsec connectivity be restored", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipsecMayBeRestored.watch : Watch ipsecMayBeRestored where read := onOccasion "has completed its move to another TNAP of the same TNGF" ipsecMayBeRestoredCases

def ipsecIsNotRestoredWithoutMobikeCases : List SecurityCase :=
  [{ who := ["UE"], no := ["MOBIKE is supported"], deeds := ["requests by RFC 4555 that the IPsec connectivity be restored"] }]

/-- There is no such request without MOBIKE. -/
abbrev ipsecIsNotRestoredWithoutMobike : Rule (SecurityStep "has completed its move to another TNAP of the same TNGF") where
  sources := [⟨"33.501", "7A.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ipsecIsNotRestoredWithoutMobikeCases
  demands x := x.done = false
  respected := { roles := ["UE"], facts := [("MOBIKE is supported", false)], deed := "requests by RFC 4555 that the IPsec connectivity be restored", done := false }
  broken := { roles := ["UE"], facts := [("MOBIKE is supported", false)], deed := "requests by RFC 4555 that the IPsec connectivity be restored", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipsecIsNotRestoredWithoutMobike.watch : Watch ipsecIsNotRestoredWithoutMobike where read := onOccasion "has completed its move to another TNAP of the same TNGF" ipsecIsNotRestoredWithoutMobikeCases

end FiveG.Security
