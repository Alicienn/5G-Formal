import FiveG.Security.Events

/-! How a UE and its networks settle whether a non-3GPP access network is used as trusted (33.501 7.1, 7.1a).
Whether a network counts as trusted is a choice of the home operator, for which 7.1 and 7A.1 give reasons: only what a node does with this choice is a rule. -/
namespace FiveG.Security

/-! ## Trust in the access network (33.501 7.1, 7.1a) -/

def udmDecidesTheTrustWhenRoamingCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["decides whether the access network is used as trusted or untrusted", "bases the decision on the identities of the access network and of the visited network"] }]

/-- For a UE that roams, the last word on the trust in its non-3GPP access network is with the UDM at home, which looks at the identities of that network and of the visited one. -/
abbrev udmDecidesTheTrustWhenRoaming : Rule (SecurityStep "has a UE that roams and uses a non-3GPP access network, as the home network") where
  sources := [⟨"33.501", "7.1"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.inCase udmDecidesTheTrustWhenRoamingCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "decides whether the access network is used as trusted or untrusted", done := true }
  broken := { roles := ["UDM"], deed := "decides whether the access network is used as trusted or untrusted", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmDecidesTheTrustWhenRoaming.watch : Watch udmDecidesTheTrustWhenRoaming where read := onOccasion "has a UE that roams and uses a non-3GPP access network, as the home network" udmDecidesTheTrustWhenRoamingCases

def udmMayWeighTheVisitedPolicyCases : List SecurityCase :=
  [{ who := ["UDM"], deeds := ["takes the policy and capability of the visited network into account", "takes the roaming agreement into account"] }]

/-- In this decision, what the AMF returned of the policy and capability of the visited network may count, and so may the roaming agreement. -/
abbrev udmMayWeighTheVisitedPolicy : Rule (SecurityStep "has a UE that roams and uses a non-3GPP access network, as the home network") where
  sources := [⟨"33.501", "7.1"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.inCase udmMayWeighTheVisitedPolicyCases
  demands x := x.done = true
  respected := { roles := ["UDM"], deed := "takes the policy and capability of the visited network into account", done := true }
  broken := { roles := ["UDM"], deed := "takes the policy and capability of the visited network into account", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayWeighTheVisitedPolicy.watch : Watch udmMayWeighTheVisitedPolicy where read := onOccasion "has a UE that roams and uses a non-3GPP access network, as the home network" udmMayWeighTheVisitedPolicyCases

def visitedNetworkFollowsTheUdmCases : List SecurityCase :=
  [{ who := ["AMF"], deeds := ["uses the access network with another trust than the UDM decided"] }]

/-- The visited network does not treat the access network otherwise than the UDM at home decided. -/
abbrev visitedNetworkFollowsTheUdm : Rule (SecurityStep "serves a UE that roams and uses a non-3GPP access network, after the decision of its UDM") where
  sources := [⟨"33.501", "7.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase visitedNetworkFollowsTheUdmCases
  demands x := x.done = false
  respected := { roles := ["AMF"], deed := "uses the access network with another trust than the UDM decided", done := false }
  broken := { roles := ["AMF"], deed := "uses the access network with another trust than the UDM decided", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedNetworkFollowsTheUdm.watch : Watch visitedNetworkFollowsTheUdm where read := onOccasion "serves a UE that roams and uses a non-3GPP access network, after the decision of its UDM" visitedNetworkFollowsTheUdmCases

def oneTrustForAllDataNetworksCases : List SecurityCase :=
  [{ who := ["UE", "AMF"], deeds := ["reaches one data network over the access network as trusted and another over it as untrusted"] }]

/-- From one access network, all the data networks are reached with the same trust: never one of them as over a trusted network and another as over an untrusted one. -/
abbrev oneTrustForAllDataNetworks : Rule (SecurityStep "connects to several data networks from one non-3GPP access network") where
  sources := [⟨"33.501", "7.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase oneTrustForAllDataNetworksCases
  demands x := x.done = false
  respected := { roles := ["UE"], deed := "reaches one data network over the access network as trusted and another over it as untrusted", done := false }
  broken := { roles := ["UE"], deed := "reaches one data network over the access network as trusted and another over it as untrusted", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneTrustForAllDataNetworks.watch : Watch oneTrustForAllDataNetworks where read := onOccasion "connects to several data networks from one non-3GPP access network" oneTrustForAllDataNetworksCases

def trustedNetworksMayBeConfiguredCases : List SecurityCase :=
  [{ who := ["UE"], deeds := ["has a list of trusted non-3GPP access networks configured beforehand"] }]

/-- The networks that are trusted may be written in the UE beforehand. -/
abbrev trustedNetworksMayBeConfigured : Rule (SecurityStep "holds its configuration of trusted non-3GPP access networks") where
  sources := [⟨"33.501", "7.1a"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase trustedNetworksMayBeConfiguredCases
  demands x := x.done = true
  respected := { roles := ["UE"], deed := "has a list of trusted non-3GPP access networks configured beforehand", done := true }
  broken := { roles := ["UE"], deed := "has a list of trusted non-3GPP access networks configured beforehand", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trustedNetworksMayBeConfigured.watch : Watch trustedNetworksMayBeConfigured where read := onOccasion "holds its configuration of trusted non-3GPP access networks" trustedNetworksMayBeConfiguredCases

def usimMayListTrustedNetworksCases : List SecurityCase :=
  [{ who := ["USIM"], so := ["it supports the service for non-3GPP access networks"], deeds := ["has a list of trusted non-3GPP access networks from the home operator"] }]

/-- A USIM with the service for non-3GPP access networks may have a list of trusted ones from the home operator. -/
abbrev usimMayListTrustedNetworks : Rule (SecurityStep "holds its configuration of trusted non-3GPP access networks") where
  sources := [⟨"33.501", "7.1a"⟩]
  strength := .may
  actors := ["USIM"]
  applies x := x.inCase usimMayListTrustedNetworksCases
  demands x := x.done = true
  respected := { roles := ["USIM"], facts := [("it supports the service for non-3GPP access networks", true)], deed := "has a list of trusted non-3GPP access networks from the home operator", done := true }
  broken := { roles := ["USIM"], facts := [("it supports the service for non-3GPP access networks", true)], deed := "has a list of trusted non-3GPP access networks from the home operator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimMayListTrustedNetworks.watch : Watch usimMayListTrustedNetworks where read := onOccasion "holds its configuration of trusted non-3GPP access networks" usimMayListTrustedNetworksCases

def usimWithoutTheServiceHasNoListCases : List SecurityCase :=
  [{ who := ["USIM"], no := ["it supports the service for non-3GPP access networks"], deeds := ["has a list of trusted non-3GPP access networks from the home operator"] }]

/-- Without this service, the USIM has no such list. -/
abbrev usimWithoutTheServiceHasNoList : Rule (SecurityStep "holds its configuration of trusted non-3GPP access networks") where
  sources := [⟨"33.501", "7.1a"⟩]
  strength := .must
  actors := ["USIM"]
  applies x := x.inCase usimWithoutTheServiceHasNoListCases
  demands x := x.done = false
  respected := { roles := ["USIM"], facts := [("it supports the service for non-3GPP access networks", false)], deed := "has a list of trusted non-3GPP access networks from the home operator", done := false }
  broken := { roles := ["USIM"], facts := [("it supports the service for non-3GPP access networks", false)], deed := "has a list of trusted non-3GPP access networks from the home operator", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimWithoutTheServiceHasNoList.watch : Watch usimWithoutTheServiceHasNoList where read := onOccasion "holds its configuration of trusted non-3GPP access networks" usimWithoutTheServiceHasNoListCases

def usimListGoesFirstCases : List SecurityCase :=
  [{ who := ["UE"], so := ["the USIM has a list of trusted networks", "the ME has a list of trusted networks"], deeds := ["follows the list of the USIM before that of the ME"] }]

/-- When both the USIM and the ME have such a list, the one of the USIM wins. -/
abbrev usimListGoesFirst : Rule (SecurityStep "determines the trust in a non-3GPP access network from what is configured") where
  sources := [⟨"33.501", "7.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usimListGoesFirstCases
  demands x := x.done = true
  respected := { roles := ["UE"], facts := [("the USIM has a list of trusted networks", true), ("the ME has a list of trusted networks", true)], deed := "follows the list of the USIM before that of the ME", done := true }
  broken := { roles := ["UE"], facts := [("the USIM has a list of trusted networks", true), ("the ME has a list of trusted networks", true)], deed := "follows the list of the USIM before that of the ME", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimListGoesFirst.watch : Watch usimListGoesFirst where read := onOccasion "determines the trust in a non-3GPP access network from what is configured" usimListGoesFirstCases

end FiveG.Security
