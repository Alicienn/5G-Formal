import FiveG.Security.Pairs

/-! Network automation: vertical federated learning (VFL) between NWDAFs and AFs (33.501 X.12). A rule holds in each case of its table `…Cases`. The VFL capability of a member is, for each Analytics ID, whether it can be server or client, and its interoperability indicators. An external AF, outside the domain of the operator, speaks by way of the NEF -/
namespace FiveG.Security

/-! ## Registration and discovery (33.501 X.12.2.1, X.12.2.2) -/

def vflMembersRegisterCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["an external AF takes part"], deeds := ["updates its NF profile with the VFL capability type of the AF per Analytics ID", "updates its NF profile with the VFL interoperability indicators of the AF per Analytics ID", "updates its NF profile with the AF ID"] },
   { who := ["NWDAF"], deeds := ["registers its NF profile as 23.288 says"] },
   { who := ["AF"], so := ["it is an internal AF"], deeds := ["registers its NF profile as 23.288 says"] }]

/-- For an external AF, the NEF updates its own NF profile with the VFL capability of this AF for each Analytics ID: its capability type, its interoperability indicators, and the ID of the AF. An NWDAF or an internal AF, as server or as client, registers its own NF profile as 23.288 says. -/
abbrev vflMembersRegister : Rule (SecurityStep "registers with the NRF for vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NEF", "NWDAF", "AF"]
  applies x := x.inCase vflMembersRegisterCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("an external AF takes part", true)], deed := "updates its NF profile with the VFL capability type of the AF per Analytics ID", done := true }
  broken := { roles := ["NEF"], facts := [("an external AF takes part", true)], deed := "updates its NF profile with the VFL capability type of the AF per Analytics ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflMembersRegister.watch : Watch vflMembersRegister where read := onOccasion "registers with the NRF for vertical federated learning" vflMembersRegisterCases

def vflServerDiscoversCases : List SecurityCase :=
  [{ who := ["NWDAF"], deeds := ["sends the NRF an NFDiscovery request", "gives the VFL capability type of a client", "gives the Analytics ID", "gives the VFL interoperability indicator per Analytics ID"] },
   { who := ["AF"], so := ["it is an internal AF"], deeds := ["sends the NRF an NFDiscovery request", "gives the VFL capability type of a client", "gives the Analytics ID", "gives the VFL interoperability indicator per Analytics ID"] },
   { who := ["AF"], so := ["it is an external AF"], deeds := ["sends the NEF a Nnef_NFDiscovery request", "gives the VFL capability type of a client", "gives the Analytics ID", "gives the VFL interoperability indicator per Analytics ID"] }]

/-- An NWDAF or internal AF that acts as server discovers its clients with the NRF, and gives the capability type of a client, the Analytics IDs and the interoperability indicator for each. An external AF gives the same to the NEF, in Nnef_NFDiscovery. -/
abbrev vflServerDiscovers : Rule (SecurityStep "looks for the clients of a vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NWDAF", "AF"]
  applies x := x.inCase vflServerDiscoversCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], deed := "sends the NRF an NFDiscovery request", done := true }
  broken := { roles := ["NWDAF"], deed := "sends the NRF an NFDiscovery request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflServerDiscovers.watch : Watch vflServerDiscovers where read := onOccasion "looks for the clients of a vertical federated learning" vflServerDiscoversCases

def afServerTakesNoAfCases : List SecurityCase :=
  [{ who := ["AF"], deeds := ["takes an AF as client"] }]

/-- When an AF is the server, only NWDAFs are clients: it discovers and takes no AF as client. -/
abbrev afServerTakesNoAf : Rule (SecurityStep "looks for the clients of a vertical federated learning") where
  sources := [⟨"33.501", "X.12.1"⟩, ⟨"33.501", "X.12.2.1"⟩]
  strength := .must
  actors := ["AF"]
  applies x := x.inCase afServerTakesNoAfCases
  demands x := x.done = false
  respected := { roles := ["AF"], deed := "takes an AF as client", done := false }
  broken := { roles := ["AF"], deed := "takes an AF as client", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afServerTakesNoAf.watch : Watch afServerTakesNoAf where read := onOccasion "looks for the clients of a vertical federated learning" afServerTakesNoAfCases

def nefChecksTheDiscoveryCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["checks by its configured policies whether the AF is entitled to the discovery"] },
   { who := ["NEF"], so := ["the configured policies entitle the AF to this discovery"], deeds := ["discovers the NWDAF with the NRF by Nnrf_NFDiscovery_Request"] }]

/-- The NEF checks by its configured policies whether the AF is entitled to discover the service of a client, as clause 12 says. It discovers the NWDAF that is client with the NRF, by Nnrf_NFDiscovery_Request. -/
abbrev nefChecksTheDiscovery : Rule (SecurityStep "receives a discovery request of an external AF for clients of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefChecksTheDiscoveryCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "checks by its configured policies whether the AF is entitled to the discovery", done := true }
  broken := { roles := ["NEF"], deed := "checks by its configured policies whether the AF is entitled to the discovery", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefChecksTheDiscovery.watch : Watch nefChecksTheDiscovery where read := onOccasion "receives a discovery request of an external AF for clients of vertical federated learning" nefChecksTheDiscoveryCases

def nefDiscoversNothingForOthersCases : List SecurityCase :=
  [{ who := ["NEF"], no := ["the configured policies entitle the AF to this discovery"], deeds := ["discovers the NWDAF with the NRF by Nnrf_NFDiscovery_Request"] }]

/-- It discovers none for an AF that is not entitled. -/
abbrev nefDiscoversNothingForOthers : Rule (SecurityStep "receives a discovery request of an external AF for clients of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefDiscoversNothingForOthersCases
  demands x := x.done = false
  respected := { roles := ["NEF"], facts := [("the configured policies entitle the AF to this discovery", false)], deed := "discovers the NWDAF with the NRF by Nnrf_NFDiscovery_Request", done := false }
  broken := { roles := ["NEF"], facts := [("the configured policies entitle the AF to this discovery", false)], deed := "discovers the NWDAF with the NRF by Nnrf_NFDiscovery_Request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefDiscoversNothingForOthers.watch : Watch nefDiscoversNothingForOthers where read := onOccasion "receives a discovery request of an external AF for clients of vertical federated learning" nefDiscoversNothingForOthersCases

/-! ## The access token (33.501 X.12.2.1, X.12.2.2) -/

def vflTokenIsRequestedCases : List SecurityCase :=
  [{ who := ["NWDAF"], deeds := ["sends the NRF a Nnrf_AccessToken_Get request as 13.4.1 says", "includes the Analytics ID in the token request"] },
   { who := ["AF"], so := ["it is an internal AF"], deeds := ["sends the NRF a Nnrf_AccessToken_Get request as 13.4.1 says", "includes the Analytics ID in the token request"] },
   { who := ["NWDAF"], so := ["the client is an external AF"], deeds := ["includes the AF ID in the token request"] },
   { who := ["NEF"], so := ["an external AF is the server"], deeds := ["sends the NRF a Nnrf_AccessToken_Get request as 13.4.1 says", "includes the Analytics ID in the token request", "includes the AF ID in the token request"] }]

/-- The server, or the NEF on behalf of an external AF that is the server, asks the NRF for a token with Nnrf_AccessToken_Get, as 13.4.1 says. The request also has the Analytics ID, and the AF ID when an external AF takes part: as the client of an NWDAF, or as the server behind the NEF. -/
abbrev vflTokenIsRequested : Rule (SecurityStep "needs an access token for a service of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NWDAF", "AF", "NEF"]
  applies x := x.inCase vflTokenIsRequestedCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], deed := "sends the NRF a Nnrf_AccessToken_Get request as 13.4.1 says", done := true }
  broken := { roles := ["NWDAF"], deed := "sends the NRF a Nnrf_AccessToken_Get request as 13.4.1 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflTokenIsRequested.watch : Watch vflTokenIsRequested where read := onOccasion "needs an access token for a service of vertical federated learning" vflTokenIsRequestedCases

def vflTokenRequestMayHaveTheIndicatorCases : List SecurityCase :=
  [{ who := ["NWDAF"], deeds := ["includes the VFL interoperability indicator in the token request"] },
   { who := ["AF"], so := ["it is an internal AF"], deeds := ["includes the VFL interoperability indicator in the token request"] },
   { who := ["NEF"], so := ["an external AF is the server"], deeds := ["includes the VFL interoperability indicator in the token request"] }]

/-- The request may have the VFL interoperability indicator for the Analytics ID. -/
abbrev vflTokenRequestMayHaveTheIndicator : Rule (SecurityStep "needs an access token for a service of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .may
  actors := ["NWDAF", "AF", "NEF"]
  applies x := x.inCase vflTokenRequestMayHaveTheIndicatorCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], deed := "includes the VFL interoperability indicator in the token request", done := true }
  broken := { roles := ["NWDAF"], deed := "includes the VFL interoperability indicator in the token request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflTokenRequestMayHaveTheIndicator.watch : Watch vflTokenRequestMayHaveTheIndicator where read := onOccasion "needs an access token for a service of vertical federated learning" vflTokenRequestMayHaveTheIndicatorCases

def nrfAuthorizesTheVflServerCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["checks as 13.4.1 says that the requester may access the client for the VFL service"] },
   { who := ["NRF"], so := ["the requester is authorized"], deeds := ["issues the access token as 13.4.1 says", "sends the access token to the requester"] },
   { who := ["NRF"], no := ["the requester is authorized"], deeds := ["rejects the request as 13.4.1 says"] }]

/-- The NRF checks as 13.4.1 says whether the one that asks, the server or the NEF on behalf of the AF that is the server, may use the VFL service of the client. If so it issues the token and sends it; if not it rejects the request. -/
abbrev nrfAuthorizesTheVflServer : Rule (SecurityStep "receives a token request for a service of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfAuthorizesTheVflServerCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "checks as 13.4.1 says that the requester may access the client for the VFL service", done := true }
  broken := { roles := ["NRF"], deed := "checks as 13.4.1 says that the requester may access the client for the VFL service", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfAuthorizesTheVflServer.watch : Watch nrfAuthorizesTheVflServer where read := onOccasion "receives a token request for a service of vertical federated learning" nrfAuthorizesTheVflServerCases

def nrfIssuesNoOtherVflTokenCases : List SecurityCase :=
  [{ who := ["NRF"], no := ["the requester is authorized"], deeds := ["issues the access token as 13.4.1 says", "sends the access token to the requester"] }]

/-- It issues no token for one that is not authorized. -/
abbrev nrfIssuesNoOtherVflToken : Rule (SecurityStep "receives a token request for a service of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfIssuesNoOtherVflTokenCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the requester is authorized", false)], deed := "issues the access token as 13.4.1 says", done := false }
  broken := { roles := ["NRF"], facts := [("the requester is authorized", false)], deed := "issues the access token as 13.4.1 says", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfIssuesNoOtherVflToken.watch : Watch nrfIssuesNoOtherVflToken where read := onOccasion "receives a token request for a service of vertical federated learning" nrfIssuesNoOtherVflTokenCases

def nrfMayUseTheIndicatorCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the token request has the VFL interoperability indicator"], deeds := ["verifies that the indicator is among those registered by the server and the client"] },
   { who := ["NRF"], so := ["the requester is authorized"], deeds := ["includes the VFL interoperability indicator in the claims of the token", "includes the Analytics ID in the claims of the token"] },
   { who := ["NRF"], so := ["the requester is authorized", "an external AF is the client or the server"], deeds := ["includes the AF ID in the claims of the token"] }]

/-- It may also verify that the interoperability indicator of the request is among those that the server and the client registered. The claims of the token may have the Analytics ID and the indicator for it, and the AF ID when an external AF takes part. -/
abbrev nrfMayUseTheIndicator : Rule (SecurityStep "receives a token request for a service of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.inCase nrfMayUseTheIndicatorCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the token request has the VFL interoperability indicator", true)], deed := "verifies that the indicator is among those registered by the server and the client", done := true }
  broken := { roles := ["NRF"], facts := [("the token request has the VFL interoperability indicator", true)], deed := "verifies that the indicator is among those registered by the server and the client", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfMayUseTheIndicator.watch : Watch nrfMayUseTheIndicator where read := onOccasion "receives a token request for a service of vertical federated learning" nrfMayUseTheIndicatorCases

/-! ## The service request and its verification (33.501 X.12.2.1, X.12.2.2) -/

def vflRequestHasItsTokenCases : List SecurityCase :=
  [{ who := ["NWDAF", "AF", "NEF"], deeds := ["includes the Analytics ID in the service request"] },
   { who := ["NWDAF"], deeds := ["includes the access token in the service request"] },
   { who := ["AF"], so := ["it is an internal AF"], deeds := ["includes the access token in the service request"] },
   { who := ["NWDAF"], so := ["the client is an external AF"], deeds := ["sends the service request to the NEF", "includes the AF ID in the service request"] },
   { who := ["AF"], so := ["it is an external AF"], deeds := ["sends the service request to the NEF"] },
   { who := ["NEF"], so := ["an external AF is the server"], deeds := ["sends the service request to the NWDAF that is the client", "includes the access token in the service request", "includes the AF ID in the service request"] }]

/-- The request for a VFL service, such as the training or the inference, has the Analytics ID and the token that the NRF gave. An NWDAF that is the server sends it to the NEF when the client is an external AF, with the AF ID too. An external AF that is the server sends its request to the NEF, which sends it to the NWDAF with the token. -/
abbrev vflRequestHasItsToken : Rule (SecurityStep "asks a client for a service of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NWDAF", "AF", "NEF"]
  applies x := x.inCase vflRequestHasItsTokenCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], deed := "includes the Analytics ID in the service request", done := true }
  broken := { roles := ["NWDAF"], deed := "includes the Analytics ID in the service request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflRequestHasItsToken.watch : Watch vflRequestHasItsToken where read := onOccasion "asks a client for a service of vertical federated learning" vflRequestHasItsTokenCases

def vflRequestMayHaveTheIndicatorCases : List SecurityCase :=
  [{ who := ["NWDAF", "AF", "NEF"], deeds := ["includes the VFL interoperability indicator in the service request"] }]

/-- The request may have the VFL interoperability indicator for the Analytics ID. -/
abbrev vflRequestMayHaveTheIndicator : Rule (SecurityStep "asks a client for a service of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .may
  actors := ["NWDAF", "AF", "NEF"]
  applies x := x.inCase vflRequestMayHaveTheIndicatorCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], deed := "includes the VFL interoperability indicator in the service request", done := true }
  broken := { roles := ["NWDAF"], deed := "includes the VFL interoperability indicator in the service request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflRequestMayHaveTheIndicator.watch : Watch vflRequestMayHaveTheIndicator where read := onOccasion "asks a client for a service of vertical federated learning" vflRequestMayHaveTheIndicatorCases

def vflServerMayAskCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["the client is an external AF"], deeds := ["sends the NEF the service request"] },
   { who := ["NWDAF"], no := ["the client is an external AF"], deeds := ["sends the client the service request"] },
   { who := ["AF"], so := ["it is an internal AF"], deeds := ["sends the client the service request"] }]

/-- With the token, an NWDAF or an internal AF that is the server may send the VFL service request: to the NEF for an external AF, otherwise to the client. -/
abbrev vflServerMayAsk : Rule (SecurityStep "has the access token for a client of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩]
  strength := .may
  actors := ["NWDAF", "AF"]
  applies x := x.inCase vflServerMayAskCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("the client is an external AF", true)], deed := "sends the NEF the service request", done := true }
  broken := { roles := ["NWDAF"], facts := [("the client is an external AF", true)], deed := "sends the NEF the service request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflServerMayAsk.watch : Watch vflServerMayAsk where read := onOccasion "has the access token for a client of vertical federated learning" vflServerMayAskCases

def nefVerifiesTheVflTokenCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the request is for an external AF"], deeds := ["verifies the access token of the NWDAF as 13.4.1 says", "checks that the Analytics ID of the token is that of the request"] },
   { who := ["NEF"], so := ["the request is for an external AF", "the token has the AF ID"], deeds := ["checks that the AF ID of the token is that of the request"] },
   { who := ["NEF"], so := ["the request is for an external AF", "the token has the VFL interoperability indicator"], deeds := ["checks that the VFL interoperability indicators of the token are those of the request"] }]

/-- For an external AF, the NEF verifies the token as 13.4.1 says, to see whether the NWDAF may have this AF for these analytics. The Analytics ID of the token has to be that of the request, and so has the AF ID, and the interoperability indicator, if the token has them. -/
abbrev nefVerifiesTheVflToken : Rule (SecurityStep "receives a service request of vertical federated learning with an access token") where
  sources := [⟨"33.501", "X.12.2.1"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefVerifiesTheVflTokenCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the request is for an external AF", true)], deed := "verifies the access token of the NWDAF as 13.4.1 says", done := true }
  broken := { roles := ["NEF"], facts := [("the request is for an external AF", true)], deed := "verifies the access token of the NWDAF as 13.4.1 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefVerifiesTheVflToken.watch : Watch nefVerifiesTheVflToken where read := onOccasion "receives a service request of vertical federated learning with an access token" nefVerifiesTheVflTokenCases

def vflClientVerifiesTheTokenCases : List SecurityCase :=
  [{ who := ["NWDAF", "AF"], so := ["an internal server sent the request"], deeds := ["verifies that the token has the Analytics ID of the request"] },
   { who := ["NWDAF", "AF"], so := ["an internal server sent the request", "the token has the VFL interoperability indicator"], deeds := ["verifies that the VFL interoperability indicator of the token is that of the request"] },
   { who := ["NWDAF"], so := ["the NEF sent the request"], deeds := ["verifies the access token as 13.4.1 says", "verifies that the token has the Analytics ID of the request", "verifies that the token has the AF ID of the request"] },
   { who := ["NWDAF"], so := ["the NEF sent the request", "the token has the VFL interoperability indicator"], deeds := ["verifies that the VFL interoperability indicator of the token is that of the request"] }]

/-- A client inside the network verifies that the token has the Analytics ID of the request, and that the interoperability indicator of the token, if it has one, is that of the request. For a request of the NEF, the NWDAF verifies the token as 13.4.1 says, and compares the Analytics ID, the AF ID and the indicators of the token with those of the request. -/
abbrev vflClientVerifiesTheToken : Rule (SecurityStep "receives a service request of vertical federated learning with an access token") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NWDAF", "AF"]
  applies x := x.inCase vflClientVerifiesTheTokenCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("an internal server sent the request", true)], deed := "verifies that the token has the Analytics ID of the request", done := true }
  broken := { roles := ["NWDAF"], facts := [("an internal server sent the request", true)], deed := "verifies that the token has the Analytics ID of the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflClientVerifiesTheToken.watch : Watch vflClientVerifiesTheToken where read := onOccasion "receives a service request of vertical federated learning with an access token" vflClientVerifiesTheTokenCases

def vflRequestPassesToTheAfCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the request is for an external AF", "the verification succeeds"], deeds := ["sends the service request to the external AF", "gives the external AF the Analytics ID", "gives the external AF the AF ID"] }]

/-- After its verification, the NEF sends the request to the external AF, with the Analytics ID and the AF ID. -/
abbrev vflRequestPassesToTheAf : Rule (SecurityStep "receives a service request of vertical federated learning with an access token") where
  sources := [⟨"33.501", "X.12.2.1"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase vflRequestPassesToTheAfCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the request is for an external AF", true), ("the verification succeeds", true)], deed := "sends the service request to the external AF", done := true }
  broken := { roles := ["NEF"], facts := [("the request is for an external AF", true), ("the verification succeeds", true)], deed := "sends the service request to the external AF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflRequestPassesToTheAf.watch : Watch vflRequestPassesToTheAf where read := onOccasion "receives a service request of vertical federated learning with an access token" vflRequestPassesToTheAfCases

def vflRequestMayPassTheIndicatorCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the request is for an external AF", "the verification succeeds"], deeds := ["gives the external AF the VFL interoperability indicator"] }]

/-- It may give the AF the interoperability indicator for the Analytics ID as well. -/
abbrev vflRequestMayPassTheIndicator : Rule (SecurityStep "receives a service request of vertical federated learning with an access token") where
  sources := [⟨"33.501", "X.12.2.1"⟩]
  strength := .may
  actors := ["NEF"]
  applies x := x.inCase vflRequestMayPassTheIndicatorCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the request is for an external AF", true), ("the verification succeeds", true)], deed := "gives the external AF the VFL interoperability indicator", done := true }
  broken := { roles := ["NEF"], facts := [("the request is for an external AF", true), ("the verification succeeds", true)], deed := "gives the external AF the VFL interoperability indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflRequestMayPassTheIndicator.watch : Watch vflRequestMayPassTheIndicator where read := onOccasion "receives a service request of vertical federated learning with an access token" vflRequestMayPassTheIndicatorCases

def vflClientAnswersCases : List SecurityCase :=
  [{ who := ["NWDAF", "AF"], so := ["an internal server sent the request", "the verification succeeds"], deeds := ["sends the service response to the server"] },
   { who := ["NWDAF"], so := ["the NEF sent the request", "the verification succeeds"], deeds := ["sends the service response to the NEF"] }]

/-- The client inside the network sends the VFL service response to the server, or to the NEF from which a request of an external AF came, once it has verified the token. -/
abbrev vflClientAnswers : Rule (SecurityStep "receives a service request of vertical federated learning with an access token") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NWDAF", "AF"]
  applies x := x.inCase vflClientAnswersCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("an internal server sent the request", true), ("the verification succeeds", true)], deed := "sends the service response to the server", done := true }
  broken := { roles := ["NWDAF"], facts := [("an internal server sent the request", true), ("the verification succeeds", true)], deed := "sends the service response to the server", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflClientAnswers.watch : Watch vflClientAnswers where read := onOccasion "receives a service request of vertical federated learning with an access token" vflClientAnswersCases

def vflServesNoOtherTokenCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the request is for an external AF"], no := ["the verification succeeds"], deeds := ["sends the service request to the external AF"] },
   { who := ["NWDAF"], so := ["the NEF sent the request"], no := ["the verification succeeds"], deeds := ["sends the service response to the NEF"] }]

/-- When the verification fails, the NEF does not pass the request to the external AF, and the NWDAF gives the NEF no response of success. -/
abbrev vflServesNoOtherToken : Rule (SecurityStep "receives a service request of vertical federated learning with an access token") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NEF", "NWDAF"]
  applies x := x.inCase vflServesNoOtherTokenCases
  demands x := x.done = false
  respected := { roles := ["NEF"], facts := [("the request is for an external AF", true), ("the verification succeeds", false)], deed := "sends the service request to the external AF", done := false }
  broken := { roles := ["NEF"], facts := [("the request is for an external AF", true), ("the verification succeeds", false)], deed := "sends the service request to the external AF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflServesNoOtherToken.watch : Watch vflServesNoOtherToken where read := onOccasion "receives a service request of vertical federated learning with an access token" vflServesNoOtherTokenCases

def externalAfAuthorizesTheRequestCases : List SecurityCase :=
  [{ who := ["AF"], so := ["it is an external AF"], deeds := ["authorizes the request by its local policy", "sends the service response to the NEF"] }]

/-- The external AF that is the client authorizes the request by its own policy and implementation, and sends the response, of success or of failure, to the NEF. -/
abbrev externalAfAuthorizesTheRequest : Rule (SecurityStep "receives a service request of vertical federated learning from the NEF") where
  sources := [⟨"33.501", "X.12.2.1"⟩]
  strength := .must
  actors := ["AF"]
  applies x := x.inCase externalAfAuthorizesTheRequestCases
  demands x := x.done = true
  respected := { roles := ["AF"], facts := [("it is an external AF", true)], deed := "authorizes the request by its local policy", done := true }
  broken := { roles := ["AF"], facts := [("it is an external AF", true)], deed := "authorizes the request by its local policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def externalAfAuthorizesTheRequest.watch : Watch externalAfAuthorizesTheRequest where read := onOccasion "receives a service request of vertical federated learning from the NEF" externalAfAuthorizesTheRequestCases

def nefForwardsTheVflResponseCases : List SecurityCase :=
  [{ who := ["NEF"], so := ["the NWDAF is the server"], deeds := ["forwards the service response to the NWDAF"] },
   { who := ["NEF"], so := ["an external AF is the server"], deeds := ["forwards the service response to the AF"] }]

/-- The NEF forwards the response to the server: to the NWDAF, or to the external AF. -/
abbrev nefForwardsTheVflResponse : Rule (SecurityStep "receives a service response of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefForwardsTheVflResponseCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the NWDAF is the server", true)], deed := "forwards the service response to the NWDAF", done := true }
  broken := { roles := ["NEF"], facts := [("the NWDAF is the server", true)], deed := "forwards the service response to the NWDAF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefForwardsTheVflResponse.watch : Watch nefForwardsTheVflResponse where read := onOccasion "receives a service response of vertical federated learning" nefForwardsTheVflResponseCases

/-! ## The NEF and the protection of the exchange (33.501 X.12.3, X.12.4) -/

def vflUsesTheSbaMechanismsCases : List SecurityCase :=
  [{ who := ["NEF", "AF"], so := ["the communication is between the NEF and the AF"], deeds := ["protects the interface between the NEF and the AF as 12.2 and 12.3 say"] },
   { who := ["NWDAF", "AF", "NEF"], so := ["the communication is among participants"], deeds := ["protects the communication among the participants as 13.1 says"] }]

/-- Between the NEF and the AF the mechanisms of 12.2 and 12.3 protect the communication, and among the participants that of 13.1. -/
abbrev vflUsesTheSbaMechanisms : Rule (SecurityStep "protects the communication of vertical federated learning") where
  sources := [⟨"33.501", "X.12.2.1"⟩, ⟨"33.501", "X.12.2.2"⟩, ⟨"33.501", "X.12.4"⟩]
  strength := .must
  actors := ["NEF", "AF", "NWDAF"]
  applies x := x.inCase vflUsesTheSbaMechanismsCases
  demands x := x.done = true
  respected := { roles := ["NEF"], facts := [("the communication is between the NEF and the AF", true)], deed := "protects the interface between the NEF and the AF as 12.2 and 12.3 say", done := true }
  broken := { roles := ["NEF"], facts := [("the communication is between the NEF and the AF", true)], deed := "protects the interface between the NEF and the AF as 12.2 and 12.3 say", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vflUsesTheSbaMechanisms.watch : Watch vflUsesTheSbaMechanisms where read := onOccasion "protects the communication of vertical federated learning" vflUsesTheSbaMechanismsCases

def nefHidesTheInstancesCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["transmits an NF instance ID outside the 3GPP operator domain"] }]

/-- The NEF sends no NF instance ID out of the operator domain. -/
abbrev nefHidesTheInstances : Rule (SecurityStep "takes part in a vertical federated learning as the NEF") where
  sources := [⟨"33.501", "X.12.3"⟩]
  strength := .must
  actors := ["NEF"]
  applies x := x.inCase nefHidesTheInstancesCases
  demands x := x.done = false
  respected := { roles := ["NEF"], deed := "transmits an NF instance ID outside the 3GPP operator domain", done := false }
  broken := { roles := ["NEF"], deed := "transmits an NF instance ID outside the 3GPP operator domain", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefHidesTheInstances.watch : Watch nefHidesTheInstances where read := onOccasion "takes part in a vertical federated learning as the NEF" nefHidesTheInstancesCases

def nefMayMapTheUsersCases : List SecurityCase :=
  [{ who := ["NEF"], deeds := ["maps the SUPI to an external UE ID as 5.9.2.3 says"] }]

/-- The NEF may map the identities of the UEs, from the internal one, the SUPI, to an external one, as 5.9.2.3 asks. -/
abbrev nefMayMapTheUsers : Rule (SecurityStep "takes part in a vertical federated learning as the NEF") where
  sources := [⟨"33.501", "X.12.3"⟩]
  strength := .may
  actors := ["NEF"]
  applies x := x.inCase nefMayMapTheUsersCases
  demands x := x.done = true
  respected := { roles := ["NEF"], deed := "maps the SUPI to an external UE ID as 5.9.2.3 says", done := true }
  broken := { roles := ["NEF"], deed := "maps the SUPI to an external UE ID as 5.9.2.3 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nefMayMapTheUsers.watch : Watch nefMayMapTheUsers where read := onOccasion "takes part in a vertical federated learning as the NEF" nefMayMapTheUsersCases

end FiveG.Security
