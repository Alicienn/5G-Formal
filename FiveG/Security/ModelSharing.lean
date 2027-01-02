import FiveG.Security.Pairs

/-! Network automation: the groups of federated learning, the storage and the sharing of AI/ML models, and the positioning of the LMF with such a model (33.501 X.9 to X.11). A rule holds in each case of its table `…Cases`. An MTLF is an NWDAF that contains a model training logical function.
The interoperability indicator of an MTLF for an Analytics ID is the list of the vendors that may retrieve its models -/
namespace FiveG.Security

/-! ## Federated learning (33.501 X.9) -/

def learnersRegisterCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it acts as FL client"], deeds := ["registers its Vendor ID", "registers the FL capability of a client", "registers its Analytics IDs", "registers its interoperability indicator per Analytics ID"] },
   { who := ["NWDAF"], so := ["it acts as FL server"], deeds := ["registers its Vendor ID", "registers the FL capability of a server"] }]

/-- An MTLF registers with its vendor ID and its FL capability: client or server. A client also registers its Analytics IDs and, for each, its interoperability indicator, as 23.288 5.2 says. -/
abbrev learnersRegister : Rule (SecurityStep "registers with the NRF for federated learning") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase learnersRegisterCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it acts as FL client", true)], deed := "registers its Vendor ID", done := true }
  broken := { roles := ["NWDAF"], facts := [("it acts as FL client", true)], deed := "registers its Vendor ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def learnersRegister.watch : Watch learnersRegister where read := onOccasion "registers with the NRF for federated learning" learnersRegisterCases

def flServerSelectsWithATokenCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it acts as FL server"], deeds := ["sends the NRF a discovery request for the available FL clients", "sends the NRF an access token request as 13.4.1 says"] },
   { who := ["NWDAF"], so := ["it acts as FL server", "it received the access token"], deeds := ["sends the FL client a service request with the access token", "includes the Analytics ID of the learning in the service request"] }]

/-- The server discovers with the NRF the MTLFs that act as clients, as 23.288 6.2C.2.1 says, and asks the NRF for an access token as 13.4.1 says. Its service request to each client has this token and the Analytics ID of the learning. -/
abbrev flServerSelectsWithAToken : Rule (SecurityStep "selects the members of a federated learning group") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase flServerSelectsWithATokenCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it acts as FL server", true)], deed := "sends the NRF a discovery request for the available FL clients", done := true }
  broken := { roles := ["NWDAF"], facts := [("it acts as FL server", true)], deed := "sends the NRF a discovery request for the available FL clients", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flServerSelectsWithAToken.watch : Watch flServerSelectsWithAToken where read := onOccasion "selects the members of a federated learning group" flServerSelectsWithATokenCases

def flRequestMayNameTheAnalyticsCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it acts as FL server"], deeds := ["includes the Analytics ID in the access token request"] }]

/-- Its request for a token may have the Analytics ID of the learning. -/
abbrev flRequestMayNameTheAnalytics : Rule (SecurityStep "selects the members of a federated learning group") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .may
  actors := ["NWDAF"]
  applies x := x.inCase flRequestMayNameTheAnalyticsCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it acts as FL server", true)], deed := "includes the Analytics ID in the access token request", done := true }
  broken := { roles := ["NWDAF"], facts := [("it acts as FL server", true)], deed := "includes the Analytics ID in the access token request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flRequestMayNameTheAnalytics.watch : Watch flRequestMayNameTheAnalytics where read := onOccasion "selects the members of a federated learning group" flRequestMayNameTheAnalyticsCases

def nrfAnswersTheFlDiscoveryCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is a discovery request"], deeds := ["returns the available NWDAFs that act as FL clients"] }]

/-- The NRF answers the discovery with the MTLFs available as clients. -/
abbrev nrfAnswersTheFlDiscovery : Rule (SecurityStep "receives a request of an FL server") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfAnswersTheFlDiscoveryCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("it is a discovery request", true)], deed := "returns the available NWDAFs that act as FL clients", done := true }
  broken := { roles := ["NRF"], facts := [("it is a discovery request", true)], deed := "returns the available NWDAFs that act as FL clients", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfAnswersTheFlDiscovery.watch : Watch nrfAnswersTheFlDiscovery where read := onOccasion "receives a request of an FL server" nrfAnswersTheFlDiscoveryCases

def nrfAuthorizesTheFlServerCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is an access token request"], deeds := ["authorizes the FL server by what it registered", "verifies that the Vendor ID of the server is in the interoperability indicator of the client for the Analytics ID"] },
   { who := ["NRF"], so := ["it is an access token request", "the authorization succeeds", "the Vendor ID of the server is in the interoperability indicator of the client for the Analytics ID"], deeds := ["generates the access token as 13.4.1 says", "sends the access token to the FL server"] },
   { who := ["NRF"], so := ["it is an access token request"], no := ["the authorization succeeds"], deeds := ["rejects the request as 13.4.1 says"] }]

/-- For a token, the NRF authorizes the server with what it registered, and verifies that the vendor ID of the server is in the interoperability indicator that the client registered for this Analytics ID. If that succeeds, it generates the token as 13.4.1 says and sends it; otherwise it rejects the request. -/
abbrev nrfAuthorizesTheFlServer : Rule (SecurityStep "receives a request of an FL server") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfAuthorizesTheFlServerCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("it is an access token request", true)], deed := "authorizes the FL server by what it registered", done := true }
  broken := { roles := ["NRF"], facts := [("it is an access token request", true)], deed := "authorizes the FL server by what it registered", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfAuthorizesTheFlServer.watch : Watch nrfAuthorizesTheFlServer where read := onOccasion "receives a request of an FL server" nrfAuthorizesTheFlServerCases

def nrfGivesNoTokenToOtherVendorsCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is an access token request"], no := ["the authorization succeeds"], deeds := ["generates the access token as 13.4.1 says", "sends the access token to the FL server"] },
   { who := ["NRF"], so := ["it is an access token request"], no := ["the Vendor ID of the server is in the interoperability indicator of the client for the Analytics ID"], deeds := ["generates the access token as 13.4.1 says", "sends the access token to the FL server"] }]

/-- It gives no token when the authorization fails, or when the vendor of the server is not in that indicator. -/
abbrev nrfGivesNoTokenToOtherVendors : Rule (SecurityStep "receives a request of an FL server") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfGivesNoTokenToOtherVendorsCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("it is an access token request", true), ("the authorization succeeds", false)], deed := "generates the access token as 13.4.1 says", done := false }
  broken := { roles := ["NRF"], facts := [("it is an access token request", true), ("the authorization succeeds", false)], deed := "generates the access token as 13.4.1 says", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGivesNoTokenToOtherVendors.watch : Watch nrfGivesNoTokenToOtherVendors where read := onOccasion "receives a request of an FL server" nrfGivesNoTokenToOtherVendorsCases

def flTokenMayNameTheAnalyticsCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["it is an access token request", "the authorization succeeds"], deeds := ["includes the Analytics ID in the claims of the token"] }]

/-- The claims of the token may have the Analytics ID of the learning. -/
abbrev flTokenMayNameTheAnalytics : Rule (SecurityStep "receives a request of an FL server") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.inCase flTokenMayNameTheAnalyticsCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("it is an access token request", true), ("the authorization succeeds", true)], deed := "includes the Analytics ID in the claims of the token", done := true }
  broken := { roles := ["NRF"], facts := [("it is an access token request", true), ("the authorization succeeds", true)], deed := "includes the Analytics ID in the claims of the token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flTokenMayNameTheAnalytics.watch : Watch flTokenMayNameTheAnalytics where read := onOccasion "receives a request of an FL server" flTokenMayNameTheAnalyticsCases

def flClientVerifiesTheTokenCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it acts as FL client"], deeds := ["verifies the access token as 13.4.1 says"] },
   { who := ["NWDAF"], so := ["it acts as FL client", "the verification succeeds"], deeds := ["sends the FL server a success response"] }]

/-- The client verifies the token as 13.4.1 says, and answers with success when it is good. -/
abbrev flClientVerifiesTheToken : Rule (SecurityStep "receives the service request of an FL server with an access token") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase flClientVerifiesTheTokenCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it acts as FL client", true)], deed := "verifies the access token as 13.4.1 says", done := true }
  broken := { roles := ["NWDAF"], facts := [("it acts as FL client", true)], deed := "verifies the access token as 13.4.1 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flClientVerifiesTheToken.watch : Watch flClientVerifiesTheToken where read := onOccasion "receives the service request of an FL server with an access token" flClientVerifiesTheTokenCases

def flClientAcceptsNoOtherTokenCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it acts as FL client"], no := ["the verification succeeds"], deeds := ["sends the FL server a success response"] }]

/-- It does not answer with success when the verification fails. -/
abbrev flClientAcceptsNoOtherToken : Rule (SecurityStep "receives the service request of an FL server with an access token") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase flClientAcceptsNoOtherTokenCases
  demands x := x.done = false
  respected := { roles := ["NWDAF"], facts := [("it acts as FL client", true), ("the verification succeeds", false)], deed := "sends the FL server a success response", done := false }
  broken := { roles := ["NWDAF"], facts := [("it acts as FL client", true), ("the verification succeeds", false)], deed := "sends the FL server a success response", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flClientAcceptsNoOtherToken.watch : Watch flClientAcceptsNoOtherToken where read := onOccasion "receives the service request of an FL server with an access token" flClientAcceptsNoOtherTokenCases

def learningStartsAfterTheSuccessCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it acts as FL server", "the FL client sent a success response"], deeds := ["initiates the federated learning with this client"] }]

/-- The server starts the learning, as 23.288 says, after a client has answered with success. -/
abbrev learningStartsAfterTheSuccess : Rule (SecurityStep "is ready to start federated learning") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase learningStartsAfterTheSuccessCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it acts as FL server", true), ("the FL client sent a success response", true)], deed := "initiates the federated learning with this client", done := true }
  broken := { roles := ["NWDAF"], facts := [("it acts as FL server", true), ("the FL client sent a success response", true)], deed := "initiates the federated learning with this client", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def learningStartsAfterTheSuccess.watch : Watch learningStartsAfterTheSuccess where read := onOccasion "is ready to start federated learning" learningStartsAfterTheSuccessCases

def learningWaitsForTheSuccessCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it acts as FL server"], no := ["the FL client sent a success response"], deeds := ["initiates the federated learning with this client"] }]

/-- It does not start it with a client that has not. -/
abbrev learningWaitsForTheSuccess : Rule (SecurityStep "is ready to start federated learning") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase learningWaitsForTheSuccessCases
  demands x := x.done = false
  respected := { roles := ["NWDAF"], facts := [("it acts as FL server", true), ("the FL client sent a success response", false)], deed := "initiates the federated learning with this client", done := false }
  broken := { roles := ["NWDAF"], facts := [("it acts as FL server", true), ("the FL client sent a success response", false)], deed := "initiates the federated learning with this client", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def learningWaitsForTheSuccess.watch : Watch learningWaitsForTheSuccess where read := onOccasion "is ready to start federated learning" learningWaitsForTheSuccessCases

def flClientJoinsOnlyWhenSelectedCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it acts as FL client"], no := ["the FL server selected it"], deeds := ["joins the group", "receives the global model information of the server"] }]

/-- A client joins a group, and gets the global model, only when the server of the group selected it: that is its authorization. -/
abbrev flClientJoinsOnlyWhenSelected : Rule (SecurityStep "could join a federated learning group") where
  sources := [⟨"33.501", "X.9"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase flClientJoinsOnlyWhenSelectedCases
  demands x := x.done = false
  respected := { roles := ["NWDAF"], facts := [("it acts as FL client", true), ("the FL server selected it", false)], deed := "joins the group", done := false }
  broken := { roles := ["NWDAF"], facts := [("it acts as FL client", true), ("the FL server selected it", false)], deed := "joins the group", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flClientJoinsOnlyWhenSelected.watch : Watch flClientJoinsOnlyWhenSelected where read := onOccasion "could join a federated learning group" flClientJoinsOnlyWhenSelectedCases

/-! ## Registration and storage of models (33.501 X.10) -/

def modelFunctionsRegisterCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it contains an MTLF", "it is a producer of ML models"], deeds := ["registers its ML model interoperability indicator per Analytics ID", "lists in this indicator the vendors that may retrieve its models"] },
   { who := ["NF"], so := ["it is a consumer of ML models"], deeds := ["registers its Vendor ID"] },
   { who := ["NWDAF"], so := ["it contains an MTLF", "it is a consumer of ML models"], deeds := ["registers its interoperability indicator per Analytics ID"] }]

/-- An MTLF that gives models registers its interoperability indicator for each Analytics ID, as 23.288 5.2 says: the vendors that may retrieve its models. A consumer registers with its vendor ID, and with its own indicators as well if it contains an MTLF. -/
abbrev modelFunctionsRegister : Rule (SecurityStep "registers with the NRF as producer or consumer of ML models") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NWDAF", "NF"]
  applies x := x.inCase modelFunctionsRegisterCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("it is a producer of ML models", true)], deed := "registers its ML model interoperability indicator per Analytics ID", done := true }
  broken := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("it is a producer of ML models", true)], deed := "registers its ML model interoperability indicator per Analytics ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modelFunctionsRegister.watch : Watch modelFunctionsRegister where read := onOccasion "registers with the NRF as producer or consumer of ML models" modelFunctionsRegisterCases

def modelsAreStoredEncryptedCases : List SecurityCase :=
  [{ who := ["NWDAF", "ADRF"], no := ["the producer and the storage platform are part of the same system"], deeds := ["stores the model in encrypted format"] },
   { who := ["NWDAF", "ADRF"], no := ["the producer and the storage platform belong to the same vendor and operator security domain"], deeds := ["stores the model in encrypted format"] }]

/-- A model is stored encrypted, unless its producer and the platform are parts of one system and also belong to the same vendor and the same security domain of the operator. How it is encrypted is left to the vendor. -/
abbrev modelsAreStoredEncrypted : Rule (SecurityStep "stores an ML model") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NWDAF", "ADRF"]
  applies x := x.inCase modelsAreStoredEncryptedCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("the producer and the storage platform are part of the same system", false)], deed := "stores the model in encrypted format", done := true }
  broken := { roles := ["NWDAF"], facts := [("the producer and the storage platform are part of the same system", false)], deed := "stores the model in encrypted format", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modelsAreStoredEncrypted.watch : Watch modelsAreStoredEncrypted where read := onOccasion "stores an ML model" modelsAreStoredEncryptedCases

def mtlfStoresInTheAdrfCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it contains an MTLF", "it determined to store the model in the ADRF"], deeds := ["sends the ADRF a Nadrf_MLModelManagement_StorageRequest"] },
   { who := ["ADRF"], so := ["it received a Nadrf_MLModelManagement_StorageRequest"], deeds := ["sends the response to the MTLF"] }]

/-- An MTLF that determined to store its model in the ADRF sends it Nadrf_MLModelManagement_StorageRequest, as 23.288 says, and the ADRF answers. -/
abbrev mtlfStoresInTheAdrf : Rule (SecurityStep "stores an ML model") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NWDAF", "ADRF"]
  applies x := x.inCase mtlfStoresInTheAdrfCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("it determined to store the model in the ADRF", true)], deed := "sends the ADRF a Nadrf_MLModelManagement_StorageRequest", done := true }
  broken := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("it determined to store the model in the ADRF", true)], deed := "sends the ADRF a Nadrf_MLModelManagement_StorageRequest", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mtlfStoresInTheAdrf.watch : Watch mtlfStoresInTheAdrf where read := onOccasion "stores an ML model" mtlfStoresInTheAdrfCases

def storageMayListTheAllowedCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it contains an MTLF", "it determined to store the model in the ADRF"], deeds := ["includes a list of allowed consumers in the request"] }]

/-- This request may have a list of the consumers that are allowed. -/
abbrev storageMayListTheAllowed : Rule (SecurityStep "stores an ML model") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .may
  actors := ["NWDAF"]
  applies x := x.inCase storageMayListTheAllowedCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("it determined to store the model in the ADRF", true)], deed := "includes a list of allowed consumers in the request", done := true }
  broken := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("it determined to store the model in the ADRF", true)], deed := "includes a list of allowed consumers in the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storageMayListTheAllowed.watch : Watch storageMayListTheAllowed where read := onOccasion "stores an ML model" storageMayListTheAllowedCases

/-! ## The sharing of a model (33.501 X.10) -/

def modelConsumerAsksByAnotherCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["obtains from the NRF an access token for the Analytics ID and the model retrieval service of the consumer", "sends the consumer a Nnwdaf_MLModelProvision service request", "includes the Analytics ID in the request", "includes the obtained token in the request", "includes its Vendor ID in the request", "includes its CCA in the request"] }]

/-- A function that wants models by way of an NF service consumer first gets from the NRF a token for the Analytics ID, which authorizes it to use the model retrieval service of this consumer. It then sends it the request Nnwdaf_MLModelProvision with the Analytics ID, this token, its vendor ID and its CCA. -/
abbrev modelConsumerAsksByAnother : Rule (SecurityStep "wants ML models by way of another consumer") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase modelConsumerAsksByAnotherCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "obtains from the NRF an access token for the Analytics ID and the model retrieval service of the consumer", done := true }
  broken := { roles := ["NF"], deed := "obtains from the NRF an access token for the Analytics ID and the model retrieval service of the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modelConsumerAsksByAnother.watch : Watch modelConsumerAsksByAnother where read := onOccasion "wants ML models by way of another consumer" modelConsumerAsksByAnotherCases

def modelConsumerAsksWithItsVendorCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["sends the NRF a Nnrf_NFDiscovery_Request with the requested Analytics ID", "sends the NRF a Nnrf_AccessToken_Get request with the parameters of 13.4.1.1.2", "includes its Vendor ID in the token request", "includes the Analytics ID in the token request"] },
   { who := ["NWDAF"], so := ["it contains an MTLF"], deeds := ["includes its interoperability indicator per Analytics ID in the token request"] },
   { who := ["NF"], so := ["the consumer asks on behalf of another ML model consumer"], deeds := ["includes the NF instance ID of the ML model consumer in the token request", "includes the Vendor ID of the ML model consumer in the token request", "includes the CCA of the ML model consumer in the token request"] },
   { who := ["NF"], so := ["it received token1"], deeds := ["sends the MTLF a Nnwdaf_MLModelProvision_Subscribe request", "includes the Analytics ID in the subscription", "includes its Vendor ID in the subscription", "includes token1 in the subscription"] },
   { who := ["NF"], so := ["it received token1", "the consumer asks on behalf of another ML model consumer"], deeds := ["includes the NF instance ID of the ML model consumer in the subscription", "includes the Vendor ID of the ML model consumer in the subscription", "includes the CCA of the ML model consumer in the subscription"] }]

/-- The consumer selects an MTLF by a discovery with the Analytics ID. Its request for a token has, beside what 13.4.1.1.2 asks, its vendor ID and the Analytics ID, and the interoperability indicators of the consumer if it contains an MTLF. With the token it subscribes with Nnwdaf_MLModelProvision, and gives the Analytics ID and its vendor ID. When it asks on behalf of another ML model consumer, both requests also have the NF instance ID, the vendor ID and the CCA of this one. -/
abbrev modelConsumerAsksWithItsVendor : Rule (SecurityStep "wants an ML model of an MTLF") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NF", "NWDAF"]
  applies x := x.inCase modelConsumerAsksWithItsVendorCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "sends the NRF a Nnrf_NFDiscovery_Request with the requested Analytics ID", done := true }
  broken := { roles := ["NF"], deed := "sends the NRF a Nnrf_NFDiscovery_Request with the requested Analytics ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modelConsumerAsksWithItsVendor.watch : Watch modelConsumerAsksWithItsVendor where read := onOccasion "wants an ML model of an MTLF" modelConsumerAsksWithItsVendorCases

def nrfChecksTheVendorsCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["checks that the consumer may access the requested service of the MTLF", "verifies that the Vendor ID of the consumer is in the interoperability indicator of the producer for the Analytics ID"] },
   { who := ["NRF"], so := ["the consumer contains an MTLF"], deeds := ["verifies that the interoperability indicator of the consumer is a subset of that of the producer for the Analytics ID"] },
   { who := ["NRF"], so := ["the consumer asks on behalf of another ML model consumer"], deeds := ["verifies that the Vendor ID of the ML model consumer is in the interoperability indicator of the producer for the Analytics ID", "authenticates the ML model consumer by a method of 13.3.1.2"] },
   { who := ["NRF"], so := ["the authorization succeeds"], deeds := ["grants token1 as 13.4.1 says", "includes the Analytics ID in token1"] },
   { who := ["NRF"], so := ["the authorization succeeds", "the consumer asks on behalf of another ML model consumer"], deeds := ["includes the NF instance ID of the ML model consumer as source in token1"] }]

/-- The NRF checks that the consumer may use the service of the MTLF, and that its vendor ID is in the interoperability indicator of the producer for the Analytics ID. If the consumer contains an MTLF, its own indicator has to be a subset of that of the producer. For a request on behalf of another ML model consumer, the NRF authenticates this one by a method of 13.3.1.2 and verifies its vendor ID too. If all succeeds, it grants the token as 13.4.1 says, with the Analytics ID, and with the NF instance ID of the other consumer as source. -/
abbrev nrfChecksTheVendors : Rule (SecurityStep "receives a token request for the ML models of an MTLF") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfChecksTheVendorsCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "checks that the consumer may access the requested service of the MTLF", done := true }
  broken := { roles := ["NRF"], deed := "checks that the consumer may access the requested service of the MTLF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfChecksTheVendors.watch : Watch nrfChecksTheVendors where read := onOccasion "receives a token request for the ML models of an MTLF" nrfChecksTheVendorsCases

def nrfGrantsNoModelToOthersCases : List SecurityCase :=
  [{ who := ["NRF"], no := ["the authorization succeeds"], deeds := ["grants token1 as 13.4.1 says"] }]

/-- It grants no token when one of these checks fails. -/
abbrev nrfGrantsNoModelToOthers : Rule (SecurityStep "receives a token request for the ML models of an MTLF") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfGrantsNoModelToOthersCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the authorization succeeds", false)], deed := "grants token1 as 13.4.1 says", done := false }
  broken := { roles := ["NRF"], facts := [("the authorization succeeds", false)], deed := "grants token1 as 13.4.1 says", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGrantsNoModelToOthers.watch : Watch nrfGrantsNoModelToOthers where read := onOccasion "receives a token request for the ML models of an MTLF" nrfGrantsNoModelToOthersCases

def mtlfChecksAndSharesCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it contains an MTLF"], deeds := ["authenticates the consumer", "verifies the access token as 13.4.1.1.2 says", "ensures that the Analytics ID is in the access token"] },
   { who := ["NWDAF"], so := ["it contains an MTLF", "the consumer asks on behalf of another ML model consumer"], deeds := ["authenticates the ML model consumer as 13.3.2 and 13.4.1 say", "ensures that the source of the access token authorizes the ML model consumer"] },
   { who := ["NWDAF"], so := ["it contains an MTLF", "the verification succeeds"], deeds := ["determines the ML model to share for the requested Analytics ID", "stores the NF instance ID of the consumer in the allowed list of the model", "notifies the consumer with Nnwdaf_MLModelProvision", "gives the Model ID in the notification", "gives the address of the model, or the ID of the ADRF or ADRF set, in the notification"] },
   { who := ["NWDAF"], so := ["it contains an MTLF", "the verification succeeds", "the consumer asks on behalf of another ML model consumer"], deeds := ["stores the NF instance ID of the ML model consumer in the allowed list of the model"] }]

/-- The MTLF authenticates the consumer, verifies the token as 13.4.1.1.2 says and makes sure that it has the Analytics ID. Then it determines the model to share, and records the consumer in the list of the NF instances allowed for it. For a request on behalf of another ML model consumer, it authenticates this one too as 13.3.2 and 13.4.1 say, makes sure that the source in the token authorizes it, and records it as well. It notifies the consumer, with Nnwdaf_MLModelProvision, of the Model ID, and of the address of the model or the ID of the ADRF or ADRF set. -/
abbrev mtlfChecksAndShares : Rule (SecurityStep "receives a subscription to its ML models with token1") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase mtlfChecksAndSharesCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it contains an MTLF", true)], deed := "authenticates the consumer", done := true }
  broken := { roles := ["NWDAF"], facts := [("it contains an MTLF", true)], deed := "authenticates the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mtlfChecksAndShares.watch : Watch mtlfChecksAndShares where read := onOccasion "receives a subscription to its ML models with token1" mtlfChecksAndSharesCases

def mtlfSharesWithNobodyElseCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it contains an MTLF"], no := ["the verification succeeds"], deeds := ["stores the NF instance ID of the consumer in the allowed list of the model", "notifies the consumer with Nnwdaf_MLModelProvision"] }]

/-- When the verification fails, it neither records the consumer as allowed nor tells it of a model. -/
abbrev mtlfSharesWithNobodyElse : Rule (SecurityStep "receives a subscription to its ML models with token1") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase mtlfSharesWithNobodyElseCases
  demands x := x.done = false
  respected := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("the verification succeeds", false)], deed := "stores the NF instance ID of the consumer in the allowed list of the model", done := false }
  broken := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("the verification succeeds", false)], deed := "stores the NF instance ID of the consumer in the allowed list of the model", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mtlfSharesWithNobodyElse.watch : Watch mtlfSharesWithNobodyElse where read := onOccasion "receives a subscription to its ML models with token1" mtlfSharesWithNobodyElseCases

def mtlfUpdatesTheAdrfCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it contains an MTLF", "the verification succeeds", "the determined model is stored in the ADRF"], no := ["the consumer is in the allowed list of the ADRF"], deeds := ["sends the ADRF an update by Nadrf_MLModelManagement_StorageRequest", "gives its NF ID in the update", "gives the Model ID in the update", "adds the consumer to the allowed list in the update"] }]

/-- When the model is in the ADRF and the consumer is not yet in the list there, the MTLF has the stored entry updated by Nadrf_MLModelManagement_StorageRequest, with its own NF ID and the Model ID, to add the consumer. -/
abbrev mtlfUpdatesTheAdrf : Rule (SecurityStep "receives a subscription to its ML models with token1") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NWDAF"]
  applies x := x.inCase mtlfUpdatesTheAdrfCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("the verification succeeds", true), ("the determined model is stored in the ADRF", true), ("the consumer is in the allowed list of the ADRF", false)], deed := "sends the ADRF an update by Nadrf_MLModelManagement_StorageRequest", done := true }
  broken := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("the verification succeeds", true), ("the determined model is stored in the ADRF", true), ("the consumer is in the allowed list of the ADRF", false)], deed := "sends the ADRF an update by Nadrf_MLModelManagement_StorageRequest", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mtlfUpdatesTheAdrf.watch : Watch mtlfUpdatesTheAdrf where read := onOccasion "receives a subscription to its ML models with token1" mtlfUpdatesTheAdrfCases

def adrfUpdatesForTheOwnerCases : List SecurityCase :=
  [{ who := ["ADRF"], deeds := ["verifies that the MTLF is the one that stored the model"] },
   { who := ["ADRF"], so := ["the MTLF is the one that stored the model"], deeds := ["stores the allowed list for the model", "sends the MTLF a response with the Model ID"] }]

/-- The ADRF verifies that the MTLF that asks is the one that stored the model. Then it stores the list for the model of this Model ID, and answers with the Model ID. -/
abbrev adrfUpdatesForTheOwner : Rule (SecurityStep "receives an update of the allowed list of a stored ML model") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["ADRF"]
  applies x := x.inCase adrfUpdatesForTheOwnerCases
  demands x := x.done = true
  respected := { roles := ["ADRF"], deed := "verifies that the MTLF is the one that stored the model", done := true }
  broken := { roles := ["ADRF"], deed := "verifies that the MTLF is the one that stored the model", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adrfUpdatesForTheOwner.watch : Watch adrfUpdatesForTheOwner where read := onOccasion "receives an update of the allowed list of a stored ML model" adrfUpdatesForTheOwnerCases

def adrfUpdatesForNobodyElseCases : List SecurityCase :=
  [{ who := ["ADRF"], no := ["the MTLF is the one that stored the model"], deeds := ["stores the allowed list for the model"] }]

/-- It does not store a list that another MTLF gives. -/
abbrev adrfUpdatesForNobodyElse : Rule (SecurityStep "receives an update of the allowed list of a stored ML model") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["ADRF"]
  applies x := x.inCase adrfUpdatesForNobodyElseCases
  demands x := x.done = false
  respected := { roles := ["ADRF"], facts := [("the MTLF is the one that stored the model", false)], deed := "stores the allowed list for the model", done := false }
  broken := { roles := ["ADRF"], facts := [("the MTLF is the one that stored the model", false)], deed := "stores the allowed list for the model", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adrfUpdatesForNobodyElse.watch : Watch adrfUpdatesForNobodyElse where read := onOccasion "receives an update of the allowed list of a stored ML model" adrfUpdatesForNobodyElseCases

def consumerRetrievesTheModelCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the ID of the ADRF or ADRF set is given"], no := ["the address of the model is given"], deeds := ["requests from the NRF an access token for the model stored in the ADRF", "sends the ADRF a Nadrf_MLModelManagement_Retrieval request", "includes token2 in this request"] },
   { who := ["NF"], deeds := ["retrieves the model by its address from the MTLF or the ADRF"] },
   { who := ["NF"], so := ["the model is encrypted"], deeds := ["decrypts the model as the vendor implements it"] }]

/-- A consumer that got the ID of an ADRF or ADRF set asks the NRF for a token for the model that is stored there, as 13.4.1 says, and then sends the ADRF Nadrf_MLModelManagement_Retrieval with this token, as 23.288 10.3.4 says. With the address, it retrieves the model from the MTLF or from the ADRF, and decrypts it as its vendor does. -/
abbrev consumerRetrievesTheModel : Rule (SecurityStep "is notified of an ML model") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase consumerRetrievesTheModelCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the ID of the ADRF or ADRF set is given", true), ("the address of the model is given", false)], deed := "requests from the NRF an access token for the model stored in the ADRF", done := true }
  broken := { roles := ["NF"], facts := [("the ID of the ADRF or ADRF set is given", true), ("the address of the model is given", false)], deed := "requests from the NRF an access token for the model stored in the ADRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerRetrievesTheModel.watch : Watch consumerRetrievesTheModel where read := onOccasion "is notified of an ML model" consumerRetrievesTheModelCases

def addressSparesTheRetrievalCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the address of the model is given"], deeds := ["requests from the NRF an access token for the model stored in the ADRF", "sends the ADRF a Nadrf_MLModelManagement_Retrieval request"] }]

/-- With the address of the model, the consumer skips the token and the request to the ADRF. -/
abbrev addressSparesTheRetrieval : Rule (SecurityStep "is notified of an ML model") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase addressSparesTheRetrievalCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("the address of the model is given", true)], deed := "requests from the NRF an access token for the model stored in the ADRF", done := false }
  broken := { roles := ["NF"], facts := [("the address of the model is given", true)], deed := "requests from the NRF an access token for the model stored in the ADRF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressSparesTheRetrieval.watch : Watch addressSparesTheRetrieval where read := onOccasion "is notified of an ML model" addressSparesTheRetrievalCases

def nrfGrantsTheRetrievalCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["verifies that the consumer may access the service of the ADRF"] },
   { who := ["NRF"], so := ["the verification succeeds"], deeds := ["grants token2 on the basis of the NF profile of the ADRF"] }]

/-- The NRF verifies that the consumer may use the service of the ADRF, and if so grants a token on the basis of the NF profile of the ADRF. -/
abbrev nrfGrantsTheRetrieval : Rule (SecurityStep "receives a token request for the model retrieval of an ADRF") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfGrantsTheRetrievalCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "verifies that the consumer may access the service of the ADRF", done := true }
  broken := { roles := ["NRF"], deed := "verifies that the consumer may access the service of the ADRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGrantsTheRetrieval.watch : Watch nrfGrantsTheRetrieval where read := onOccasion "receives a token request for the model retrieval of an ADRF" nrfGrantsTheRetrievalCases

def nrfGrantsNoOtherRetrievalCases : List SecurityCase :=
  [{ who := ["NRF"], no := ["the verification succeeds"], deeds := ["grants token2 on the basis of the NF profile of the ADRF"] }]

/-- It grants none when the verification fails. -/
abbrev nrfGrantsNoOtherRetrieval : Rule (SecurityStep "receives a token request for the model retrieval of an ADRF") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfGrantsNoOtherRetrievalCases
  demands x := x.done = false
  respected := { roles := ["NRF"], facts := [("the verification succeeds", false)], deed := "grants token2 on the basis of the NF profile of the ADRF", done := false }
  broken := { roles := ["NRF"], facts := [("the verification succeeds", false)], deed := "grants token2 on the basis of the NF profile of the ADRF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfGrantsNoOtherRetrieval.watch : Watch nrfGrantsNoOtherRetrieval where read := onOccasion "receives a token request for the model retrieval of an ADRF" nrfGrantsNoOtherRetrievalCases

def adrfChecksTheRetrievalCases : List SecurityCase :=
  [{ who := ["ADRF"], deeds := ["authenticates the consumer", "verifies token2 as 13.4.1.1.2 says", "verifies that the consumer is in the allowed list of the model or is the MTLF that stored it"] },
   { who := ["ADRF"], so := ["the verification succeeds", "the MTLF gave a list of allowed consumers", "the consumer is in the allowed list of the model"], deeds := ["sends the consumer a Nadrf_MLModelManagement_Retrieval response", "gives the address of the stored model in the response"] },
   { who := ["ADRF"], so := ["the verification succeeds", "the consumer is the MTLF that stored the model"], deeds := ["sends the consumer a Nadrf_MLModelManagement_Retrieval response", "gives the address of the stored model in the response"] }]

/-- The ADRF authenticates the consumer and verifies the token as 13.4.1.1.2 says. It also verifies that the consumer is in the list of the NF instances allowed for the model, or is the MTLF that stored it. Then it answers with the address of the model. -/
abbrev adrfChecksTheRetrieval : Rule (SecurityStep "receives a request to retrieve an ML model with token2") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["ADRF"]
  applies x := x.inCase adrfChecksTheRetrievalCases
  demands x := x.done = true
  respected := { roles := ["ADRF"], deed := "authenticates the consumer", done := true }
  broken := { roles := ["ADRF"], deed := "authenticates the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adrfChecksTheRetrieval.watch : Watch adrfChecksTheRetrieval where read := onOccasion "receives a request to retrieve an ML model with token2" adrfChecksTheRetrievalCases

def adrfGivesNoModelToOthersCases : List SecurityCase :=
  [{ who := ["ADRF"], no := ["the verification succeeds"], deeds := ["gives the address of the stored model in the response"] },
   { who := ["ADRF"], no := ["the consumer is in the allowed list of the model", "the consumer is the MTLF that stored the model"], deeds := ["gives the address of the stored model in the response"] },
   { who := ["ADRF"], no := ["the MTLF gave a list of allowed consumers", "the consumer is the MTLF that stored the model"], deeds := ["gives the address of the stored model in the response"] }]

/-- It gives no address when the verification fails, nor to a consumer that is neither in the list nor the MTLF that stored the model. Without any list, this leaves only this MTLF. -/
abbrev adrfGivesNoModelToOthers : Rule (SecurityStep "receives a request to retrieve an ML model with token2") where
  sources := [⟨"33.501", "X.10"⟩]
  strength := .must
  actors := ["ADRF"]
  applies x := x.inCase adrfGivesNoModelToOthersCases
  demands x := x.done = false
  respected := { roles := ["ADRF"], facts := [("the verification succeeds", false)], deed := "gives the address of the stored model in the response", done := false }
  broken := { roles := ["ADRF"], facts := [("the verification succeeds", false)], deed := "gives the address of the stored model in the response", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def adrfGivesNoModelToOthers.watch : Watch adrfGivesNoModelToOthers where read := onOccasion "receives a request to retrieve an ML model with token2" adrfGivesNoModelToOthersCases

/-! ## Positioning with a model at the LMF (33.501 X.11) -/

def lmfEnforcesTheConsentCases : List SecurityCase :=
  [{ who := ["LMF"], so := ["the regional regulations or the local policy of the operator require user consent", "the data serve model training"], deeds := ["applies Annex V on user consent", "acts as the enforcement point"] },
   { who := ["LMF"], so := ["the regional regulations or the local policy of the operator require user consent", "the data serve performance monitoring"], deeds := ["applies Annex V on user consent", "acts as the enforcement point"] }]

/-- To train a model and to watch its performance, the LMF applies Annex V on user consent when the regulations of the region or the policy of the operator require it, and it is the enforcement point. -/
abbrev lmfEnforcesTheConsent : Rule (SecurityStep "handles data of a UE for positioning with an ML model") where
  sources := [⟨"33.501", "X.11.2"⟩]
  strength := .must
  actors := ["LMF"]
  applies x := x.inCase lmfEnforcesTheConsentCases
  demands x := x.done = true
  respected := { roles := ["LMF"], facts := [("the regional regulations or the local policy of the operator require user consent", true), ("the data serve model training", true)], deed := "applies Annex V on user consent", done := true }
  broken := { roles := ["LMF"], facts := [("the regional regulations or the local policy of the operator require user consent", true), ("the data serve model training", true)], deed := "applies Annex V on user consent", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lmfEnforcesTheConsent.watch : Watch lmfEnforcesTheConsent where read := onOccasion "handles data of a UE for positioning with an ML model" lmfEnforcesTheConsentCases

def locationNeedsThePrivacyProfileOnlyCases : List SecurityCase :=
  [{ who := ["LMF"], so := ["the trained model serves to determine the location of the UE"], deeds := ["relies on the LCS privacy profile without the user consent of Annex V"] }]

/-- To determine a location with the trained model, the LMF may rely on the LCS privacy profile alone, without Annex V. -/
abbrev locationNeedsThePrivacyProfileOnly : Rule (SecurityStep "handles data of a UE for positioning with an ML model") where
  sources := [⟨"33.501", "X.11.2"⟩]
  strength := .may
  actors := ["LMF"]
  applies x := x.inCase locationNeedsThePrivacyProfileOnlyCases
  demands x := x.done = true
  respected := { roles := ["LMF"], facts := [("the trained model serves to determine the location of the UE", true)], deed := "relies on the LCS privacy profile without the user consent of Annex V", done := true }
  broken := { roles := ["LMF"], facts := [("the trained model serves to determine the location of the UE", true)], deed := "relies on the LCS privacy profile without the user consent of Annex V", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def locationNeedsThePrivacyProfileOnly.watch : Watch locationNeedsThePrivacyProfileOnly where read := onOccasion "handles data of a UE for positioning with an ML model" locationNeedsThePrivacyProfileOnlyCases

def lmfRetrievesModelsAsX10SaysCases : List SecurityCase :=
  [{ who := ["LMF", "NRF", "NWDAF"], deeds := ["applies the security of X.10 to this retrieval"] }]

/-- The security of X.10 on the storage and the sharing of models applies when the LMF retrieves one. -/
abbrev lmfRetrievesModelsAsX10Says : Rule (SecurityStep "is authorized to retrieve an ML model for positioning") where
  sources := [⟨"33.501", "X.11.3"⟩]
  strength := .must
  actors := ["LMF", "NRF", "NWDAF"]
  applies x := x.inCase lmfRetrievesModelsAsX10SaysCases
  demands x := x.done = true
  respected := { roles := ["LMF"], deed := "applies the security of X.10 to this retrieval", done := true }
  broken := { roles := ["LMF"], deed := "applies the security of X.10 to this retrieval", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lmfRetrievesModelsAsX10Says.watch : Watch lmfRetrievesModelsAsX10Says where read := onOccasion "is authorized to retrieve an ML model for positioning" lmfRetrievesModelsAsX10SaysCases

def positioningFunctionsRegisterCases : List SecurityCase :=
  [{ who := ["NWDAF"], so := ["it contains an MTLF", "it supports model training for LMF-based positioning"], deeds := ["registers its ML model interoperability ID for the indication of LMF-based positioning"] },
   { who := ["LMF"], deeds := ["registers its Vendor ID"] }]

/-- An MTLF that supports the training of models for positioning at the LMF registers its interoperability ID for this indication. The LMF registers with its vendor ID. -/
abbrev positioningFunctionsRegister : Rule (SecurityStep "registers with the NRF for positioning with an ML model") where
  sources := [⟨"33.501", "X.11.3"⟩]
  strength := .must
  actors := ["NWDAF", "LMF"]
  applies x := x.inCase positioningFunctionsRegisterCases
  demands x := x.done = true
  respected := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("it supports model training for LMF-based positioning", true)], deed := "registers its ML model interoperability ID for the indication of LMF-based positioning", done := true }
  broken := { roles := ["NWDAF"], facts := [("it contains an MTLF", true), ("it supports model training for LMF-based positioning", true)], deed := "registers its ML model interoperability ID for the indication of LMF-based positioning", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningFunctionsRegister.watch : Watch positioningFunctionsRegister where read := onOccasion "registers with the NRF for positioning with an ML model" positioningFunctionsRegisterCases

end FiveG.Security
