import FiveG.Security.Events

/-! Security between the functions of one network, and between a function and the SEPP or the SCP (33.501 13.1.0 to 13.1.1.2, 13.3.0 to 13.3.7).
"Protection at the transport layer" is TLS as 13.1 describes it. The choice between telescopic FQDNs and the header 3gpp-Sbi-Target-apiRoot belongs to the operator, so each rule names the way that its network uses. That the IPUPS binds N16 and N32 to N9 (13.3.2.3) is told of it in 5.9.3.4, and asks nothing here. -/
namespace FiveG.Security

/-! ## TLS between network functions (33.501 13.1.0) -/

def functionsSupportTlsCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["supports mutually authenticated TLS", "supports HTTPS by RFC 9113 and RFC 9110", "supports server-side certificates", "supports client-side certificates"] }]

/-- Every network function supports TLS where both sides authenticate, HTTPS, and certificates as a server and as a client. -/
abbrev functionsSupportTls : Rule (SecurityStep "says what it supports on the service based interfaces") where
  sources := [⟨"33.501", "13.1.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase functionsSupportTlsCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "supports mutually authenticated TLS", done := true }
  broken := { roles := ["NF"], deed := "supports mutually authenticated TLS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def functionsSupportTls.watch : Watch functionsSupportTls where read := onOccasion "says what it supports on the service based interfaces" functionsSupportTlsCases

def certificateIdentitiesAreUsedCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["authenticates the peer by the identities in its end entity certificate", "checks its policy with the identities in the end entity certificate"] }]

/-- The identities in the end entity certificate of the peer serve for its authentication and for the checks of the policy. -/
abbrev certificateIdentitiesAreUsed : Rule (SecurityStep "sets up a TLS connection with another network function") where
  sources := [⟨"33.501", "13.1.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase certificateIdentitiesAreUsedCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "authenticates the peer by the identities in its end entity certificate", done := true }
  broken := { roles := ["NF"], deed := "authenticates the peer by the identities in its end entity certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def certificateIdentitiesAreUsed.watch : Watch certificateIdentitiesAreUsed where read := onOccasion "sets up a TLS connection with another network function" certificateIdentitiesAreUsedCases

def tlsFollowsItsProfilesCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["presents a certificate of the SBA profile of 33.310 6.1.3c", "follows the TLS profile of 33.210 6.2", "stays within the TLS profile of HTTP/2 in RFC 9113"] }]

/-- The certificate is of the SBA profile of 33.310, and the connection follows the TLS profile of 33.210 within the limits that HTTP/2 sets in RFC 9113. -/
abbrev tlsFollowsItsProfiles : Rule (SecurityStep "sets up a TLS connection with another network function") where
  sources := [⟨"33.501", "13.1.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase tlsFollowsItsProfilesCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "presents a certificate of the SBA profile of 33.310 6.1.3c", done := true }
  broken := { roles := ["NF"], deed := "presents a certificate of the SBA profile of 33.310 6.1.3c", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tlsFollowsItsProfiles.watch : Watch tlsFollowsItsProfiles where read := onOccasion "sets up a TLS connection with another network function" tlsFollowsItsProfilesCases

def clientNamesTheServerCases : List SecurityCase :=
  [{ who := ["NF"], so := ["it is the TLS client"], deeds := ["includes the SNI extension"] }]

/-- The TLS client sends the extension that names the server. -/
abbrev clientNamesTheServer : Rule (SecurityStep "sets up a TLS connection with another network function") where
  sources := [⟨"33.501", "13.1.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase clientNamesTheServerCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("it is the TLS client", true)], deed := "includes the SNI extension", done := true }
  broken := { roles := ["NF"], facts := [("it is the TLS client", true)], deed := "includes the SNI extension", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientNamesTheServer.watch : Watch clientNamesTheServer where read := onOccasion "sets up a TLS connection with another network function" clientNamesTheServerCases

def tlsProtectsTheNetworkCases : List SecurityCase :=
  [{ who := ["NF"], no := ["network security is provided by other means"], deeds := ["uses TLS for transport protection"] }]

/-- Inside a PLMN, TLS protects the transport when nothing else secures the network. -/
abbrev tlsProtectsTheNetwork : Rule (SecurityStep "exchanges messages with another network function of its PLMN") where
  sources := [⟨"33.501", "13.1.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase tlsProtectsTheNetworkCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("network security is provided by other means", false)], deed := "uses TLS for transport protection", done := true }
  broken := { roles := ["NF"], facts := [("network security is provided by other means", false)], deed := "uses TLS for transport protection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tlsProtectsTheNetwork.watch : Watch tlsProtectsTheNetwork where read := onOccasion "exchanges messages with another network function of its PLMN" tlsProtectsTheNetworkCases

def otherMeansMayReplaceTlsCases : List SecurityCase :=
  [{ who := ["NF"], so := ["network security is provided by other means"], no := ["the PLMN uses token-based authorization"], deeds := ["leaves TLS out"] }]

/-- Where other means secure the network, TLS can be left out, as long as the PLMN does not authorize by tokens. -/
abbrev otherMeansMayReplaceTls : Rule (SecurityStep "exchanges messages with another network function of its PLMN") where
  sources := [⟨"33.501", "13.1.0"⟩, ⟨"33.501", "13.3.2.1"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase otherMeansMayReplaceTlsCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("network security is provided by other means", true), ("the PLMN uses token-based authorization", false)], deed := "leaves TLS out", done := true }
  broken := { roles := ["NF"], facts := [("network security is provided by other means", true), ("the PLMN uses token-based authorization", false)], deed := "leaves TLS out", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherMeansMayReplaceTls.watch : Watch otherMeansMayReplaceTls where read := onOccasion "exchanges messages with another network function of its PLMN" otherMeansMayReplaceTlsCases

def tokensNeedTransportProtectionCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the PLMN uses token-based authorization"], deeds := ["uses protection at the transport layer"] }]

/-- A PLMN that authorizes by tokens protects the transport. -/
abbrev tokensNeedTransportProtection : Rule (SecurityStep "exchanges messages with another network function of its PLMN") where
  sources := [⟨"33.501", "13.3.2.1"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase tokensNeedTransportProtectionCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the PLMN uses token-based authorization", true)], deed := "uses protection at the transport layer", done := true }
  broken := { roles := ["NF"], facts := [("the PLMN uses token-based authorization", true)], deed := "uses protection at the transport layer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokensNeedTransportProtection.watch : Watch tokensNeedTransportProtection where read := onOccasion "exchanges messages with another network function of its PLMN" tokensNeedTransportProtectionCases

/-! ## The SEPP and the functions of its network (33.501 13.1.1) -/

def seppSupportsBothWaysToNameTheTargetCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["supports a TLS wildcard certificate for its domain name", "supports making telescopic FQDNs from the FQDNs of N32-f messages", "supports 3gpp-Sbi-Target-apiRoot to forward requests to the remote PLMN"] }]

/-- For TLS with the functions and the SCPs of its PLMN, the SEPP supports a wildcard certificate with telescopic FQDNs, and the header that carries the apiRoot of the target. -/
abbrev seppSupportsBothWaysToNameTheTarget : Rule (SecurityStep "says what it supports on the service based interfaces") where
  sources := [⟨"33.501", "13.1.1.0"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppSupportsBothWaysToNameTheTargetCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "supports a TLS wildcard certificate for its domain name", done := true }
  broken := { roles := ["SEPP"], deed := "supports a TLS wildcard certificate for its domain name", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppSupportsBothWaysToNameTheTarget.watch : Watch seppSupportsBothWaysToNameTheTarget where read := onOccasion "says what it supports on the service based interfaces" seppSupportsBothWaysToNameTheTargetCases

def foreignFqdnsBecomeTelescopicCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["telescopic FQDNs are used in its PLMN", "the message is an NF discovery response with FQDNs of producers"], deeds := ["makes a telescopic FQDN for each of these FQDNs", "replaces each original FQDN by its telescopic FQDN"] },
   { who := ["SEPP"], so := ["telescopic FQDNs are used in its PLMN", "the message is a subscription with a callback URI"], deeds := ["makes a telescopic FQDN for each of these FQDNs", "replaces each original FQDN by its telescopic FQDN"] },
   { who := ["SEPP"], so := ["telescopic FQDNs are used in its PLMN", "the message creates a PDU session and gives a URI of the V-SMF"], deeds := ["makes a telescopic FQDN for each of these FQDNs", "replaces each original FQDN by its telescopic FQDN"] }]

/-- Where telescopic FQDNs are used, the SEPP makes one for each FQDN in a discovery response, for the callback URI of a subscription, and for the URI of the V-SMF in the creation of a PDU session. It writes them in the place of the original ones. -/
abbrev foreignFqdnsBecomeTelescopic : Rule (SecurityStep "receives over N32-f a message with FQDNs for its PLMN") where
  sources := [⟨"33.501", "13.1.1.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase foreignFqdnsBecomeTelescopicCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("telescopic FQDNs are used in its PLMN", true), ("the message is an NF discovery response with FQDNs of producers", true)], deed := "makes a telescopic FQDN for each of these FQDNs", done := true }
  broken := { roles := ["SEPP"], facts := [("telescopic FQDNs are used in its PLMN", true), ("the message is an NF discovery response with FQDNs of producers", true)], deed := "makes a telescopic FQDN for each of these FQDNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foreignFqdnsBecomeTelescopic.watch : Watch foreignFqdnsBecomeTelescopic where read := onOccasion "receives over N32-f a message with FQDNs for its PLMN" foreignFqdnsBecomeTelescopicCases

def rewrittenMessageGoesToItsTargetCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["telescopic FQDNs are used in its PLMN", "the message is an NF discovery response with FQDNs of producers"], deeds := ["forwards the changed message to the NRF, or to an SCP before it"] },
   { who := ["SEPP"], so := ["telescopic FQDNs are used in its PLMN", "the message is a subscription with a callback URI"], deeds := ["forwards the changed message to the producer, or to an SCP before it"] },
   { who := ["SEPP"], so := ["telescopic FQDNs are used in its PLMN", "the message creates a PDU session and gives a URI of the V-SMF"], deeds := ["forwards the changed message to the target H-SMF, or to an SCP before it"] }]

/-- The message so changed goes on: the discovery response to the NRF, the subscription to the producer, the creation of a PDU session to the H-SMF. The procedure lets an SCP stand before the target. -/
abbrev rewrittenMessageGoesToItsTarget : Rule (SecurityStep "receives over N32-f a message with FQDNs for its PLMN") where
  sources := [⟨"33.501", "13.1.1.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase rewrittenMessageGoesToItsTargetCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("telescopic FQDNs are used in its PLMN", true), ("the message is an NF discovery response with FQDNs of producers", true)], deed := "forwards the changed message to the NRF, or to an SCP before it", done := true }
  broken := { roles := ["SEPP"], facts := [("telescopic FQDNs are used in its PLMN", true), ("the message is an NF discovery response with FQDNs of producers", true)], deed := "forwards the changed message to the NRF, or to an SCP before it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rewrittenMessageGoesToItsTarget.watch : Watch rewrittenMessageGoesToItsTarget where read := onOccasion "receives over N32-f a message with FQDNs for its PLMN" rewrittenMessageGoesToItsTargetCases

def telescopicFqdnHasItsFormCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["makes it of a single label followed by its own domain", "gives the label to this original FQDN alone"] }]

/-- A telescopic FQDN is one label and then the domain of the SEPP, and the label stands for one original FQDN only. -/
abbrev telescopicFqdnHasItsForm : Rule (SecurityStep "makes a telescopic FQDN") where
  sources := [⟨"33.501", "13.1.1.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase telescopicFqdnHasItsFormCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "makes it of a single label followed by its own domain", done := true }
  broken := { roles := ["SEPP"], deed := "makes it of a single label followed by its own domain", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def telescopicFqdnHasItsForm.watch : Watch telescopicFqdnHasItsForm where read := onOccasion "makes a telescopic FQDN" telescopicFqdnHasItsFormCases

def telescopicFqdnIsTheAddressCases : List SecurityCase :=
  [{ who := ["NF", "SCP"], no := ["it uses 3gpp-Sbi-Target-apiRoot with the SEPP"], deeds := ["puts the telescopic FQDN in the request URI"] },
   { who := ["NF", "SCP"], so := ["it uses 3gpp-Sbi-Target-apiRoot with the SEPP"], deeds := ["puts the telescopic FQDN in 3gpp-Sbi-Target-apiRoot"] }]

/-- The function or the SCP puts the telescopic FQDN in the request URI. When it uses 3gpp-Sbi-Target-apiRoot with this SEPP, it puts it in that header. -/
abbrev telescopicFqdnIsTheAddress : Rule (SecurityStep "sends a request to a target of another PLMN whose telescopic FQDN it received") where
  sources := [⟨"33.501", "13.1.1.1"⟩]
  strength := .must
  actors := ["NF", "SCP"]
  applies x := x.inCase telescopicFqdnIsTheAddressCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("it uses 3gpp-Sbi-Target-apiRoot with the SEPP", false)], deed := "puts the telescopic FQDN in the request URI", done := true }
  broken := { roles := ["NF"], facts := [("it uses 3gpp-Sbi-Target-apiRoot with the SEPP", false)], deed := "puts the telescopic FQDN in the request URI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def telescopicFqdnIsTheAddress.watch : Watch telescopicFqdnIsTheAddress where read := onOccasion "sends a request to a target of another PLMN whose telescopic FQDN it received" telescopicFqdnIsTheAddressCases

def seppShowsItsWildcardCertificateCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["authenticates with its wildcard certificate"] }]

/-- The SEPP authenticates to the function or the SCP with its wildcard certificate. -/
abbrev seppShowsItsWildcardCertificate : Rule (SecurityStep "sets up TLS with an NF or an SCP that uses one of its telescopic FQDNs") where
  sources := [⟨"33.501", "13.1.1.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppShowsItsWildcardCertificateCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "authenticates with its wildcard certificate", done := true }
  broken := { roles := ["SEPP"], deed := "authenticates with its wildcard certificate", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppShowsItsWildcardCertificate.watch : Watch seppShowsItsWildcardCertificate where read := onOccasion "sets up TLS with an NF or an SCP that uses one of its telescopic FQDNs" seppShowsItsWildcardCertificateCases

def telescopicFqdnIsUndoneCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the request has a telescopic FQDN"], deeds := ["replaces the telescopic FQDN by the original one", "puts a period for each delimiter of the label", "removes its own suffix"] }]

/-- The SEPP gives the request its original FQDN again: it puts a period for each delimiter in the label, and drops its own suffix. -/
abbrev telescopicFqdnIsUndone : Rule (SecurityStep "receives from an NF or an SCP a request for a target of another PLMN") where
  sources := [⟨"33.501", "13.1.1.1"⟩, ⟨"33.501", "13.2.4.1"⟩, ⟨"33.501", "13.2.4.8"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase telescopicFqdnIsUndoneCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the request has a telescopic FQDN", true)], deed := "replaces the telescopic FQDN by the original one", done := true }
  broken := { roles := ["SEPP"], facts := [("the request has a telescopic FQDN", true)], deed := "replaces the telescopic FQDN by the original one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def telescopicFqdnIsUndone.watch : Watch telescopicFqdnIsUndone where read := onOccasion "receives from an NF or an SCP a request for a target of another PLMN" telescopicFqdnIsUndoneCases

def headerNamesTheTargetCases : List SecurityCase :=
  [{ who := ["NF"], so := ["3gpp-Sbi-Target-apiRoot is used with the SEPP"], deeds := ["gives the target in 3gpp-Sbi-Target-apiRoot"] }]

/-- Where this header is used, the function tells in it the FQDN of the target. -/
abbrev headerNamesTheTarget : Rule (SecurityStep "sends through its SEPP a request for another PLMN") where
  sources := [⟨"33.501", "13.1.1.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase headerNamesTheTargetCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("3gpp-Sbi-Target-apiRoot is used with the SEPP", true)], deed := "gives the target in 3gpp-Sbi-Target-apiRoot", done := true }
  broken := { roles := ["NF"], facts := [("3gpp-Sbi-Target-apiRoot is used with the SEPP", true)], deed := "gives the target in 3gpp-Sbi-Target-apiRoot", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerNamesTheTarget.watch : Watch headerNamesTheTarget where read := onOccasion "sends through its SEPP a request for another PLMN" headerNamesTheTargetCases

def prinsConsumesTheHeaderCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the request has 3gpp-Sbi-Target-apiRoot", "PRINS is used on N32-f"], deeds := ["takes the apiRoot of the protected request from the header", "removes the header before it forwards the request"] }]

/-- With PRINS, the sending SEPP takes from the header the apiRoot for the URI of the protected request, and removes the header before the request goes out. -/
abbrev prinsConsumesTheHeader : Rule (SecurityStep "receives from an NF or an SCP a request for a target of another PLMN") where
  sources := [⟨"33.501", "13.1.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase prinsConsumesTheHeaderCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the request has 3gpp-Sbi-Target-apiRoot", true), ("PRINS is used on N32-f", true)], deed := "takes the apiRoot of the protected request from the header", done := true }
  broken := { roles := ["SEPP"], facts := [("the request has 3gpp-Sbi-Target-apiRoot", true), ("PRINS is used on N32-f", true)], deed := "takes the apiRoot of the protected request from the header", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prinsConsumesTheHeader.watch : Watch prinsConsumesTheHeader where read := onOccasion "receives from an NF or an SCP a request for a target of another PLMN" prinsConsumesTheHeaderCases

def tlsReplacesTheAuthorityCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the request has 3gpp-Sbi-Target-apiRoot", "TLS is used on N32-f"], deeds := ["replaces the authority by the FQDN of the receiving SEPP"] }]

/-- With TLS on N32, the sending SEPP writes the FQDN of the receiving SEPP as the authority before it forwards the request. -/
abbrev tlsReplacesTheAuthority : Rule (SecurityStep "receives from an NF or an SCP a request for a target of another PLMN") where
  sources := [⟨"33.501", "13.1.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase tlsReplacesTheAuthorityCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], facts := [("the request has 3gpp-Sbi-Target-apiRoot", true), ("TLS is used on N32-f", true)], deed := "replaces the authority by the FQDN of the receiving SEPP", done := true }
  broken := { roles := ["SEPP"], facts := [("the request has 3gpp-Sbi-Target-apiRoot", true), ("TLS is used on N32-f", true)], deed := "replaces the authority by the FQDN of the receiving SEPP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tlsReplacesTheAuthority.watch : Watch tlsReplacesTheAuthority where read := onOccasion "receives from an NF or an SCP a request for a target of another PLMN" tlsReplacesTheAuthorityCases

def tlsKeepsTheHeaderCases : List SecurityCase :=
  [{ who := ["SEPP"], so := ["the request has 3gpp-Sbi-Target-apiRoot", "TLS is used on N32-f"], deeds := ["changes 3gpp-Sbi-Target-apiRoot"] }]

/-- With TLS on N32, the sending SEPP does not change the header. -/
abbrev tlsKeepsTheHeader : Rule (SecurityStep "receives from an NF or an SCP a request for a target of another PLMN") where
  sources := [⟨"33.501", "13.1.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase tlsKeepsTheHeaderCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], facts := [("the request has 3gpp-Sbi-Target-apiRoot", true), ("TLS is used on N32-f", true)], deed := "changes 3gpp-Sbi-Target-apiRoot", done := false }
  broken := { roles := ["SEPP"], facts := [("the request has 3gpp-Sbi-Target-apiRoot", true), ("TLS is used on N32-f", true)], deed := "changes 3gpp-Sbi-Target-apiRoot", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tlsKeepsTheHeader.watch : Watch tlsKeepsTheHeader where read := onOccasion "receives from an NF or an SCP a request for a target of another PLMN" tlsKeepsTheHeaderCases

/-! ## Static authorization (33.501 13.3.0) -/

def staticAuthorizationMayBeUsedCases : List SecurityCase :=
  [{ who := ["NF"], no := ["token-based authorization is used"], deeds := ["rests on its local authorization policy alone"] }]

/-- Where no tokens are used, the NRF and the producer can rest on their local policy. -/
abbrev staticAuthorizationMayBeUsed : Rule (SecurityStep "authorizes a consumer of its PLMN") where
  sources := [⟨"33.501", "13.3.0"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase staticAuthorizationMayBeUsedCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("token-based authorization is used", false)], deed := "rests on its local authorization policy alone", done := true }
  broken := { roles := ["NF"], facts := [("token-based authorization is used", false)], deed := "rests on its local authorization policy alone", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staticAuthorizationMayBeUsed.watch : Watch staticAuthorizationMayBeUsed where read := onOccasion "authorizes a consumer of its PLMN" staticAuthorizationMayBeUsedCases

def staticAuthorizationDoesNotReplaceTokensCases : List SecurityCase :=
  [{ who := ["NF"], so := ["token-based authorization is used"], deeds := ["rests on its local authorization policy alone"] }]

/-- Where tokens are used, the local policy does not take their place. -/
abbrev staticAuthorizationDoesNotReplaceTokens : Rule (SecurityStep "authorizes a consumer of its PLMN") where
  sources := [⟨"33.501", "13.3.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase staticAuthorizationDoesNotReplaceTokensCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("token-based authorization is used", true)], deed := "rests on its local authorization policy alone", done := false }
  broken := { roles := ["NF"], facts := [("token-based authorization is used", true)], deed := "rests on its local authorization policy alone", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staticAuthorizationDoesNotReplaceTokens.watch : Watch staticAuthorizationDoesNotReplaceTokens where read := onOccasion "authorizes a consumer of its PLMN" staticAuthorizationDoesNotReplaceTokensCases

def producerChecksItsPolicyCases : List SecurityCase :=
  [{ who := ["NF"], no := ["token-based authorization is used"], deeds := ["checks by its local policy that the consumer is authorized"] }]

/-- Without tokens, the producer checks by its local policy whether the consumer is authorized. -/
abbrev producerChecksItsPolicy : Rule (SecurityStep "receives as producer a service request from a consumer of its PLMN") where
  sources := [⟨"33.501", "13.3.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase producerChecksItsPolicyCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("token-based authorization is used", false)], deed := "checks by its local policy that the consumer is authorized", done := true }
  broken := { roles := ["NF"], facts := [("token-based authorization is used", false)], deed := "checks by its local policy that the consumer is authorized", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerChecksItsPolicy.watch : Watch producerChecksItsPolicy where read := onOccasion "receives as producer a service request from a consumer of its PLMN" producerChecksItsPolicyCases

def authorizedConsumerGetsAccessCases : List SecurityCase :=
  [{ who := ["NF"], so := ["the local policy authorizes the consumer"], no := ["token-based authorization is used"], deeds := ["grants the consumer access to the service API"] }]

/-- A consumer that this policy authorizes gets access to the API of the service. -/
abbrev authorizedConsumerGetsAccess : Rule (SecurityStep "receives as producer a service request from a consumer of its PLMN") where
  sources := [⟨"33.501", "13.3.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase authorizedConsumerGetsAccessCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the local policy authorizes the consumer", true), ("token-based authorization is used", false)], deed := "grants the consumer access to the service API", done := true }
  broken := { roles := ["NF"], facts := [("the local policy authorizes the consumer", true), ("token-based authorization is used", false)], deed := "grants the consumer access to the service API", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizedConsumerGetsAccess.watch : Watch authorizedConsumerGetsAccess where read := onOccasion "receives as producer a service request from a consumer of its PLMN" authorizedConsumerGetsAccessCases

def unauthorizedConsumerGetsNoAccessCases : List SecurityCase :=
  [{ who := ["NF"], no := ["token-based authorization is used", "the local policy authorizes the consumer"], deeds := ["grants the consumer access to the service API"] }]

/-- A consumer that it does not authorize gets none. -/
abbrev unauthorizedConsumerGetsNoAccess : Rule (SecurityStep "receives as producer a service request from a consumer of its PLMN") where
  sources := [⟨"33.501", "13.3.0"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase unauthorizedConsumerGetsNoAccessCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("token-based authorization is used", false), ("the local policy authorizes the consumer", false)], deed := "grants the consumer access to the service API", done := false }
  broken := { roles := ["NF"], facts := [("token-based authorization is used", false), ("the local policy authorizes the consumer", false)], deed := "grants the consumer access to the service API", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedConsumerGetsNoAccess.watch : Watch unauthorizedConsumerGetsNoAccess where read := onOccasion "receives as producer a service request from a consumer of its PLMN" unauthorizedConsumerGetsNoAccessCases

def nrfDecidesOnTheFunctionCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["decides whether the NF is authorized to perform discovery", "decides whether the NF is authorized to perform registration"] }]

/-- Once the two are authenticated, the NRF decides whether the function may discover and register. -/
abbrev nrfDecidesOnTheFunction : Rule (SecurityStep "has authenticated an NF with success") where
  sources := [⟨"33.501", "13.3.1.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfDecidesOnTheFunctionCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "decides whether the NF is authorized to perform discovery", done := true }
  broken := { roles := ["NRF"], deed := "decides whether the NF is authorized to perform discovery", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfDecidesOnTheFunction.watch : Watch nrfDecidesOnTheFunction where read := onOccasion "has authenticated an NF with success" nrfDecidesOnTheFunctionCases

def nrfAuthorizesTheDiscoveryCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["checks that the authorization parameters in the profile of the producer allow the consumer"] },
   { who := ["NRF"], no := ["the consumer is in another PLMN"], deeds := ["authorizes by the profile of the expected NF and the type of the consumer"] },
   { who := ["NRF"], so := ["the consumer is in another PLMN", "it is the NRF of the producer"], deeds := ["authorizes by the profile of the expected NF, the type of the consumer and the serving network ID"] }]

/-- The NRF checks that the authorization parameters in the profile of the producer let this consumer discover it. It decides on the profile of what is looked for and on the type of the consumer; the NRF of the producer, when roaming, also on the serving network. -/
abbrev nrfAuthorizesTheDiscovery : Rule (SecurityStep "receives a discovery request from a consumer that is authenticated") where
  sources := [⟨"33.501", "13.3.0"⟩, ⟨"33.501", "13.3.1.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase nrfAuthorizesTheDiscoveryCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "checks that the authorization parameters in the profile of the producer allow the consumer", done := true }
  broken := { roles := ["NRF"], deed := "checks that the authorization parameters in the profile of the producer allow the consumer", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfAuthorizesTheDiscovery.watch : Watch nrfAuthorizesTheDiscovery where read := onOccasion "receives a discovery request from a consumer that is authenticated" nrfAuthorizesTheDiscoveryCases

def onlyAllowedProducersAreReturnedCases : List SecurityCase :=
  [{ who := ["NRF"], deeds := ["returns information on a producer instance that the consumer may not discover"] }]

/-- Its answer tells nothing of a producer that this consumer may not discover. -/
abbrev onlyAllowedProducersAreReturned : Rule (SecurityStep "receives a discovery request from a consumer that is authenticated") where
  sources := [⟨"33.501", "13.3.1.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase onlyAllowedProducersAreReturnedCases
  demands x := x.done = false
  respected := { roles := ["NRF"], deed := "returns information on a producer instance that the consumer may not discover", done := false }
  broken := { roles := ["NRF"], deed := "returns information on a producer instance that the consumer may not discover", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyAllowedProducersAreReturned.watch : Watch onlyAllowedProducersAreReturned where read := onOccasion "receives a discovery request from a consumer that is authenticated" onlyAllowedProducersAreReturnedCases

def refusedDiscoveryIsHandledCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the consumer is not allowed to discover the expected NF instances"], deeds := ["supports the error handling for it"] }]

/-- The NRF can handle the error of a consumer that is not allowed to discover the instances expected. -/
abbrev refusedDiscoveryIsHandled : Rule (SecurityStep "receives a discovery request from a consumer that is authenticated") where
  sources := [⟨"33.501", "13.3.1.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.inCase refusedDiscoveryIsHandledCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the consumer is not allowed to discover the expected NF instances", true)], deed := "supports the error handling for it", done := true }
  broken := { roles := ["NRF"], facts := [("the consumer is not allowed to discover the expected NF instances", true)], deed := "supports the error handling for it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedDiscoveryIsHandled.watch : Watch refusedDiscoveryIsHandled where read := onOccasion "receives a discovery request from a consumer that is authenticated" refusedDiscoveryIsHandledCases

def refusedDiscoveryMayBeAnsweredCases : List SecurityCase :=
  [{ who := ["NRF"], so := ["the consumer is not allowed to discover the expected NF instances"], deeds := ["sends back an error message"] }]

/-- It can then answer with an error message. -/
abbrev refusedDiscoveryMayBeAnswered : Rule (SecurityStep "receives a discovery request from a consumer that is authenticated") where
  sources := [⟨"33.501", "13.3.1.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.inCase refusedDiscoveryMayBeAnsweredCases
  demands x := x.done = true
  respected := { roles := ["NRF"], facts := [("the consumer is not allowed to discover the expected NF instances", true)], deed := "sends back an error message", done := true }
  broken := { roles := ["NRF"], facts := [("the consumer is not allowed to discover the expected NF instances", true)], deed := "sends back an error message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedDiscoveryMayBeAnswered.watch : Watch refusedDiscoveryMayBeAnswered where read := onOccasion "receives a discovery request from a consumer that is authenticated" refusedDiscoveryMayBeAnsweredCases

def unauthenticatedPeerIsHandledCases : List SecurityCase :=
  [{ who := ["NRF", "NF"], deeds := ["supports the error handling for it"] }]

/-- The receiver, an NRF or another function, can handle this error. -/
abbrev unauthenticatedPeerIsHandled : Rule (SecurityStep "receives a message from an NF or an NRF that is not authenticated") where
  sources := [⟨"33.501", "13.3.1.3"⟩, ⟨"33.501", "13.3.2.4"⟩]
  strength := .must
  actors := ["NRF", "NF"]
  applies x := x.inCase unauthenticatedPeerIsHandledCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "supports the error handling for it", done := true }
  broken := { roles := ["NRF"], deed := "supports the error handling for it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthenticatedPeerIsHandled.watch : Watch unauthenticatedPeerIsHandled where read := onOccasion "receives a message from an NF or an NRF that is not authenticated" unauthenticatedPeerIsHandledCases

def unauthenticatedPeerMayBeAnsweredCases : List SecurityCase :=
  [{ who := ["NRF", "NF"], deeds := ["sends back an error message"] }]

/-- It can answer with an error message. -/
abbrev unauthenticatedPeerMayBeAnswered : Rule (SecurityStep "receives a message from an NF or an NRF that is not authenticated") where
  sources := [⟨"33.501", "13.3.1.3"⟩, ⟨"33.501", "13.3.2.4"⟩]
  strength := .may
  actors := ["NRF", "NF"]
  applies x := x.inCase unauthenticatedPeerMayBeAnsweredCases
  demands x := x.done = true
  respected := { roles := ["NRF"], deed := "sends back an error message", done := true }
  broken := { roles := ["NRF"], deed := "sends back an error message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthenticatedPeerMayBeAnswered.watch : Watch unauthenticatedPeerMayBeAnswered where read := onOccasion "receives a message from an NF or an NRF that is not authenticated" unauthenticatedPeerMayBeAnsweredCases

def nrfServicesMayGoWithoutTokensCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["uses an OAuth 2.0 access token"] },
   { who := ["NF"], deeds := ["goes without an OAuth 2.0 access token"] }]

/-- For these two services of the NRF, a token is optional: a function can use one, or none. -/
abbrev nrfServicesMayGoWithoutTokens : Rule (SecurityStep "consumes the management or the discovery service of the NRF") where
  sources := [⟨"33.501", "13.3.1.3"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase nrfServicesMayGoWithoutTokensCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "uses an OAuth 2.0 access token", done := true }
  broken := { roles := ["NF"], deed := "uses an OAuth 2.0 access token", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfServicesMayGoWithoutTokens.watch : Watch nrfServicesMayGoWithoutTokens where read := onOccasion "consumes the management or the discovery service of the NRF" nrfServicesMayGoWithoutTokensCases

/-! ## Who authenticates whom (33.501 13.3.1 to 13.3.7) -/

def peersAuthenticateAtTheTransportCases : List SecurityCase :=
  [{ who := ["NF", "NRF", "SCP", "SEPP"], so := ["the PLMN uses protection at the transport layer"], no := ["the two are an SCP and an NF that are co-located"], deeds := ["uses the authentication that the transport layer protection provides"] }]

/-- Where the PLMN protects the transport, this protection authenticates the peers: an NF and the NRF, two NFs, a SEPP with an NF or an SCP, an SCP with an NF or another SCP. An SCP and an NF at one place are another case. The text on the SEPP and the SCP stands at the end of 13.3.4. -/
abbrev peersAuthenticateAtTheTransport : Rule (SecurityStep "authenticates a peer of its PLMN that it reaches directly") where
  sources := [⟨"33.501", "13.3.1.1"⟩, ⟨"33.501", "13.3.2.1"⟩, ⟨"33.501", "13.3.3"⟩, ⟨"33.501", "13.3.4"⟩, ⟨"33.501", "13.3.6"⟩, ⟨"33.501", "13.3.7"⟩]
  strength := .must
  actors := ["NF", "NRF", "SCP", "SEPP"]
  applies x := x.inCase peersAuthenticateAtTheTransportCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the PLMN uses protection at the transport layer", true), ("the two are an SCP and an NF that are co-located", false)], deed := "uses the authentication that the transport layer protection provides", done := true }
  broken := { roles := ["NF"], facts := [("the PLMN uses protection at the transport layer", true), ("the two are an SCP and an NF that are co-located", false)], deed := "uses the authentication that the transport layer protection provides", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peersAuthenticateAtTheTransport.watch : Watch peersAuthenticateAtTheTransport where read := onOccasion "authenticates a peer of its PLMN that it reaches directly" peersAuthenticateAtTheTransportCases

def authenticationMayBeImplicitCases : List SecurityCase :=
  [{ who := ["NF", "NRF", "SCP", "SEPP"], no := ["the PLMN uses protection at the transport layer"], deeds := ["takes the authentication as implicit by NDS/IP or physical security"] }]

/-- Where it does not, NDS/IP or physical security can stand for the authentication. -/
abbrev authenticationMayBeImplicit : Rule (SecurityStep "authenticates a peer of its PLMN that it reaches directly") where
  sources := [⟨"33.501", "13.3.1.1"⟩, ⟨"33.501", "13.3.2.1"⟩, ⟨"33.501", "13.3.3"⟩, ⟨"33.501", "13.3.4"⟩, ⟨"33.501", "13.3.6"⟩, ⟨"33.501", "13.3.7"⟩]
  strength := .may
  actors := ["NF", "NRF", "SCP", "SEPP"]
  applies x := x.inCase authenticationMayBeImplicitCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("the PLMN uses protection at the transport layer", false)], deed := "takes the authentication as implicit by NDS/IP or physical security", done := true }
  broken := { roles := ["NF"], facts := [("the PLMN uses protection at the transport layer", false)], deed := "takes the authentication as implicit by NDS/IP or physical security", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationMayBeImplicit.watch : Watch authenticationMayBeImplicit where read := onOccasion "authenticates a peer of its PLMN that it reaches directly" authenticationMayBeImplicitCases

def implicitAuthenticationHasItsCaseCases : List SecurityCase :=
  [{ who := ["NF", "NRF", "SCP", "SEPP"], so := ["the PLMN uses protection at the transport layer"], no := ["the two are an SCP and an NF that are co-located"], deeds := ["takes the authentication as implicit by NDS/IP or physical security"] }]

/-- Where the PLMN protects the transport, NDS/IP or physical security is not taken for the authentication. -/
abbrev implicitAuthenticationHasItsCase : Rule (SecurityStep "authenticates a peer of its PLMN that it reaches directly") where
  sources := [⟨"33.501", "13.3.1.1"⟩, ⟨"33.501", "13.3.2.1"⟩, ⟨"33.501", "13.3.3"⟩, ⟨"33.501", "13.3.4"⟩, ⟨"33.501", "13.3.6"⟩, ⟨"33.501", "13.3.7"⟩]
  strength := .must
  actors := ["NF", "NRF", "SCP", "SEPP"]
  applies x := x.inCase implicitAuthenticationHasItsCaseCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("the PLMN uses protection at the transport layer", true), ("the two are an SCP and an NF that are co-located", false)], deed := "takes the authentication as implicit by NDS/IP or physical security", done := false }
  broken := { roles := ["NF"], facts := [("the PLMN uses protection at the transport layer", true), ("the two are an SCP and an NF that are co-located", false)], deed := "takes the authentication as implicit by NDS/IP or physical security", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def implicitAuthenticationHasItsCase.watch : Watch implicitAuthenticationHasItsCase where read := onOccasion "authenticates a peer of its PLMN that it reaches directly" implicitAuthenticationHasItsCaseCases

def colocationMayAuthenticateCases : List SecurityCase :=
  [{ who := ["SCP", "NF"], so := ["the two are an SCP and an NF that are co-located"], deeds := ["takes the authentication as implicit by co-location"] }]

/-- An SCP and an NF at one place can take their authentication as implicit. -/
abbrev colocationMayAuthenticate : Rule (SecurityStep "authenticates a peer of its PLMN that it reaches directly") where
  sources := [⟨"33.501", "13.3.6"⟩]
  strength := .may
  actors := ["SCP", "NF"]
  applies x := x.inCase colocationMayAuthenticateCases
  demands x := x.done = true
  respected := { roles := ["SCP"], facts := [("the two are an SCP and an NF that are co-located", true)], deed := "takes the authentication as implicit by co-location", done := true }
  broken := { roles := ["SCP"], facts := [("the two are an SCP and an NF that are co-located", true)], deed := "takes the authentication as implicit by co-location", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def colocationMayAuthenticate.watch : Watch colocationMayAuthenticate where read := onOccasion "authenticates a peer of its PLMN that it reaches directly" colocationMayAuthenticateCases

def colocationIsNeededForThatCases : List SecurityCase :=
  [{ who := ["SCP", "NF"], no := ["the two are an SCP and an NF that are co-located"], deeds := ["takes the authentication as implicit by co-location"] }]

/-- Peers that do not stand at one place do not. -/
abbrev colocationIsNeededForThat : Rule (SecurityStep "authenticates a peer of its PLMN that it reaches directly") where
  sources := [⟨"33.501", "13.3.6"⟩]
  strength := .must
  actors := ["SCP", "NF"]
  applies x := x.inCase colocationIsNeededForThatCases
  demands x := x.done = false
  respected := { roles := ["SCP"], facts := [("the two are an SCP and an NF that are co-located", false)], deed := "takes the authentication as implicit by co-location", done := false }
  broken := { roles := ["SCP"], facts := [("the two are an SCP and an NF that are co-located", false)], deed := "takes the authentication as implicit by co-location", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def colocationIsNeededForThat.watch : Watch colocationIsNeededForThat where read := onOccasion "authenticates a peer of its PLMN that it reaches directly" colocationIsNeededForThatCases

def nrfAndFunctionsAuthenticateCases : List SecurityCase :=
  [{ who := ["NF", "NRF"], deeds := ["authenticates the other side"] }]

/-- The NRF and the function authenticate each other for a discovery, a registration and a token request. -/
abbrev nrfAndFunctionsAuthenticate : Rule (SecurityStep "takes part in a discovery, a registration or a token request between an NF and the NRF") where
  sources := [⟨"33.501", "13.3.1.1"⟩]
  strength := .must
  actors := ["NF", "NRF"]
  applies x := x.inCase nrfAndFunctionsAuthenticateCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "authenticates the other side", done := true }
  broken := { roles := ["NF"], deed := "authenticates the other side", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfAndFunctionsAuthenticate.watch : Watch nrfAndFunctionsAuthenticate where read := onOccasion "takes part in a discovery, a registration or a token request between an NF and the NRF" nrfAndFunctionsAuthenticateCases

def indirectPeersOfTheNrfAuthenticateCases : List SecurityCase :=
  [{ who := ["NF", "NRF"], deeds := ["uses mutual authentication by the transport layer, a client credentials assertion, or the authentication of each hop"] }]

/-- With an SCP between them, there are three ways: both sides by the transport layer, a client credentials assertion, or trust in the authentication of each hop. -/
abbrev indirectPeersOfTheNrfAuthenticate : Rule (SecurityStep "authenticates between an NF and the NRF in indirect communication") where
  sources := [⟨"33.501", "13.3.1.2"⟩]
  strength := .must
  actors := ["NF", "NRF"]
  applies x := x.inCase indirectPeersOfTheNrfAuthenticateCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "uses mutual authentication by the transport layer, a client credentials assertion, or the authentication of each hop", done := true }
  broken := { roles := ["NF"], deed := "uses mutual authentication by the transport layer, a client credentials assertion, or the authentication of each hop", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectPeersOfTheNrfAuthenticate.watch : Watch indirectPeersOfTheNrfAuthenticate where read := onOccasion "authenticates between an NF and the NRF in indirect communication" indirectPeersOfTheNrfAuthenticateCases

def indirectFunctionsRelyOnEachHopCases : List SecurityCase :=
  [{ who := ["NF"], deeds := ["relies on the authentication between each of the two and the SCP"] }]

/-- With an SCP between them, consumer and producer rely on the authentication of each of them with the SCP, by the transport layer, NDS/IP or physical security. -/
abbrev indirectFunctionsRelyOnEachHop : Rule (SecurityStep "authenticates between a consumer and a producer in indirect communication") where
  sources := [⟨"33.501", "13.3.2.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase indirectFunctionsRelyOnEachHopCases
  demands x := x.done = true
  respected := { roles := ["NF"], deed := "relies on the authentication between each of the two and the SCP", done := true }
  broken := { roles := ["NF"], deed := "relies on the authentication between each of the two and the SCP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectFunctionsRelyOnEachHop.watch : Watch indirectFunctionsRelyOnEachHop where read := onOccasion "authenticates between a consumer and a producer in indirect communication" indirectFunctionsRelyOnEachHopCases

def assertionAddsAuthenticationCases : List SecurityCase :=
  [{ who := ["NF"], so := ["it is the producer", "additional authentication of the consumer is required"], deeds := ["authenticates the consumer by its client credentials assertion"] }]

/-- A producer that needs more authenticates the consumer at the application layer by its client credentials assertion. -/
abbrev assertionAddsAuthentication : Rule (SecurityStep "authenticates between a consumer and a producer in indirect communication") where
  sources := [⟨"33.501", "13.3.2.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase assertionAddsAuthenticationCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("it is the producer", true), ("additional authentication of the consumer is required", true)], deed := "authenticates the consumer by its client credentials assertion", done := true }
  broken := { roles := ["NF"], facts := [("it is the producer", true), ("additional authentication of the consumer is required", true)], deed := "authenticates the consumer by its client credentials assertion", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionAddsAuthentication.watch : Watch assertionAddsAuthentication where read := onOccasion "authenticates between a consumer and a producer in indirect communication" assertionAddsAuthenticationCases

def assertionIsOptionalCases : List SecurityCase :=
  [{ who := ["NF"], so := ["it is the producer", "the policy of the operator has client credentials assertions used"], deeds := ["authenticates the consumer by its client credentials assertion"] }]

/-- This authentication is optional, where the policy of the operator has it. -/
abbrev assertionIsOptional : Rule (SecurityStep "authenticates between a consumer and a producer in indirect communication") where
  sources := [⟨"33.501", "13.3.2.2"⟩]
  strength := .may
  actors := ["NF"]
  applies x := x.inCase assertionIsOptionalCases
  demands x := x.done = true
  respected := { roles := ["NF"], facts := [("it is the producer", true), ("the policy of the operator has client credentials assertions used", true)], deed := "authenticates the consumer by its client credentials assertion", done := true }
  broken := { roles := ["NF"], facts := [("it is the producer", true), ("the policy of the operator has client credentials assertions used", true)], deed := "authenticates the consumer by its client credentials assertion", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionIsOptional.watch : Watch assertionIsOptional where read := onOccasion "authenticates between a consumer and a producer in indirect communication" assertionIsOptionalCases

def assertionFollowsThePolicyCases : List SecurityCase :=
  [{ who := ["NF"], so := ["it is the producer"], no := ["the policy of the operator has client credentials assertions used", "additional authentication of the consumer is required"], deeds := ["authenticates the consumer by its client credentials assertion"] }]

/-- Without such a policy it is not used. -/
abbrev assertionFollowsThePolicy : Rule (SecurityStep "authenticates between a consumer and a producer in indirect communication") where
  sources := [⟨"33.501", "13.3.2.2"⟩]
  strength := .must
  actors := ["NF"]
  applies x := x.inCase assertionFollowsThePolicyCases
  demands x := x.done = false
  respected := { roles := ["NF"], facts := [("it is the producer", true), ("the policy of the operator has client credentials assertions used", false), ("additional authentication of the consumer is required", false)], deed := "authenticates the consumer by its client credentials assertion", done := false }
  broken := { roles := ["NF"], facts := [("it is the producer", true), ("the policy of the operator has client credentials assertions used", false), ("additional authentication of the consumer is required", false)], deed := "authenticates the consumer by its client credentials assertion", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionFollowsThePolicy.watch : Watch assertionFollowsThePolicy where read := onOccasion "authenticates between a consumer and a producer in indirect communication" assertionFollowsThePolicyCases

def unauthenticatedPeersAreNotServedCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["forwards a message of the NF to another PLMN", "forwards a message from another PLMN to the NF", "forwards a request between itself and the SCP"] },
   { who := ["SCP"], deeds := ["forwards a request between itself and the SEPP", "exchanges service layer messages with the NF", "exchanges service layer messages with the other SCP"] },
   { who := ["NF"], deeds := ["exchanges service layer messages with the SCP"] }]

/-- Before the mutual authentication, a SEPP forwards nothing from an NF to another PLMN or from there to the NF, a SEPP and an SCP forward no request to each other, and an SCP exchanges no message of the service layer with an NF or an SCP. -/
abbrev unauthenticatedPeersAreNotServed : Rule (SecurityStep "has a message to pass between two nodes, one of which it has not authenticated mutually") where
  sources := [⟨"33.501", "13.3.3"⟩, ⟨"33.501", "13.3.4"⟩, ⟨"33.501", "13.3.6"⟩, ⟨"33.501", "13.3.7"⟩]
  strength := .must
  actors := ["SEPP", "SCP", "NF"]
  applies x := x.inCase unauthenticatedPeersAreNotServedCases
  demands x := x.done = false
  respected := { roles := ["SEPP"], deed := "forwards a message of the NF to another PLMN", done := false }
  broken := { roles := ["SEPP"], deed := "forwards a message of the NF to another PLMN", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthenticatedPeersAreNotServed.watch : Watch unauthenticatedPeersAreNotServed where read := onOccasion "has a message to pass between two nodes, one of which it has not authenticated mutually" unauthenticatedPeersAreNotServedCases

def seppsAuthenticateByTheirOwnClauseCases : List SecurityCase :=
  [{ who := ["SEPP"], deeds := ["applies clause 13.2"] }]

/-- Between SEPPs of two PLMNs, authentication and authorization are those of 13.2. -/
abbrev seppsAuthenticateByTheirOwnClause : Rule (SecurityStep "authenticates and authorizes a SEPP of another PLMN") where
  sources := [⟨"33.501", "13.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.inCase seppsAuthenticateByTheirOwnClauseCases
  demands x := x.done = true
  respected := { roles := ["SEPP"], deed := "applies clause 13.2", done := true }
  broken := { roles := ["SEPP"], deed := "applies clause 13.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppsAuthenticateByTheirOwnClause.watch : Watch seppsAuthenticateByTheirOwnClause where read := onOccasion "authenticates and authorizes a SEPP of another PLMN" seppsAuthenticateByTheirOwnClauseCases

def scpAuthorizationIsLocalCases : List SecurityCase :=
  [{ who := ["SCP", "NF"], deeds := ["decides by its local authorization policy"] }]

/-- Between an SCP and a function, and between two SCPs, the local policy authorizes. -/
abbrev scpAuthorizationIsLocal : Rule (SecurityStep "authorizes a peer across the interface of an SCP") where
  sources := [⟨"33.501", "13.3.6"⟩, ⟨"33.501", "13.3.7"⟩]
  strength := .must
  actors := ["SCP", "NF"]
  applies x := x.inCase scpAuthorizationIsLocalCases
  demands x := x.done = true
  respected := { roles := ["SCP"], deed := "decides by its local authorization policy", done := true }
  broken := { roles := ["SCP"], deed := "decides by its local authorization policy", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpAuthorizationIsLocal.watch : Watch scpAuthorizationIsLocal where read := onOccasion "authorizes a peer across the interface of an SCP" scpAuthorizationIsLocalCases

end FiveG.Security
