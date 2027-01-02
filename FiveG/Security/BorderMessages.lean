import FiveG.Security.SchemeComputations
import FiveG.Sbi.Routing
import FiveG.Nrf.Node

/-! What the messages between two SEPPs show of 33.501 13.2 and 13.5: the negotiation over N32-c, the messages of N32-f under PRINS; and the keys and nonces of N32-f, computed.
33.501 gives no syntax. The names of the resources and of the JSON members are those of 29.573. What a SEPP does beside its messages is in `BorderConnections.lean` and `PrinsMessages.lean`. -/
namespace FiveG.Security
open FiveG.NrRlc (Octets)
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt)

/-! ## The negotiation over N32-c -/

/-- A SEPP sends this custom operation of the handshake, or answers it with success. -/
def onHandshake {a : String} (x : About a) (operation : String) : Bool :=
  x.kind == .sepp && x.sent.request.method == "POST" && x.sent.request.path.contains "n32c-handshake" && x.sent.request.path.getLast? == some operation && (x.sent.isRequest || x.sent.status == 200)
def bodyOf {a : String} (x : About a) : Json := (Json.read x.sent.body).getD .null
def askedBodyOf {a : String} (x : About a) : Json := (Json.read x.sent.request.body).getD .null
/-- The texts of an array of the JSON value. -/
def textsAt (j : Json) (name : String) : List String := (elementsAt j name).filterMap Json.string?

/-- A POST request between two SEPPs, and its answer. -/
def seppAsks (path : List String) (body : String) : SbiSent :=
  { sender := aSepp, next := some farSepp, request := { method := "POST", path := path, query := none, headers := [("host", farSepp.fqdn), ("content-type", "application/json")], body := ascii body } }
def seppAnswers (path : List String) (asked body : String) : SbiSent :=
  { seppAsks path asked with sender := farSepp, next := some aSepp, response := some { status := 200, headers := [("content-type", "application/json")], body := ascii body } }
def capabilityPath : List String := ["n32c-handshake", "v1", "exchange-capability"]
def parameterPath : List String := ["n32c-handshake", "v1", "exchange-params"]
def forwardPath : List String := ["n32f-forward", "v1", "n32f-process"]

/-- The request of the SEPP that starts the negotiation lists the mechanisms that it supports, one or more. Their order is its own preference, which the message alone does not show to be right. -/
abbrev capabilityRequestListsTheMechanisms : Rule (About "mechanisms offered for N32-f") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := onHandshake x "exchange-capability" = true ∧ x.sent.isRequest = true
  demands x := textsAt (bodyOf x) "supportedSecCapabilityList" ≠ []
  respected := { sent := seppAsks capabilityPath "{\"sender\":\"sepp1.example.com\",\"supportedSecCapabilityList\":[\"PRINS\",\"TLS\"]}" }
  broken := { sent := seppAsks capabilityPath "{\"sender\":\"sepp1.example.com\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityRequestListsTheMechanisms.watch : Watch capabilityRequestListsTheMechanisms where read := about "mechanisms offered for N32-f"

/-- The answer has one mechanism, and it is among those of the request. -/
abbrev capabilityAnswerSelectsOne : Rule (About "mechanism selected for N32-f") where
  sources := [⟨"33.501", "13.5"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := onHandshake x "exchange-capability" = true ∧ x.sent.isRequest = false
  demands x := ∃ m ∈ textAt (bodyOf x) "selectedSecCapability", m ∈ textsAt (askedBodyOf x) "supportedSecCapabilityList"
  respected := { sent := seppAnswers capabilityPath "{\"sender\":\"sepp1.example.com\",\"supportedSecCapabilityList\":[\"PRINS\",\"TLS\"]}" "{\"sender\":\"sepp.example.org\",\"selectedSecCapability\":\"PRINS\"}" }
  broken := { sent := seppAnswers capabilityPath "{\"sender\":\"sepp1.example.com\",\"supportedSecCapabilityList\":[\"TLS\"]}" "{\"sender\":\"sepp.example.org\",\"selectedSecCapability\":\"PRINS\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilityAnswerSelectsOne.watch : Watch capabilityAnswerSelectsOne where read := about "mechanism selected for N32-f"

/-- A Security Parameter Exchange Request that offers cipher suites has one at least, and the N32-f context ID of its sender. -/
abbrev suiteRequestHasItsContext : Rule (About "cipher suites offered for N32-f") where
  sources := [⟨"33.501", "13.2.2.2"⟩, ⟨"33.501", "13.2.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := onHandshake x "exchange-params" = true ∧ x.sent.isRequest = true ∧ (bodyOf x).has "jweCipherSuiteList" = true
  demands x := textsAt (bodyOf x) "jweCipherSuiteList" ≠ [] ∧ (textAt (bodyOf x) "n32fContextId").any (· != "") = true
  respected := { sent := seppAsks parameterPath "{\"n32fContextId\":\"0600AD1855BD6007\",\"jweCipherSuiteList\":[\"A256GCM\",\"A128GCM\"]}" }
  broken := { sent := seppAsks parameterPath "{\"jweCipherSuiteList\":[\"A256GCM\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suiteRequestHasItsContext.watch : Watch suiteRequestHasItsContext where read := about "cipher suites offered for N32-f"

/-- The answer has one of the cipher suites of the request, and the N32-f context ID of the SEPP that answers. -/
abbrev suiteAnswerSelectsOne : Rule (About "cipher suite selected for N32-f") where
  sources := [⟨"33.501", "13.2.2.2"⟩, ⟨"33.501", "13.2.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := onHandshake x "exchange-params" = true ∧ x.sent.isRequest = false ∧ (askedBodyOf x).has "jweCipherSuiteList" = true
  demands x := (∃ s ∈ textAt (bodyOf x) "selectedJweCipherSuite", s ∈ textsAt (askedBodyOf x) "jweCipherSuiteList") ∧ (textAt (bodyOf x) "n32fContextId").any (· != "") = true
  respected := { sent := seppAnswers parameterPath "{\"n32fContextId\":\"0600AD1855BD6007\",\"jweCipherSuiteList\":[\"A256GCM\",\"A128GCM\"]}" "{\"n32fContextId\":\"0600AD1855BD6008\",\"selectedJweCipherSuite\":\"A128GCM\"}" }
  broken := { sent := seppAnswers parameterPath "{\"n32fContextId\":\"0600AD1855BD6007\",\"jweCipherSuiteList\":[\"A256GCM\",\"A128GCM\"]}" "{\"n32fContextId\":\"0600AD1855BD6008\",\"selectedJweCipherSuite\":\"A192GCM\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suiteAnswerSelectsOne.watch : Watch suiteAnswerSelectsOne where read := about "cipher suite selected for N32-f"

/-! ## The messages of N32-f -/

/-- The JWE object of a message under PRINS, from a SEPP: `reformattedData` of a request or of an answer. -/
def jweIn (body : Json) : Json := (body.values "reformattedData").headD .null
def underPrins {a : String} (x : About a) : Bool := x.kind == .sepp && x.sent.request.path.getLast? == some "n32f-process" && (bodyOf x).has "reformattedData"
/-- The JSON value that a member has in base64url. -/
def decodedAt (j : Json) (name : String) : Json := ((textAt j name).bind fun t => Json.read (unbase64 t.toList)).getD .null
/-- A parameter of the JOSE header, in its protected part or in one of the others. -/
def joseParameter (jwe : Json) (name : String) : Option String :=
  (textAt (decodedAt jwe "protected") name).or ((textAt ((jwe.values "unprotected").headD .null) name).or (textAt ((jwe.values "header").headD .null) name))
/-- dataToIntegrityProtect: the additional authenticated data. -/
def clearPart (body : Json) : Json := decodedAt (jweIn body) "aad"
def metadataIn (body : Json) : Json := ((clearPart body).values "metaData").headD .null

/-- The JWE object is in the flattened form: one ciphertext, with the additional data, the IV and the tag beside it. Its alg is dir, and enc names the algorithm. -/
abbrev jweShowsItsForm : Rule (About "form of the JWE object on N32-f") where
  sources := [⟨"33.501", "13.2.4.4.0"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := underPrins x = true
  demands x := (∀ n ∈ ["aad", "iv", "ciphertext", "tag"], (textAt (jweIn (bodyOf x)) n).isSome = true) ∧ joseParameter (jweIn (bodyOf x)) "alg" = some "dir" ∧ (joseParameter (jweIn (bodyOf x)) "enc").isSome = true ∧ (jweIn (bodyOf x)).has "recipients" = false
  respected := { sent := seppAsks forwardPath "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9LCJyZXF1ZXN0TGluZSI6eyJtZXRob2QiOiJHRVQiLCJzY2hlbWUiOiJodHRwcyIsImF1dGhvcml0eSI6InVkbS5leGFtcGxlLm9yZyIsInBhdGgiOiIvbnVkbS1zZG0vdjIiLCJwcm90b2NvbFZlcnNpb24iOiIyIn19\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" }
  broken := { sent := seppAsks forwardPath "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJBMjU2S1ciLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9LCJyZXF1ZXN0TGluZSI6eyJtZXRob2QiOiJHRVQiLCJzY2hlbWUiOiJodHRwcyIsImF1dGhvcml0eSI6InVkbS5leGFtcGxlLm9yZyIsInBhdGgiOiIvbnVkbS1zZG0vdjIiLCJwcm90b2NvbFZlcnNpb24iOiIyIn19\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jweShowsItsForm.watch : Watch jweShowsItsForm where read := about "form of the JWE object on N32-f"

/-- The metadata have the N32-f message ID, the authorizedIPX ID even when no intermediary may change the message, and the N32-f context ID. -/
abbrev metadataShowTheirElements : Rule (About "metadata on N32-f") where
  sources := [⟨"33.501", "13.2.4.2"⟩, ⟨"33.501", "13.2.4.3.1.2"⟩, ⟨"33.501", "13.2.2.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := underPrins x = true
  demands x := ∀ n ∈ ["messageId", "authorizedIpxId", "n32fContextId"], (metadataIn (bodyOf x)).has n = true
  respected := { sent := seppAsks forwardPath "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9LCJyZXF1ZXN0TGluZSI6eyJtZXRob2QiOiJHRVQiLCJzY2hlbWUiOiJodHRwcyIsImF1dGhvcml0eSI6InVkbS5leGFtcGxlLm9yZyIsInBhdGgiOiIvbnVkbS1zZG0vdjIiLCJwcm90b2NvbFZlcnNpb24iOiIyIn19\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" }
  broken := { sent := seppAsks forwardPath "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIn0sInJlcXVlc3RMaW5lIjp7Im1ldGhvZCI6IkdFVCIsInNjaGVtZSI6Imh0dHBzIiwiYXV0aG9yaXR5IjoidWRtLmV4YW1wbGUub3JnIiwicGF0aCI6Ii9udWRtLXNkbS92MiIsInByb3RvY29sVmVyc2lvbiI6IjIifX0\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metadataShowTheirElements.watch : Watch metadataShowTheirElements where read := about "metadata on N32-f"

/-- The response has the N32-f message ID of its request. -/
abbrev responseShowsTheMessageId : Rule (About "message ID of a response on N32-f") where
  sources := [⟨"33.501", "13.2.4.3.1.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := underPrins x = true ∧ x.sent.isRequest = false ∧ (textAt (metadataIn (askedBodyOf x)) "messageId").isSome = true
  demands x := textAt (metadataIn (bodyOf x)) "messageId" = textAt (metadataIn (askedBodyOf x)) "messageId"
  respected := { sent := seppAnswers forwardPath "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9LCJyZXF1ZXN0TGluZSI6eyJtZXRob2QiOiJHRVQiLCJzY2hlbWUiOiJodHRwcyIsImF1dGhvcml0eSI6InVkbS5leGFtcGxlLm9yZyIsInBhdGgiOiIvbnVkbS1zZG0vdjIiLCJwcm90b2NvbFZlcnNpb24iOiIyIn19\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9LCJzdGF0dXNMaW5lIjoiOnN0YXR1cyAyMDAifQ\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" }
  broken := { sent := seppAnswers forwardPath "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9LCJyZXF1ZXN0TGluZSI6eyJtZXRob2QiOiJHRVQiLCJzY2hlbWUiOiJodHRwcyIsImF1dGhvcml0eSI6InVkbS5leGFtcGxlLm9yZyIsInBhdGgiOiIvbnVkbS1zZG0vdjIiLCJwcm90b2NvbFZlcnNpb24iOiIyIn19\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFCIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9LCJzdGF0dXNMaW5lIjoiOnN0YXR1cyAyMDAifQ\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseShowsTheMessageId.watch : Watch responseShowsTheMessageId where read := about "message ID of a response on N32-f"

/-- The clear part of a request has its method, path, scheme and authority; that of a response has its status. -/
abbrev clearPartShowsThePseudoHeaders : Rule (About "pseudo-headers on N32-f") where
  sources := [⟨"33.501", "13.2.4.3.1.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := underPrins x = true
  demands x := if x.sent.isRequest then ∀ n ∈ ["method", "path", "scheme", "authority"], (((clearPart (bodyOf x)).values "requestLine").headD .null).has n = true else (clearPart (bodyOf x)).has "statusLine" = true
  respected := { sent := seppAsks forwardPath "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9LCJyZXF1ZXN0TGluZSI6eyJtZXRob2QiOiJHRVQiLCJzY2hlbWUiOiJodHRwcyIsImF1dGhvcml0eSI6InVkbS5leGFtcGxlLm9yZyIsInBhdGgiOiIvbnVkbS1zZG0vdjIiLCJwcm90b2NvbFZlcnNpb24iOiIyIn19\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" }
  broken := { sent := seppAsks forwardPath "{\"reformattedData\":{\"protected\":\"eyJhbGciOiJkaXIiLCJlbmMiOiJBMjU2R0NNIn0\",\"aad\":\"eyJtZXRhRGF0YSI6eyJuMzJmQ29udGV4dElkIjoiMDYwMEFEMTg1NUJENjAwNyIsIm1lc3NhZ2VJZCI6IjFBIiwiYXV0aG9yaXplZElweElkIjoiTlVMTCJ9fQ\",\"iv\":\"AAAA\",\"ciphertext\":\"AAAA\",\"tag\":\"AAAA\"}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearPartShowsThePseudoHeaders.watch : Watch clearPartShowsThePseudoHeaders where read := about "pseudo-headers on N32-f"

/-! ## Keys and nonces

A SEPP declares these computations by `computes`: "N32-KDF" with "master key", "N32-f context ID" and "label", each as the octets that it uses, and "output"; "N32-f nonce" with "IV salt", "SEQ" and "nonce". The text does not name the hash of HKDF, so the first rule speaks where it is told to be SHA-256. -/

/-- The expansion of HKDF, RFC 5869 2.3, with HMAC-SHA-256: as many blocks as it takes for `length` octets, each made from the one before. -/
def hkdfExpand (key info : Octets) (length : Nat) : Octets :=
  (((List.range ((length + 31) / 32)).foldl (fun (whole, last) i => let t := hmacSha256 key (last ++ info ++ [(i + 1).toUInt8]); (whole ++ t, t)) (([] : Octets), ([] : Octets))).1).take length
/-- The first test case of RFC 5869, appendix A. -/
example : hkdfExpand (inBigEndian 32 0x077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5) (inBigEndian 10 0xf0f1f2f3f4f5f6f7f8f9) 42
    = inBigEndian 42 0x3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865 := by decide +kernel
/-- N32-KDF: the expansion of the master key with "N32", the context ID and the label. -/
def n32Kdf (master context label : Octets) (length : Nat) : Octets := hkdfExpand master (ascii "N32" ++ context ++ label) length

def keyLabels : List String := ["parallel_request_key", "parallel_response_key", "reverse_request_key", "reverse_response_key"]
def saltLabels : List String := ["parallel_request_iv_salt", "parallel_response_iv_salt", "reverse_request_iv_salt", "reverse_response_iv_salt"]
def aMasterKey : Octets := inBigEndian 64 0x0123456789abcdef
def aContextId : Octets := inBigEndian 8 0x0600ad1855bd6007

/-- A session key or an IV salt of N32-f is the output of N32-KDF, from the master key of 64 octets, the context ID and the label. -/
abbrev n32KeysAreExpanded : Rule (Computation "keys of N32-f") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.what = "N32-KDF" ∧ x.has ["master key", "N32-f context ID", "label", "output"] = true ∧ x.facts.lookup "the hash function is SHA-256" = some true
  demands x := (x.get "master key").length = 64 ∧ x.get "output" = n32Kdf (x.get "master key") (x.get "N32-f context ID") (x.get "label") (x.get "output").length
  respected := { roles := ["SEPP"], what := "N32-KDF", values := [("master key", aMasterKey), ("N32-f context ID", aContextId), ("label", ascii "parallel_request_key"), ("output", n32Kdf aMasterKey aContextId (ascii "parallel_request_key") 32)], facts := [("the hash function is SHA-256", true)] }
  broken := { roles := ["SEPP"], what := "N32-KDF", values := [("master key", aMasterKey), ("N32-f context ID", aContextId), ("label", ascii "parallel_request_key"), ("output", n32Kdf aMasterKey aContextId (ascii "reverse_request_key") 32)], facts := [("the hash function is SHA-256", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n32KeysAreExpanded.watch : Watch n32KeysAreExpanded where read := computations "keys of N32-f"

/-- The label is one of the four for keys or one of the four for IV salts, and an IV salt has 8 octets. -/
abbrev n32LabelsAreKnown : Rule (Computation "labels of N32-f") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.what = "N32-KDF" ∧ x.has ["label", "output"] = true
  demands x := (∃ l ∈ keyLabels, x.get "label" = ascii l) ∨ (∃ l ∈ saltLabels, x.get "label" = ascii l) ∧ (x.get "output").length = 8
  respected := { roles := ["SEPP"], what := "N32-KDF", values := [("label", ascii "parallel_request_iv_salt"), ("output", [1, 2, 3, 4, 5, 6, 7, 8])] }
  broken := { roles := ["SEPP"], what := "N32-KDF", values := [("label", ascii "parallel_request_iv_salt"), ("output", [1, 2, 3, 4])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n32LabelsAreKnown.watch : Watch n32LabelsAreKnown where read := computations "labels of N32-f"

/-- The nonce of AES-GCM has 96 bits: the IV salt of 8 octets, and the counter in 4 octets. -/
abbrev nonceIsSaltAndCounter : Rule (Computation "nonce of N32-f") where
  sources := [⟨"33.501", "13.2.4.4.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.what = "N32-f nonce" ∧ x.has ["IV salt", "SEQ", "nonce"] = true
  demands x := (x.get "IV salt").length = 8 ∧ (x.get "SEQ").length = 4 ∧ x.get "nonce" = x.get "IV salt" ++ x.get "SEQ"
  respected := { roles := ["SEPP"], what := "N32-f nonce", values := [("IV salt", [1, 2, 3, 4, 5, 6, 7, 8]), ("SEQ", [0, 0, 0, 5]), ("nonce", [1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 5])] }
  broken := { roles := ["SEPP"], what := "N32-f nonce", values := [("IV salt", [1, 2, 3, 4, 5, 6, 7, 8]), ("SEQ", [0, 0, 0, 5]), ("nonce", [0, 0, 0, 5, 1, 2, 3, 4, 5, 6, 7, 8])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonceIsSaltAndCounter.watch : Watch nonceIsSaltAndCounter where read := computations "nonce of N32-f"

/-! ## The rules together -/

def borderMessagesSubject : Subject where
  title := "5G security: what the messages and the keys of N32 show (33.501 13.2, 13.5)"
  members := [⟨capabilityRequestListsTheMechanisms.watch⟩, ⟨capabilityAnswerSelectsOne.watch⟩, ⟨suiteRequestHasItsContext.watch⟩, ⟨suiteAnswerSelectsOne.watch⟩, ⟨jweShowsItsForm.watch⟩, ⟨metadataShowTheirElements.watch⟩, ⟨responseShowsTheMessageId.watch⟩, ⟨clearPartShowsThePseudoHeaders.watch⟩, ⟨n32KeysAreExpanded.watch⟩, ⟨n32LabelsAreKnown.watch⟩, ⟨nonceIsSaltAndCounter.watch⟩]
  scenario := courseOfMessage 1 capabilityRequestListsTheMechanisms.respected ++
    courseOfMessage 2 capabilityAnswerSelectsOne.respected ++
    courseOfMessage 3 suiteRequestHasItsContext.respected ++
    courseOfMessage 4 suiteAnswerSelectsOne.respected ++
    courseOfMessage 5 jweShowsItsForm.respected ++
    courseOfMessage 6 metadataShowTheirElements.respected ++
    courseOfMessage 7 responseShowsTheMessageId.respected ++
    courseOfMessage 8 clearPartShowsThePseudoHeaders.respected ++
    computationCourse 9 n32KeysAreExpanded.respected ++
    computationCourse 10 n32LabelsAreKnown.respected ++
    computationCourse 11 nonceIsSaltAndCounter.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
