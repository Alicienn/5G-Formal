import FiveG.Sbi.ClauseAdditions
import FiveG.Sbi.IndirectSelection

/-! What the first readings of 29.500 left open: where a callback URI prefix, a target apiRoot and a callback version are not to be, and the relay that a redirection cause names.
As in `Confined.lean`, a sender that knows that a circumstance does not hold says so with a fact `known` and the value "false". -/
namespace FiveG.Sbi

/-- The prefix of a callback URI is in 3gpp-Sbi-Request-Info only in a notification or callback request, and only where the binding procedures are not supported. A request that its sender knows to be no callback does not have it, nor one of a sender that supports the binding mechanism. A node that carries on the request of another one is not judged. -/
abbrev callbackPrefixStaysInItsCase : Rule (About "callback URI prefix out of its case") where
  sources := [⟨"29.500", "5.2.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = true ∧ x.sent.originates = true ∧ (x.sent.isCallbackRequest = false ∧ x.sent.denies "the request is a callback" = true ∨ x.is .supportsBinding = true)
  demands x := valuesOf (x.sent.parameters "3gpp-sbi-request-info") "callback-uri-prefix" = []
  respected := { sent := callingBack [("3gpp-sbi-request-info", "idempotency-key=k2")] [.communication .indirect, .holds .supportsBinding true] }
  broken := { sent := callingBack [("3gpp-sbi-request-info", "callback-uri-prefix=\"/abc\"")] [.communication .indirect, .holds .supportsBinding true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackPrefixStaysInItsCase.watch : Watch callbackPrefixStaysInItsCase where read := about "callback URI prefix out of its case"

/-- With indirect communication without delegated discovery, the 3gpp-Sbi-Target-apiRoot of a service request to an SCP is the apiRoot of the NF service instance that the consumer selected. A consumer that selected none, for example only an NF set, or that does not know the SCP, sends its request without the header. -/
abbrev targetApiRootNeedsASelectedInstance : Rule (About "target apiRoot without a selected instance") where
  sources := [⟨"29.500", "6.10.5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.toItsScp = true ∧ x.sent.isServiceRequest = true ∧ delegated x.sent = false ∧ (x.isNot .targetSelected = true ∨ x.isNot .scpKnown = true)
  demands x := x.sent.hasHeader "3gpp-sbi-target-apiroot" = false
  respected := { sent := routed anAmf anScp "scp1.example.com" nssai [("3gpp-sbi-discovery-target-nf-set-id", "set1.udmset")] [.holds .scpKnown true, .holds .targetSelected false] }
  broken := { sent := routed anAmf anScp "scp1.example.com" nssai [("3gpp-sbi-discovery-target-nf-set-id", "set1.udmset"), ("3gpp-sbi-target-apiroot", udmRoot)] [.holds .scpKnown true, .holds .targetSelected false] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetApiRootNeedsASelectedInstance.watch : Watch targetApiRootNeedsASelectedInstance where read := about "target apiRoot without a selected instance"

/-- With indirect communication, 3gpp-Sbi-Callback in a notification or callback request gives no major version of the API when this is 1: it is there only if it is higher. -/
abbrev firstVersionIsNotInTheCallbackHeader : Rule (About "first version of a callback through an SCP") where
  sources := [⟨"29.500", "6.10.7"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.throughScp = true ∧ x.kind = .nf ∧ ∃ c ∈ callbackOf x.sent.facts, c.2 = 1
  demands x := valuesOf (x.sent.parameters "3gpp-sbi-callback") "apiversion" = []
  respected := { sent := { callingBack [("3gpp-sbi-callback", "Nnrf_NFManagement_NFStatusNotify")] [.communication .indirect] with asked := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .communication .indirect], facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .communication .indirect] } }
  broken := { sent := { callingBack [("3gpp-sbi-callback", "Nnrf_NFManagement_NFStatusNotify; apiversion=1")] [.communication .indirect] with asked := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .communication .indirect], facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .communication .indirect] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstVersionIsNotInTheCallbackHeader.watch : Watch firstVersionIsNotInTheCallbackHeader where read := about "first version of a callback through an SCP"

/-- The cause of a redirection that an SCP or a SEPP generates, and the kinds of the nodes to which it sends the client, as it knows them.
From: 29.500 5.2.7.4 -/
structure RelayRedirection where
  cause : String
  targets : List SbiNodeKind
deriving DecidableEq
/-- The causes that say to which kind of relay the client is sent. -/
def relayOfCause (cause : String) : Option SbiNodeKind := if cause == "SCP_REDIRECTION" then some .scp else if cause == "SEPP_REDIRECTION" then some .sepp else none
def relayRedirections (x : SbiSent) : List RelayRedirection := (outcomes x).filterMap fun o =>
  let targets := o.facts.filterMap fun | .redirectsTo k => some k | _ => none
  if o.node == .nf || targets.isEmpty then none else o.cause.map (⟨·, targets⟩)

/-- An SCP or a SEPP gives the cause SCP_REDIRECTION only when it sends the client to another SCP, and SEPP_REDIRECTION only when it sends it to another SEPP. That these causes come with 307 or 308 is in `causeGoesWithItsCode`. -/
abbrev redirectionCauseNamesTheRelay : Rule RelayRedirection where
  sources := [⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (relayOfCause x.cause).isSome = true
  demands x := ∀ k ∈ relayOfCause x.cause, k ∈ x.targets
  respected := ⟨"SCP_REDIRECTION", [.scp]⟩
  broken := ⟨"SCP_REDIRECTION", [.sepp]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionCauseNamesTheRelay.watch : Watch redirectionCauseNamesTheRelay where read := inMessages relayRedirections

/-- A producer calls back, a consumer asks through an SCP, and an SCP sends its client to another one. -/
def sbiRepairSubject : Subject where
  title := "5G services: headers out of their case, and the relay of a redirection"
  members := [⟨callbackPrefixStaysInItsCase.watch⟩, ⟨targetApiRootNeedsASelectedInstance.watch⟩, ⟨firstVersionIsNotInTheCallbackHeader.watch⟩, ⟨redirectionCauseNamesTheRelay.watch⟩]
  scenario := courseOfMessage 1 callbackPrefixStaysInItsCase.respected ++
    courseOfMessage 2 targetApiRootNeedsASelectedInstance.respected ++
    courseOfMessage 3 firstVersionIsNotInTheCallbackHeader.respected
    ++ courseOfMessage 4 (h := "") { sent := { sender := anScp, next := some anAmf, request := aGet, response := errorAnswer 307 "SCP_REDIRECTION" [("location", "https://scp2.example.com/")], facts := [.redirectsTo .scp] } }
  together := Or.inr (by decide +kernel)

end FiveG.Sbi
