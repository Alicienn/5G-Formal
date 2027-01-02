import FiveG.Sbi.IndirectAnswers
import FiveG.Sbi.Bounds

/-! The messages to which a header is confined, for the headers that `Bounds.lean` does not have; what an alternate CHF and a Server header say; and the case of hexadecimal digits (29.500 5.2.2.2, 5.2.3.1, 5.2.3.2.1, 5.2.3.2.4, 5.2.3.3.1, 6.10.3.5, 6.10.8.2).
A sender that knows that a circumstance does not hold says so with a fact `known` and the value "false": "the sender is overloaded", "the resource is created in another producer", "the SCP selected the server", "the request creates a subscription", "the request gives a callback URI". Without such a fact nothing is known, and it never counts against a message. -/
namespace FiveG.Sbi

/-- The sender knows that this is not so. -/
def SbiSent.denies (x : SbiSent) (thing : String) : Bool := (x.knows thing).contains "false"

/-! ## Standard headers of conditional requests -/

/-- The headers that make a request conditional, each with the methods of the requests that may have it. -/
def conditionalHeaders : List (String × List String) := [("if-modified-since", ["GET"]), ("if-none-match", ["GET"]), ("if-match", ["POST", "PUT", "DELETE", "PATCH"])]
/-- A message has If-Modified-Since or If-None-Match only if it is a GET request, and If-Match only if it is a POST, PUT, DELETE or PATCH request (`conditionalHeaders`). -/
abbrev conditionalHeadersFitTheMethod : Rule (About "headers of a conditional request") where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := ∃ h ∈ conditionalHeaders, x.sent.hasHeader h.1 = true
  demands x := x.sent.isRequest = true ∧ ∀ h ∈ conditionalHeaders, x.sent.hasHeader h.1 = true → x.sent.request.method ∈ h.2
  respected := { sent := asksFor anAmf (aGet [("if-none-match", "\"v1\"")]) [] }
  broken := { sent := asksFor anAmf (aGet [("if-match", "\"v1\"")]) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalHeadersFitTheMethod.watch : Watch conditionalHeadersFitTheMethod where read := about "headers of a conditional request"

/-! ## Hexadecimal digits -/

/-- The same text, with the two digits after each percent sign in capital letters. -/
def withCapitalDigits : List Char → List Char
  | '%' :: a :: b :: r => '%' :: a.toUpper :: b.toUpper :: withCapitalDigits r
  | c :: r => c :: withCapitalDigits r
  | [] => []
/-- A node that decodes a percent-encoded value of a custom header reads a small hexadecimal letter as the same digit as the capital one. The fact "custom header value as the receiver decoded it" is what it read in the request that it answers. -/
abbrev hexadecimalLettersHaveNoCase : Rule (About "percent-encoded value of a custom header") where
  sources := [⟨"29.500", "5.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = false ∧ x.known "custom header value as the receiver decoded it" ≠ []
  demands x := ∀ read ∈ x.known "custom header value as the receiver decoded it", ∃ h ∈ x.sent.request.headers, h.1.startsWith "3gpp-sbi-" = true ∧ percentDecode (String.ofList (withCapitalDigits h.2.toList)) = read
  respected := { sent := answersTo (aGet [("3gpp-sbi-target-nf-group-id", "a%7bb%7D")]) 200 [] [.known "custom header value as the receiver decoded it" "a{b}"] }
  broken := { sent := answersTo (aGet [("3gpp-sbi-target-nf-group-id", "a%7bb%7D")]) 200 [] [.known "custom header value as the receiver decoded it" "a%7bb}"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hexadecimalLettersHaveNoCase.watch : Watch hexadecimalLettersHaveNoCase where read := about "percent-encoded value of a custom header"

/-! ## Custom headers that only some messages may have -/

/-- The headers that Table 5.2.3.2.1-1 defines for some messages only, each with one place where it may be.
* 3gpp-Sbi-Oci: from a sender not known not to be overloaded, or carried on. 3gpp-Sbi-Target-Nf-Id: in a response 307 or 308.
* 3gpp-Sbi-Producer-Id: in a service response of an SCP, or carried on from one; in the answer 201 of a producer not known to have created the resource itself. 3gpp-Sbi-Access-Token: in a service response that an SCP forwards, or carried on. 3gpp-Sbi-Target-Nf-Group-Id: in a service response of an SCP, or carried on, when the communication is not known to be other than with delegated discovery.
* 3gpp-Sbi-Scp-apiRoot: in a request of an SCP, or carried on. 3gpp-Sbi-Access-Scope: in a service request that is not known to go directly. 3gpp-Sbi-Nrf-Uri-Callback: in a service request.
* 3gpp-Sbi-Routing-Binding, 3gpp-Sbi-Max-Forward-Hops, 3gpp-Sbi-Originating-Network-Id, 3gpp-Sbi-Nrf-Uri, 3gpp-Sbi-Client-Credentials and 3gpp-Sbi-Source-NF-Client-Credentials: in a request. -/
def confinedHeaders : List HeaderUse := [
  ⟨"3gpp-sbi-oci", fun x => !x.denies "the sender is overloaded" || (x.receivedHeader "3gpp-sbi-oci").isSome⟩,
  ⟨"3gpp-sbi-target-nf-id", fun x => x.status == 307 || x.status == 308⟩,
  ⟨"3gpp-sbi-producer-id", fun x => x.isServiceResponse && (x.from_ .scp || (x.receivedHeader "3gpp-sbi-producer-id").isSome)⟩,
  ⟨"3gpp-sbi-producer-id", fun x => x.isServiceResponse && x.from_ .nf && x.status == 201 && !x.denies "the resource is created in another producer"⟩,
  ⟨"3gpp-sbi-access-token", fun x => x.isServiceResponse && x.relayed && (x.from_ .scp || (x.receivedHeader "3gpp-sbi-access-token").isSome)⟩,
  ⟨"3gpp-sbi-target-nf-group-id", fun x => x.isServiceResponse && (routeOf x.asked == none || routeOf x.asked == some .delegated) && (x.from_ .scp || (x.receivedHeader "3gpp-sbi-target-nf-group-id").isSome)⟩,
  ⟨"3gpp-sbi-scp-apiroot", fun x => x.isRequest && (x.from_ .scp || (x.receivedHeader "3gpp-sbi-scp-apiroot").isSome)⟩,
  ⟨"3gpp-sbi-access-scope", fun x => x.isServiceRequest && routeOf x.facts != some .direct⟩,
  ⟨"3gpp-sbi-nrf-uri-callback", fun x => x.isServiceRequest⟩,
  ⟨"3gpp-sbi-routing-binding", fun x => x.isRequest⟩, ⟨"3gpp-sbi-max-forward-hops", fun x => x.isRequest⟩, ⟨"3gpp-sbi-originating-network-id", fun x => x.isRequest⟩,
  ⟨"3gpp-sbi-nrf-uri", fun x => x.isRequest⟩, ⟨"3gpp-sbi-client-credentials", fun x => x.isRequest⟩, ⟨"3gpp-sbi-source-nf-client-credentials", fun x => x.isRequest⟩]
/-- A message has the headers of `confinedHeaders` only in the places that the text gives them. -/
abbrev confinedHeadersStayInPlace : Rule (About "mandatory custom headers of some messages only") where
  sources := [⟨"29.500", "5.2.3.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := hasBounded confinedHeaders x.sent = true
  demands x := staysInPlace confinedHeaders x.sent = true
  respected := { sent := reply anScp 200 (named ++ [("3gpp-sbi-target-nf-group-id", "nfgid=group1")]) [.selected] (some []) }
  broken := { sent := reply aUdm 200 [("3gpp-sbi-target-nf-id", "nfinst=" ++ instanceB)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def confinedHeadersStayInPlace.watch : Watch confinedHeadersStayInPlace where read := about "mandatory custom headers of some messages only"

/-- A response has 3gpp-Sbi-Target-apiRoot only if it has no Location header, and if its sender is an SCP not known not to have selected or reselected the server, or carries on a response that had the header. -/
abbrev newApiRootComesFromTheSelectingScp : Rule (About "3gpp-sbi-target-apiroot in a response") where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "5.2.3.2.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = false ∧ x.sent.hasHeader "3gpp-sbi-target-apiroot" = true
  demands x := x.sent.hasHeader "location" = false ∧ (x.kind = .scp ∧ x.sent.denies "the SCP selected the server" = false ∨ (x.sent.receivedHeader "3gpp-sbi-target-apiroot").isSome = true)
  respected := { sent := reply anScp 200 [("3gpp-sbi-target-apiroot", "https://udm1.example.com")] [.selected] (some []) }
  broken := { sent := reply anScp 201 [("3gpp-sbi-target-apiroot", "https://udm1.example.com"), ("location", "https://udm1.example.com/nudm-sdm/v2/imsi-1")] [.selected] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newApiRootComesFromTheSelectingScp.watch : Watch newApiRootComesFromTheSelectingScp where read := about "3gpp-sbi-target-apiroot in a response"

/-- 3gpp-Sbi-Consumer-Info is only in a service request, and not in one that is known neither to create a subscription nor to give a callback URI. 3gpp-Sbi-Notif-Accepted-Encoding is only in a request. -/
abbrev consumerHeadersStayInPlace : Rule (About "headers about the notifications of a consumer") where
  sources := [⟨"29.500", "5.2.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.hasHeader "3gpp-sbi-consumer-info" = true ∨ x.sent.hasHeader "3gpp-sbi-notif-accepted-encoding" = true
  demands x := (x.sent.hasHeader "3gpp-sbi-consumer-info" = true → x.sent.isServiceRequest = true ∧ ¬ (x.sent.denies "the request creates a subscription" = true ∧ x.sent.denies "the request gives a callback URI" = true)) ∧
    (x.sent.hasHeader "3gpp-sbi-notif-accepted-encoding" = true → x.sent.isRequest = true)
  respected := { sent := asksFor anAmf (aPost [("3gpp-sbi-consumer-info", "namf-evts; apiversion=1"), ("3gpp-sbi-notif-accepted-encoding", "gzip")]) [.createsSubscription] }
  broken := { sent := asksFor anAmf (aGet [("3gpp-sbi-consumer-info", "namf-evts; apiversion=1")]) [.known "the request creates a subscription" "false", .known "the request gives a callback URI" "false"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerHeadersStayInPlace.watch : Watch consumerHeadersStayInPlace where read := about "headers about the notifications of a consumer"

/-! ## What two headers say -/

/-- The CHF instances that 3gpp-Sbi-Alternate-Chf-Id may name with this role, as the sender knows them for the CHF instance that serves the request. -/
def otherChfs {h : String} (x : About h) (role : String) : List String :=
  if role == "secondary" then x.known "secondary CHF instance of the selected primary" else if role == "primary" then x.known "primary CHF instance of the selected secondary" else []
/-- 3gpp-Sbi-Alternate-Chf-Id, put in a response by an SCP that selected the CHF instance, or by the CHF, names the secondary instance of the primary one that serves the request, or the primary instance of the secondary one that serves it, each with its role. -/
abbrev alternateChfIsTheOtherOne : Rule (About "identity of the alternate CHF") where
  sources := [⟨"29.500", "6.10.3.5"⟩]
  strength := .must
  actors := ["SCP", "NF service producer"]
  applies x := x.sent.isRequest = false ∧ x.sent.hasHeader "3gpp-sbi-alternate-chf-id" = true ∧ x.sent.receivedHeader "3gpp-sbi-alternate-chf-id" = none ∧ (otherChfs x "secondary" ≠ [] ∨ otherChfs x "primary" ≠ [])
  demands x := ∃ role ∈ ["primary", "secondary"], (x.sent.parameters "3gpp-sbi-alternate-chf-id").any (·.1 == role) = true ∧ ∃ i ∈ valuesOf (x.sent.parameters "3gpp-sbi-alternate-chf-id") "nfinst", i ∈ otherChfs x role
  respected := { sent := reply anScp 201 [("3gpp-sbi-alternate-chf-id", "nfinst=" ++ instanceA ++ "; secondary")] [.selected, .known "secondary CHF instance of the selected primary" instanceA] (some []) }
  broken := { sent := reply anScp 201 [("3gpp-sbi-alternate-chf-id", "nfinst=" ++ instanceB ++ "; secondary")] [.selected, .known "secondary CHF instance of the selected primary" instanceA] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternateChfIsTheOtherOne.watch : Watch alternateChfIsTheOtherOne where read := about "identity of the alternate CHF"

/-- An NF that originates an error response as HTTP server names itself in its Server header: its NF type, a hyphen and its NF instance ID, in any case. -/
abbrev failingServerNamesItself : Rule (About "Server header of an HTTP server") where
  sources := [⟨"29.500", "6.10.8.2"⟩]
  strength := .should
  actors := ["NF service producer", "NF service consumer"]
  applies x := x.sent.isError = true ∧ x.sent.originates = true ∧ x.kind = .nf ∧ x.nfType ≠ "" ∧ x.sent.sender.instanceId ≠ ""
  demands x := ∃ v ∈ x.sent.header "server", sameText v (x.nfType ++ "-" ++ x.sent.sender.instanceId) = true
  respected := { sent := reply aUdm 404 [("server", "UDM-" ++ instanceB)] }
  broken := { sent := reply aUdm 404 [("server", "UDM-udm1.example.com")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failingServerNamesItself.watch : Watch failingServerNamesItself where read := about "Server header of an HTTP server"

def confinedSubject : Subject where
  title := "5G services: headers confined to some messages, the alternate CHF and the server that fails"
  members := [⟨conditionalHeadersFitTheMethod.watch⟩, ⟨hexadecimalLettersHaveNoCase.watch⟩, ⟨confinedHeadersStayInPlace.watch⟩, ⟨newApiRootComesFromTheSelectingScp.watch⟩, ⟨consumerHeadersStayInPlace.watch⟩,
    ⟨alternateChfIsTheOtherOne.watch⟩, ⟨failingServerNamesItself.watch⟩]
  scenario := courseOfMessage 1 conditionalHeadersFitTheMethod.respected ++ courseOfMessage 2 hexadecimalLettersHaveNoCase.respected ++ courseOfMessage 3 confinedHeadersStayInPlace.respected ++
    courseOfMessage 4 newApiRootComesFromTheSelectingScp.respected ++ courseOfMessage 5 consumerHeadersStayInPlace.respected ++ courseOfMessage 6 alternateChfIsTheOtherOne.respected ++
    courseOfMessage 7 failingServerNamesItself.respected
  together := Or.inr (by decide +kernel)

end FiveG.Sbi
