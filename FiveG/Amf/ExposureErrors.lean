import FiveG.Amf.ExposureApi

/-! Redirections and failures of the five other services of the AMF (29.518 6.2 to 6.6): status codes, application errors, and the bodies of the answers that are no success. Each rule is over the list of services, with the codes and the causes of each operation. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.Nrf (textAt afterSegment)
open FiveG.CommonData

/-! ## Redirections -/

/-- The answer of an AMF or of a consumer that sends the request of one of the five services elsewhere. -/
def namfSentElsewhere {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.byNf && x.namf.isSome && (x.status == 307 || x.status == 308)
/-- The Location header gives another URI than the one of the request; for a request to the AMF, one of the same resource. -/
def namfLeadsElsewhere {a : String} (x : AmfSent a) : Bool := (x.header "location").any fun l => (Http.Uri.read l).any fun u =>
  !(u.path == x.request.path && (headerIn x.request.headers "host").any fun h => sameText h (authorityInUri l)) && x.namf.any fun o => o.isNotification || ((afterSegment o.service.api u.path).isSome && afterSegment o.service.api u.path == afterSegment o.service.api x.request.path)
def sameAmf : String := "the new target is in the same AMF"
def sameAmfSet : String := "the new target is in the same AMF set or service set"

/-- A request of any operation of the five services may be answered with 307 or 308, which sends it to another instance: of the service within the AMF, of the AMF set or of its service set, or to another endpoint of the consumer for a notification. -/
abbrev namfRequestsMayBeRedirected : Rule (AmfSent "namf requests may be redirected") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.2.10"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.3.10"⟩,
    ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩, ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.4.10"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩,
    ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.5.10"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩, ⟨"29.518", "6.6.5.2.3.1"⟩, ⟨"29.518", "6.6.10"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.namf.isSome && x.is anotherInstance
  demands x := x.status == 307 || x.status == 308
  respected := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]), told := [(anotherInstance, true)] }
  broken := { sent := namfAnswer .unsubscribe 503, told := [(anotherInstance, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfRequestsMayBeRedirected.watch : Watch namfRequestsMayBeRedirected where read := amfMessages "namf requests may be redirected"

/-- An answer 307 or 308 has a Location header with another URI: that of the same resource at another instance for a request to the AMF, and an endpoint of the consumer for a notification. -/
abbrev namfRedirectionGivesAnotherUri : Rule (AmfSent "namf redirection gives another uri") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := namfSentElsewhere x
  demands x := namfLeadsElsewhere x
  respected := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]) }
  broken := { sent := namfAnswer .unsubscribe 307 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfRedirectionGivesAnotherUri.watch : Watch namfRedirectionGivesAnotherUri where read := amfMessages "namf redirection gives another uri"

/-- The instance to which an AMF sends a request of the five services with 307 or 308 is in the same AMF, or in the same AMF set or AMF service set. -/
abbrev namfRedirectionStaysInTheSet : Rule (AmfSent "namf redirection stays in the set") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩, ⟨"29.518", "6.2.10"⟩,
    ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.10"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩, ⟨"29.518", "6.4.3.2.4.4.2"⟩,
    ⟨"29.518", "6.4.10"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.10"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩, ⟨"29.518", "6.6.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := namfSentElsewhere x && x.byAmf && ![sameAmf, sameAmfSet].any (fun c => !x.is c && !x.isNot c)
  demands x := [sameAmf, sameAmfSet].any x.is
  respected := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]), told := [(sameAmf, false), (sameAmfSet, true)] }
  broken := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]), told := [(sameAmf, false), (sameAmfSet, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfRedirectionStaysInTheSet.watch : Watch namfRedirectionStaysInTheSet where read := amfMessages "namf redirection stays in the set"

/-- An answer 307 or 308 to a request of the five services may have the header 3gpp-Sbi-Target-Nf-Id. -/
abbrev newNamfTargetMayBeNamed : Rule (AmfSent "new namf target may be named") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := namfSentElsewhere x
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) }
  broken := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNamfTargetMayBeNamed.watch : Watch newNamfTargetMayBeNamed where read := amfMessages "new namf target may be named"

/-- The header 3gpp-Sbi-Target-Nf-Id of an answer 307 or 308 gives the identity of the NF instance, or of the service instance, to which the request is sent. -/
abbrev newNamfTargetIsTrue : Rule (AmfSent "new namf target is true") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := namfSentElsewhere x && (x.header "3gpp-sbi-target-nf-id").isSome && !(x.known "identity of the new target").isEmpty
  demands x := (x.known "identity of the new target").any fun i => x.header "3gpp-sbi-target-nf-id" == some i
  respected := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  broken := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a01")]) (facts := [.known "identity of the new target" "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09"]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNamfTargetIsTrue.watch : Watch newNamfTargetIsTrue where read := amfMessages "new namf target is true"

/-- An AMF of a set that sends a request of the five services with 307 or 308 to a different AMF of the set names this AMF in the header 3gpp-Sbi-Target-Nf-Id. -/
abbrev otherNamfTargetOfTheSetIsNamed : Rule (AmfSent "other namf target of the set is named") where
  sources := [⟨"29.518", "6.2.10"⟩, ⟨"29.518", "6.3.10"⟩, ⟨"29.518", "6.4.10"⟩, ⟨"29.518", "6.5.10"⟩, ⟨"29.518", "6.6.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := namfSentElsewhere x && x.byAmf && x.is "the new target is a different AMF of the AMF set"
  demands x := (x.header "3gpp-sbi-target-nf-id").isSome
  respected := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7"), ("3gpp-sbi-target-nf-id", "nfinst=7c1b2c3d-2222-4bc1-b9da-47c9c5d14a09")]), told := [("the new target is a different AMF of the AMF set", true)] }
  broken := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]), told := [("the new target is a different AMF of the AMF set", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherNamfTargetOfTheSetIsNamed.watch : Watch otherNamfTargetOfTheSetIsNamed where read := amfMessages "other namf target of the set is named"

/-- The operations for which the text lets a SEPP insert the RedirectResponse too, and not only an SCP. -/
def seppInserts : List NamfOp := eventOps ++ [.provideDomain, .provideLocation]

/-- An answer 307 or 308 to a request of the five services may have a RedirectResponse as its body. An SCP may be the one that inserts it, and a SEPP too for the operations of `seppInserts`. -/
abbrev namfRedirectionMayHaveABody : Rule (AmfSent "namf redirection may have a body") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer", "SCP", "SEPP"]
  applies x := !x.isRequest && x.namf.isSome && (x.status == 307 || x.status == 308) && (x.byNf || x.sent.sender.kind == .scp || x.sent.sender.kind == .sepp && x.namfIn seppInserts)
  demands x := !x.sent.body.isEmpty && fitsType "RedirectResponse" x.json
  respected := { sent := namfAnswer .unsubscribe 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7"), ("content-type", "application/json")]) }
  broken := { sent := namfAnswer .unsubscribe 307 (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfRedirectionMayHaveABody.watch : Watch namfRedirectionMayHaveABody where read := amfMessages "namf redirection may have a body"

/-- The body of an answer 307 or 308 of an NF to a request of the five services, if there is one, is a RedirectResponse. -/
abbrev bodyOfANamfRedirectionHasItsType : Rule (AmfSent "body of a namf redirection has its type") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := namfSentElsewhere x && !x.sent.body.isEmpty
  demands x := fitsType "RedirectResponse" x.json
  respected := { sent := namfAnswer .unsubscribe 307 "{\"cause\":\"SCP_REDIRECTION\"}" (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]) }
  broken := { sent := namfAnswer .unsubscribe 307 "[]" (headers := [("location", "https://amf2.example.com/namf-evts/v1/subscriptions/s7")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bodyOfANamfRedirectionHasItsType.watch : Watch bodyOfANamfRedirectionHasItsType where read := amfMessages "body of a namf redirection has its type"

/-- When an AMF answers 307 to a request for the information of a UE because the context of the UE is not fully available during a planned maintenance, such as that of an AMF without UDSF, the cause in the body is NF_CONSUMER_REDIRECT_ONE_TXN. -/
abbrev maintenanceRedirectsTheInformationOnce : Rule (AmfSent "maintenance redirects the information once") where
  sources := [⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.namfReplies [.provideDomain] && x.byAmf && x.status == 307 && x.is "the UE context is not fully available at the target during a planned maintenance"
  demands x := textAt x.json "cause" == some "NF_CONSUMER_REDIRECT_ONE_TXN"
  respected := { sent := namfAnswer .provideDomain 307 "{\"cause\":\"NF_CONSUMER_REDIRECT_ONE_TXN\"}" (headers := [("location", "https://amf2.example.com/namf-mt/v1/ue-contexts/imsi-123450000000001")]), told := [("the UE context is not fully available at the target during a planned maintenance", true)] }
  broken := { sent := namfAnswer .provideDomain 307 (headers := [("location", "https://amf2.example.com/namf-mt/v1/ue-contexts/imsi-123450000000001")]), told := [("the UE context is not fully available at the target during a planned maintenance", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maintenanceRedirectsTheInformationOnce.watch : Watch maintenanceRedirectsTheInformationOnce where read := amfMessages "maintenance redirects the information once"

/-- When an AMF answers 307 to a request to make a UE reachable for the same reason, the cause may be NF_CONSUMER_REDIRECT_ONE_TXN. -/
abbrev maintenanceMayRedirectReachabilityOnce : Rule (AmfSent "maintenance may redirect reachability once") where
  sources := [⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.7.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.namfReplies [.enableReachability] && x.byAmf && x.status == 307 && x.is "the UE context is not fully available at the target during a planned maintenance"
  demands x := textAt x.json "cause" == some "NF_CONSUMER_REDIRECT_ONE_TXN"
  respected := { sent := namfAnswer .enableReachability 307 "{\"cause\":\"NF_CONSUMER_REDIRECT_ONE_TXN\"}" (headers := [("location", "https://amf2.example.com/namf-mt/v1/ue-contexts/imsi-123450000000001/ue-reachind")]), told := [("the UE context is not fully available at the target during a planned maintenance", true)] }
  broken := { sent := namfAnswer .enableReachability 307 (headers := [("location", "https://amf2.example.com/namf-mt/v1/ue-contexts/imsi-123450000000001/ue-reachind")]), told := [("the UE context is not fully available at the target during a planned maintenance", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maintenanceMayRedirectReachabilityOnce.watch : Watch maintenanceMayRedirectReachabilityOnce where read := amfMessages "maintenance may redirect reachability once"

/-- An SCP that chooses another AMF instance for a request of the five services gives the identity of this instance in the header 3gpp-Sbi-Producer-Id, as 29.500 6.10.3.4 says. -/
abbrev scpNamesTheAmfOfAnotherService : Rule (AmfDeed "scp names the amf of another service") where
  sources := [⟨"29.518", "6.2.10"⟩, ⟨"29.518", "6.3.10"⟩, ⟨"29.518", "6.4.10"⟩, ⟨"29.518", "6.5.10"⟩, ⟨"29.518", "6.6.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind == .scp && x.deed == "gives the identity of the AMF instance that it reselected in 3gpp-Sbi-Producer-Id"
  demands x := x.done
  respected := { kind := .scp, deed := "gives the identity of the AMF instance that it reselected in 3gpp-Sbi-Producer-Id", done := true }
  broken := { kind := .scp, deed := "gives the identity of the AMF instance that it reselected in 3gpp-Sbi-Producer-Id", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpNamesTheAmfOfAnotherService.watch : Watch scpNamesTheAmfOfAnotherService where read := amfDeeds "scp names the amf of another service"

/-! ## Failures -/

/-- The codes beside those of success that the table of an operation lists. -/
def NamfOp.failures : NamfOp → List Nat
  | .subscribe | .subscribeSet => [307, 308, 403, 501] | .modify | .modifySet => [307, 308, 403, 404, 501] | .unsubscribe | .unsubscribeSet | .transferMulticast => [307, 308, 404]
  | .enableReachability => [307, 308, 403, 404, 409, 503, 504] | .provideDomain => [307, 308, 403, 404, 409] | .enableGroup => [307, 308, 404, 503]
  | .providePosition => [307, 308, 403, 409, 500, 504] | .provideLocation => [307, 308, 403, 404] | .cancelLocation => [307, 308, 403, 504]
  | .notifyEvents | .notifyReachability | .notifyLocation | .createBroadcast | .updateBroadcast | .releaseBroadcast | .notifyBroadcast | .notifyMulticast => [307, 308]

/-- An answer of the five services that is no success has a status code that the table of its operation lists (`failures`), or an error code that 29.500 makes mandatory for the method. -/
abbrev namfFailureHasAListedCode : Rule (AmfSent "namf failure has a listed code") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.namf.isSome && 300 ≤ x.status
  demands x := x.namf.any fun o => o.failures.contains x.status || (400 ≤ x.status && supportOf x.status x.request.method == some .mandatory)
  respected := { sent := namfAnswer .enableReachability 504 "{\"cause\":\"UE_NOT_RESPONDING\"}" }
  broken := { sent := namfAnswer .releaseBroadcast 409 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfFailureHasAListedCode.watch : Watch namfFailureHasAListedCode where read := amfMessages "namf failure has a listed code"

/-- The AMF and its consumers support, for the methods of the five services, the HTTP error codes that 29.500 makes mandatory for them, with a ProblemDetails object in the body. `about`: the code; `known`: the method. -/
abbrev mandatoryNamfErrorCodesApply : Rule (AmfDeed "mandatory namf error codes apply") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := x.isNf && ["supports an error code", "sends problem details with an error code"].contains x.deed && (x.knows "method").any fun m => ["GET", "POST", "PUT", "PATCH", "DELETE"].contains m && statusTable.any fun r => 400 ≤ r.1 && toString r.1 == x.about && supportOf r.1 m == some .mandatory
  demands x := x.done
  respected := { nfType := "AMF", deed := "supports an error code", about := "404", known := [("method", "PATCH")], done := true }
  broken := { nfType := "AMF", deed := "supports an error code", about := "404", known := [("method", "PATCH")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryNamfErrorCodesApply.watch : Watch mandatoryNamfErrorCodesApply where read := amfDeeds "mandatory namf error codes apply"

/-- A reason for which a request of the five services is rejected, with the operations concerned, the status code, the application error, and whether the text asks to give this error or only allows it.
From: 29.518 6.2.7.3, 29.518 6.3.7.3, 29.518 6.4.7.3, 29.518 6.6.7.3
Differs: FiveG.Amf.CommFailure, whose operations are those of Namf_Communication -/
structure NamfFailure where
  reason : String
  ops : List NamfOp
  status : Nat
  cause : String
  causeDue : Bool := false
def leftUnspecified : String := "the AMF forbids the request for a reason that it leaves unspecified"
def namfFailures : List NamfFailure := [
  ⟨"the subscription is for a specific UE, which the AMF does not serve", [.subscribe], 403, "UE_NOT_SERVED_BY_AMF", false⟩, ⟨leftUnspecified, [.subscribe, .modify, .unsubscribe, .subscribeSet, .modifySet, .unsubscribeSet], 403, "UNSPECIFIED", false⟩,
  ⟨"the AMF does not accept the instructions on exceptions to muting that it received", [.subscribe, .modify, .subscribeSet, .modifySet], 403, "MUTING_EXC_INSTR_NOT_ACCEPTED", false⟩,
  ⟨"the AMF does not find the subscription to events", [.modify, .unsubscribe, .modifySet, .unsubscribeSet], 404, "SUBSCRIPTION_NOT_FOUND", false⟩,
  ⟨"the AMF supports none of the events that are asked for", [.subscribe, .modify, .subscribeSet, .modifySet], 501, "UNSUPPORTED_EVENT_TYPE", false⟩,
  ⟨"the AMF cannot page the UE for the moment", [.enableReachability, .provideDomain], 403, "UNABLE_TO_PAGE_UE", false⟩, ⟨leftUnspecified, [.enableReachability, .provideDomain], 403, "UNSPECIFIED", false⟩,
  ⟨"the UE is in a non-allowed area, and the request is not for a regulatory prioritized service", [.enableReachability], 403, "UE_IN_NON_ALLOWED_AREA", false⟩, ⟨"the user is in RM-DEREGISTERED in the AMF", [.provideDomain], 403, "UE_DEREGISTERED", false⟩,
  ⟨"the AMF does not find the UE", [.enableReachability], 404, "CONTEXT_NOT_FOUND", true⟩, ⟨"the AMF does not find the UE", [.provideDomain], 404, "CONTEXT_NOT_FOUND", false⟩, ⟨"the AMF finds none of the UEs of the list", [.enableGroup], 404, "CONTEXT_NOT_FOUND", true⟩,
  ⟨"a registration procedure of the UE is going on, and the request cannot be completed", [.provideDomain], 409, "TEMPORARY_REJECT_REGISTRATION_ONGOING", true⟩,
  ⟨"the paging restriction of the UE keeps the request from causing a paging, or the UE rejects the paging", [.enableReachability], 409, "REJECTION_DUE_TO_PAGING_RESTRICTION", false⟩,
  ⟨"the UE does not respond to what the network initiates, such as a paging", [.enableReachability], 504, "UE_NOT_RESPONDING", false⟩, ⟨"the UE cannot be reached for paging, as in MICO mode or in extended DRX", [.enableReachability], 504, "UE_NOT_REACHABLE", false⟩,
  ⟨"the user is unknown", [.providePosition, .cancelLocation], 403, "USER_UNKNOWN", false⟩, ⟨"the user is detached, that is in RM-DEREGISTERED, in the AMF", [.providePosition], 403, "DETACHED_USER", false⟩, ⟨"the positioning procedure was denied", [.providePosition], 403, "POSITIONING_DENIED", false⟩,
  ⟨leftUnspecified, [.providePosition, .provideLocation, .cancelLocation], 403, "UNSPECIFIED", false⟩, ⟨"the AMF has no access to the LMF that is asked for", [.providePosition], 403, "REQUESTED_LMF_NOT_AVAILABLE", false⟩,
  ⟨"the location session is unknown", [.cancelLocation], 403, "LOCATION_SESSION_UNKNOWN", false⟩, ⟨"the AMF has no such UE context", [.provideLocation], 404, "CONTEXT_NOT_FOUND", false⟩, ⟨"the UE is handed over from 5GS to EPS", [.providePosition], 409, "HO_TO_EPS", false⟩,
  ⟨"the positioning procedure failed", [.providePosition], 500, "POSITIONING_FAILED", false⟩, ⟨"the user could not be reached for the positioning procedure", [.providePosition, .cancelLocation], 504, "UNREACHABLE_USER", false⟩,
  ⟨"a remote peer, such as the LMF, does not respond", [.providePosition, .cancelLocation], 504, "PEER_NOT_RESPONDING", false⟩, ⟨"the AMF does not know the identity of the MBS session", [.transferMulticast], 404, "MBS_SESSION_NOT_FOUND", true⟩]
/-- The rows of the reasons that the answering node knows to hold, for its operation. -/
def namfFailuresOf {a : String} (x : AmfSent a) : List NamfFailure := namfFailures.filter fun f => x.namfIn f.ops && x.is f.reason
/-- It answers a request that is rejected for a reason of the tables, and does not send its client elsewhere. -/
def namfFailsForAReason {a : String} (x : AmfSent a) : Bool := !x.isRequest && x.byNf && !(namfFailuresOf x).isEmpty && !(300 ≤ x.status && x.status < 400)
def namfErrorGiven {a : String} (x : AmfSent a) : Option String := textAt x.json "cause"
/-- The rows with this error for the operation of the answer. -/
def namfRowsOfError {a : String} (x : AmfSent a) : List NamfFailure := namfFailures.filter fun f => x.namfIn f.ops && namfErrorGiven x == some f.cause

/-- A request of the five services that is rejected for a reason of the tables is answered with the status code of this reason (`namfFailures`): 403, 404, 409, 500, 501 or 504; for several reasons, with the code of one of them. -/
abbrev namfReasonHasItsCode : Rule (AmfSent "namf reason has its code") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩, ⟨"29.518", "6.2.7.3"⟩,
    ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.7.3"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩, ⟨"29.518", "6.4.3.2.4.4.2"⟩,
    ⟨"29.518", "6.4.7.3"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩, ⟨"29.518", "6.6.7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := namfFailsForAReason x
  demands x := (namfFailuresOf x).any fun f => f.status == x.status
  respected := { sent := namfAnswer .unsubscribe 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}", told := [("the AMF does not find the subscription to events", true)] }
  broken := { sent := namfAnswer .unsubscribe 403, told := [("the AMF does not find the subscription to events", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfReasonHasItsCode.watch : Watch namfReasonHasItsCode where read := amfMessages "namf reason has its code"

/-- The answer has the application error of its reason where the text asks for it (`causeDue` in `namfFailures`): when the AMF does not find the UE to make reachable, or none of the UEs of a group; when a registration is going on while the information of the UE is asked for; and when it does not know the multicast MBS session. -/
abbrev namfCauseIsGiven : Rule (AmfSent "namf cause is given") where
  sources := [⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.7.3"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩, ⟨"29.518", "6.6.7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := namfFailsForAReason x && (namfFailuresOf x).all (·.causeDue)
  demands x := (namfFailuresOf x).any fun f => x.status == f.status && namfErrorGiven x == some f.cause
  respected := { sent := namfAnswer .enableReachability 404 "{\"cause\":\"CONTEXT_NOT_FOUND\"}", told := [("the AMF does not find the UE", true)] }
  broken := { sent := namfAnswer .enableReachability 404, told := [("the AMF does not find the UE", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfCauseIsGiven.watch : Watch namfCauseIsGiven where read := amfMessages "namf cause is given"

/-- For the other reasons the answer may give the application error of the table as its cause; it may leave it out. -/
abbrev namfCauseMayBeGiven : Rule (AmfSent "namf cause may be given") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩, ⟨"29.518", "6.2.7.3"⟩,
    ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.7.3"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩, ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.7.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := namfFailsForAReason x && (namfFailuresOf x).any (!·.causeDue)
  demands x := (namfFailuresOf x).any fun f => !f.causeDue && x.status == f.status && namfErrorGiven x == some f.cause
  respected := { sent := namfAnswer .unsubscribe 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}", told := [("the AMF does not find the subscription to events", true)] }
  broken := { sent := namfAnswer .unsubscribe 404, told := [("the AMF does not find the subscription to events", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfCauseMayBeGiven.watch : Watch namfCauseMayBeGiven where read := amfMessages "namf cause may be given"

/-- An application error of the table stands in an answer with its status code, and only when its reason holds (`namfFailures`). -/
abbrev namfErrorMeansWhatItSays : Rule (AmfSent "namf error means what it says") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩, ⟨"29.518", "6.2.7.3"⟩,
    ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.7.3"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩, ⟨"29.518", "6.4.3.2.4.4.2"⟩,
    ⟨"29.518", "6.4.7.3"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩, ⟨"29.518", "6.6.7.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := !x.isRequest && x.byNf && !(namfRowsOfError x).isEmpty
  demands x := (namfRowsOfError x).any fun f => x.status == f.status && !x.isNot f.reason
  respected := { sent := namfAnswer .unsubscribe 404 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}" }
  broken := { sent := namfAnswer .unsubscribe 400 "{\"cause\":\"SUBSCRIPTION_NOT_FOUND\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfErrorMeansWhatItSays.watch : Watch namfErrorMeansWhatItSays where read := amfMessages "namf error means what it says"

/-- An answer of the five services may give a common application error of 29.500 table 5.2.7.2-1, with the status code that this table has for it. This is what an answer 503 to a request for the reachability of a UE or of a group may give. -/
abbrev commonErrorsMayServeEveryNamfService : Rule (AmfSent "common errors may serve every namf service") where
  sources := [⟨"29.518", "6.2.7.3"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.7.3"⟩, ⟨"29.518", "6.4.7.3"⟩, ⟨"29.518", "6.5.7.3"⟩, ⟨"29.518", "6.6.7.3"⟩]
  strength := .may
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.namf.isSome && x.is "a common application error fits the failure"
  demands x := serverCauses.any fun r => namfErrorGiven x == some r.cause && r.codes.contains x.status
  respected := { sent := namfAnswer .enableGroup 503 "{\"cause\":\"NF_CONGESTION\"}", told := [("a common application error fits the failure", true)] }
  broken := { sent := namfAnswer .enableGroup 503, told := [("a common application error fits the failure", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commonErrorsMayServeEveryNamfService.watch : Watch commonErrorsMayServeEveryNamfService where read := amfMessages "common errors may serve every namf service"

/-- An answer 503 to a request to make a UE reachable has no Retry-After header. -/
abbrev unavailableAmfGivesNoRetryTime : Rule (AmfSent "unavailable amf gives no retry time") where
  sources := [⟨"29.518", "6.3.3.2.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.namfReplies [.enableReachability] && x.byAmf && x.status == 503
  demands x := (x.header "retry-after").isNone
  respected := { sent := namfAnswer .enableReachability 503 "{\"cause\":\"NF_CONGESTION\"}" }
  broken := { sent := namfAnswer .enableReachability 503 "{\"cause\":\"NF_CONGESTION\"}" (headers := [("retry-after", "10")]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unavailableAmfGivesNoRetryTime.watch : Watch unavailableAmfGivesNoRetryTime where read := amfMessages "unavailable amf gives no retry time"

/-- The data type of the body of an error: one of the service for some codes of two operations, and ProblemDetails otherwise. -/
def namfErrorType {a : String} (x : AmfSent a) : String := if x.namfIn [.enableReachability] && (x.status == 403 || x.status == 504) then "ProblemDetailsEnableUeReachability" else if x.namfIn [.providePosition] && x.status == 409 then "ProblemDetailsProvidePosInfo" else "ProblemDetails"

/-- The body of an error answer of the five services, if there is one, is ProblemDetailsEnableUeReachability for a 403 or a 504 to a request to make a UE reachable, ProblemDetailsProvidePosInfo for a 409 to a request for a position, and ProblemDetails in every other case (`namfErrorType`). -/
abbrev namfErrorsHaveTheirType : Rule (AmfSent "namf errors have their type") where
  sources := [⟨"29.518", "6.2.3.2.3.1"⟩, ⟨"29.518", "6.2.3.3.3.1"⟩, ⟨"29.518", "6.2.3.3.3.2"⟩, ⟨"29.518", "6.2.3.4.3.1"⟩, ⟨"29.518", "6.2.3.5.3.1"⟩, ⟨"29.518", "6.2.3.5.3.2"⟩,
    ⟨"29.518", "6.2.5.2.3.1"⟩, ⟨"29.518", "6.3.3.2.3.1"⟩, ⟨"29.518", "6.3.3.3.3.1"⟩, ⟨"29.518", "6.3.3.4.4.2.2"⟩, ⟨"29.518", "6.3.5.2.3.1"⟩, ⟨"29.518", "6.4.3.2.4.2.2"⟩, ⟨"29.518", "6.4.3.2.4.3.2"⟩,
    ⟨"29.518", "6.4.3.2.4.4.2"⟩, ⟨"29.518", "6.4.5.2.3.1"⟩, ⟨"29.518", "6.5.3.2.3.1"⟩, ⟨"29.518", "6.5.3.3.3.1"⟩, ⟨"29.518", "6.5.3.3.4.2.2"⟩, ⟨"29.518", "6.5.5.2.3.1"⟩, ⟨"29.518", "6.6.3.1.4.2.2"⟩,
    ⟨"29.518", "6.6.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "NF service consumer"]
  applies x := !x.isRequest && x.byNf && x.namf.isSome && 400 ≤ x.status && !x.sent.body.isEmpty
  demands x := x.namf.any fun o => o.service.book.fitsType (namfErrorType x) x.json
  respected := { sent := namfAnswer .enableReachability 504 "{\"cause\":\"UE_NOT_RESPONDING\",\"maxWaitingTime\":10}" }
  broken := { sent := namfAnswer .enableReachability 504 "{\"cause\":\"UE_NOT_RESPONDING\",\"maxWaitingTime\":\"ten\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namfErrorsHaveTheirType.watch : Watch namfErrorsHaveTheirType where read := amfMessages "namf errors have their type"

/-- An answer 409 to a request for a position should give the name and the realm of the target MME when they are available. -/
abbrev handoverToEpsNamesTheMme : Rule (AmfSent "handover to eps names the mme") where
  sources := [⟨"29.518", "6.4.3.2.4.2.2"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.namfReplies [.providePosition] && x.byAmf && x.status == 409 && x.is "the name and the realm of the target MME are available"
  demands x := x.json.has "targetMmeName" && x.json.has "targetMmeRealm"
  respected := { sent := namfAnswer .providePosition 409 "{\"cause\":\"HO_TO_EPS\",\"targetMmeName\":\"mme1.example.com\",\"targetMmeRealm\":\"example.com\"}", told := [("the name and the realm of the target MME are available", true)] }
  broken := { sent := namfAnswer .providePosition 409 "{\"cause\":\"HO_TO_EPS\"}", told := [("the name and the realm of the target MME are available", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverToEpsNamesTheMme.watch : Watch handoverToEpsNamesTheMme where read := amfMessages "handover to eps names the mme"

/-- An answer 409 to a request for a position may give the location information that the LMF gave, with the attributes of a position. -/
abbrev handoverToEpsMayTellTheLocation : Rule (AmfSent "handover to eps may tell the location") where
  sources := [⟨"29.518", "6.4.3.2.4.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.namfReplies [.providePosition] && x.byAmf && x.status == 409 && x.is "the LMF gave location information"
  demands x := positionRows.any fun r => x.json.has r.name
  respected := { sent := namfAnswer .providePosition 409 "{\"cause\":\"HO_TO_EPS\",\"altitude\":30}", told := [("the LMF gave location information", true)] }
  broken := { sent := namfAnswer .providePosition 409 "{\"cause\":\"HO_TO_EPS\"}", told := [("the LMF gave location information", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverToEpsMayTellTheLocation.watch : Watch handoverToEpsMayTellTheLocation where read := amfMessages "handover to eps may tell the location"

end FiveG.Amf
