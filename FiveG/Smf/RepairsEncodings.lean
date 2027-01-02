import FiveG.Smf.Service
import FiveG.SmPolicy.Shared
import FiveG.Sbi.Abnf

/-! How the NAS elements that the PDU session service of the SMF carries in base64 within its JSON objects are laid out: the QoS rules, the protocol description, the QoS flow description, and the security of a DNS server (29.502 6.1.6.2; 24.501 9.11.4, 24.008 10.5.6.3). -/
namespace FiveG.Smf
open FiveG.Sbi
open FiveG.CommonData
open FiveG.SmPolicy (valuesAlong)

/-- The octets written in base64, with or without padding. -/
def octetsIn (s : String) : List Nat := (unbase64 ((s.toList.filter (· != '=')).map fun c => if c == '+' then '-' else c)).map UInt8.toNat
/-- Entries fill the octets exactly. Each entry has `before` octets, then its length in two octets, then as many octets as this says, at least one, which pass `ok`. -/
def entriesFill (before : Nat) (ok : List Nat → Bool) : (fuel : Nat) → List Nat → Bool
  | 0, _ => false
  | n + 1, l => match l.drop before with
    | h :: k :: r => let m := 256 * h + k; 1 ≤ m && m ≤ r.length && ok (r.take m) && (m == r.length || entriesFill before ok n (r.drop m))
    | _ => false
/-- So many parameters fill the octets exactly, each an identifier, a length in one octet and its contents. -/
def parametersFill : (count : Nat) → List Nat → Bool
  | 0, l => l.isEmpty
  | n + 1, l => match l with
    | _ :: m :: r => m ≤ r.length && parametersFill n (r.drop m)
    | _ => false
/-- The contents of a QoS rule begin with an operation code that is not reserved, in their first three bits.
From: 24.501 9.11.4.13 -/
def hasRuleOperation (l : List Nat) : Bool := l.head?.any fun o => 1 ≤ o / 32 && o / 32 ≤ 6
/-- One QoS flow description in its element from octet 1: the identifier of the element, the length of what follows in two octets, the QFI, the operation code, the number of parameters in the last six bits, and the parameters.
From: 24.501 9.11.4.12 -/
def isOneFlowDescription (l : List Nat) : Bool := match l with
  | _ :: h :: k :: _ :: _ :: e :: r => 256 * h + k == r.length + 3 && parametersFill (e % 64) r
  | _ => false
/-- A container of protocol configuration options for the security of a DNS server: its identifier, 0031 in hexadecimal, its length in two octets, and its contents.
From: 24.008 10.5.6.3.1 -/
def isDnsContainer (l : List Nat) : Bool := l.take 2 == [0, 49] && entriesFill 2 (fun _ => true) 1 l

/-- The types with NAS elements for the UE in base64.
From: 29.502 6.1.6.2.19, 29.502 6.1.6.2.20, 29.502 6.1.6.2.21 -/
def flowTypesWithElements : List String := ["QosFlowSetupItem", "QosFlowAddModifyRequestItem", "QosFlowReleaseRequestItem"]
/-- Each of the three attributes that is there and not empty has the layout of its element: QoS rules, each with its identifier before its length; protocol descriptions, each with its length first; and one QoS flow description. -/
def flowElementsAreLaidOut (j : Json) : Bool :=
  let ok (f : String) (p : List Nat → Bool) := (valuesAlong [f] j).all fun v => plainText v == "" || p (octetsIn (plainText v))
  ok "qosRules" (fun l => entriesFill 1 hasRuleOperation l.length l) && ok "protocDesc" (fun l => entriesFill 0 (fun _ => true) l.length l) && ok "qosFlowDescription" isOneFlowDescription

/-- In the items of a QoS flow that is set up, changed or released, `qosRules` and `protocDesc` begin with the octet behind the length of their element in 24.501, and so with the first QoS rule or protocol description, and their entries fill them exactly; `qosFlowDescription` is the whole element with its identifier and its length, and has one QoS flow description only. Empty QoS rules, which an SM context that is transferred has, are left aside. -/
abbrev elementsForTheUeKeepTheirLayout : Rule (CommonValue "elements for the ue keep their layout") where
  sources := [⟨"29.502", "6.1.6.2.19"⟩, ⟨"29.502", "6.1.6.2.20"⟩, ⟨"29.502", "6.1.6.2.21"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := flowTypesWithElements.contains x.type && ["qosRules", "protocDesc", "qosFlowDescription"].any x.value.has
  demands x := flowElementsAreLaidOut x.value
  respected := { type := "QosFlowSetupItem", value := readJson "{\"qfi\":1,\"qosRules\":\"AQAGMTEBAf8B\",\"qosFlowDescription\":\"eQAGASBBAQEJ\"}" }
  broken := { type := "QosFlowSetupItem", value := readJson "{\"qfi\":1,\"qosRules\":\"egAJAQAGMTEBAf8B\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsForTheUeKeepTheirLayout.watch : Watch elementsForTheUeKeepTheirLayout where read := sessionValues "elements for the ue keep their layout"

/-- Each entry of `vEasdfSecurityInfo` and `localDnsSecurityInfo` is the container of 24.008 for the security of a DNS server whose length takes two octets, and its contents have this length. -/
abbrev dnsSecurityIsALongContainer : Rule (CommonValue "dns security is a long container") where
  sources := [⟨"29.502", "6.1.6.2.72"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "HrsboInfoFromVplmn" && ["vEasdfSecurityInfo", "localDnsSecurityInfo"].any x.value.has
  demands x := (["vEasdfSecurityInfo", "localDnsSecurityInfo"].flatMap fun f => valuesAlong [f] x.value).all fun v => isDnsContainer (octetsIn (plainText v))
  respected := { type := "HrsboInfoFromVplmn", value := readJson "{\"vEasdfSecurityInfo\":[\"ADEAAwAAAQ==\"]}" }
  broken := { type := "HrsboInfoFromVplmn", value := readJson "{\"vEasdfSecurityInfo\":[\"ADEDAAAB\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnsSecurityIsALongContainer.watch : Watch dnsSecurityIsALongContainer where read := sessionValues "dns security is a long container"

end FiveG.Smf
