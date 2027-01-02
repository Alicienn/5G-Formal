import FiveG.Amf.Node

/-! What the tables on the service Nudm_SubscriberDataManagement share: circumstances, tests on strings, and the duties of a network function (29.503 6.1). A condition on the value itself is written with the words of `FiveG/SmPolicy/Conditions.lean`; any other is a text that the sender tells, or that `FiveG/Udm/Service.lean` reads from the message around the value. -/
namespace FiveG.Udm
open FiveG.Sbi
open FiveG.CommonData
open FiveG.Amf (AmfSent AmfDeed amfMessages amfDeeds courseOfAmfMessage courseOfAmfDeed shutOutIn wantedIn openIn)
open FiveG.SmPolicy (PolicyBond PolicyMeaning has saysTrue gives lists feature notSo neededIn offeredIn knownIn givesAttribute bondsFor bondHolds meantIn saysWhatIsWanted meaningsRead)

/-! ## Circumstances that several tables name -/

def inSubscribeRequest : String := "it is in a request to subscribe"
def inSubscribeAnswer : String := "it is in the answer to a request to subscribe"
def onNudm : String := "it goes over the Nudm interface"
def inNotice : String := "it is in a notification of a data change"
def ackPending : String := "it goes to the AMF, and the UE has not acknowledged it yet"
def srvcc : String := "the UE is subscribed to SRVCC from 5G"
def ratLists : String := "the sender supports primaryRatRestrictions and secondaryRatRestrictions"
def mbsrAllowed : String := "the UE may operate as a mobile base station relay"
def smSpecific : String := "the thresholds are about the expected behaviour for session management"
def ethernet : String := "pduSessionTypes has the value ETHERNET"
def awayFromHome : String := "the consumer is neither in the home network nor in a network equivalent to it"
def onSharedData : String := "the subscription is to shared data"
def reportAsked : String := "the request asked for a report at once"
def acksSor : String := "it acknowledges the steering of roaming"
def acksUpu : String := "it acknowledges the update of the UE parameters"
def fromSmf : String := "the consumer is an SMF"
def inAmData : String := "it is inside the access and mobility data"
def inPpData : String := "it is inside the data for parameter provision"
def contextsWatched : String := "monitoredResourceUris has the context in AMF data or in SMF data"
def ueIsSupi : String := "the resource names the UE by a SUPI"
def ueIsGpsi : String := "the resource names the UE by a GPSI"
def afAsked : String := "the request names an AF or what the AF uses"
def afGpsi : String := "the UDR gave a GPSI of its own for the AF"

/-! ## Tests on strings -/

/-- So many binary digits. -/
def bitsIn (n : Nat) (s : String) : Bool := charsIn (fun c => c == '0' || c == '1') n n s.toList
def isOctalDigit (s : String) : Bool := charsIn (fun c => '0' ≤ c && c ≤ '7') 1 1 s.toList
/-- Four hexadecimal digits, the letters as capitals. -/
def isChargingText (s : String) : Bool := charsIn (fun c => c.isDigit || ('A' ≤ c && c ≤ 'F')) 4 4 s.toList
/-- A share of one with two decimals, from 0.00 to 1.00. -/
def isShareOfOne (s : String) : Bool := s == "1.00" || (after "0." s).any (charsIn Char.isDigit 2 2)
/-- Five or six digits for the home network, a hyphen and a local identifier. -/
def isSharedDataId (s : String) : Bool := charsIn Char.isDigit 5 6 (s.toList.takeWhile (· != '-')) && 2 ≤ (s.toList.dropWhile (· != '-')).length
/-- An external group identifier behind its prefix: two parts that are not empty, around the only at sign. -/
def isExtGroup (s : String) : Bool := (after "extgroupid-" s).any fun r => match cut '@' (String.ofList r) with | [a, b] => a != "" && b != "" | _ => false
/-- A string of so many characters at most. -/
def hasAtMost (n : Nat) (s : String) : Bool := s.toList.length ≤ n
example : ["0.50", "1.00", "1.01", "0.5", "0.00"].map isShareOfOne = [true, true, false, false, true] := by decide +kernel
example : ["12345-a", "1234-a", "123456-", "123456-b-c"].map isSharedDataId = [true, false, false, true] := by decide +kernel

/-! ## Objects, cases and duties -/

/-- The cases of the table that are there for this value, of the attributes that it has. -/
def casesIn {a : String} (l : List CommonCase) (x : CommonValue a) : List CommonCase := l.filter fun c => c.type == x.type && x.value.has c.field && SmPolicy.holdsIn x c.occasion

/-- Something that a network function does, or does not, in one of these cases, each a list of circumstances that hold together. `who`: the types of network functions that it concerns, none for all of them.
From: 29.503 6.1.3, 29.503 6.1.6
Differs: FiveG.CommonData.CommonDuty, which does not say who does it -/
structure UdmDuty where
  who : List String
  deed : String
  cases : List (List String)
/-- The table has the deed for this network function, in circumstances that hold. -/
def dueIn {a : String} (l : List UdmDuty) (x : AmfDeed a) : Bool := x.isNf && l.any fun d => (d.who.isEmpty || d.who.contains x.nfType) && d.deed == x.deed && d.cases.any x.holds

end FiveG.Udm
