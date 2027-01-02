import FiveG.Mac.SidelinkHarq

/-! Multiplexing and assembly for the sidelink (38.321 5.22.1.4), and the requests and reports of the sidelink: SR (5.22.1.5), SL-BSR (5.22.1.6), SL-CSI reporting (5.22.1.7), IUC request and information (5.22.1.9, 5.22.1.10), SL-PRS resource request (5.22.1.12).

## How a course says it

* A new sidelink transmission goes through logical channel prioritization: the cause `slLcp p bytes`, `p` the Sidelink process and `bytes` the size of the grant. A logical channel belongs to a destination: `slLcOf lc dst`. Its configuration is told about it: `"sl-Priority"`, `"sl-PrioritisedBitRate"` and so on, its data by `dataOf`, its SBj by `sbjOf`.
* A MAC CE or an SL-PRS that waits for a destination is `slItem kind dst priority`.
* The entity chooses `choosesDestination p dst` and `choosesSlChannel lc`, and gives bytes to a channel in round 1 (SBj > 0) or 2: `servesSl lc bytes round`.
* A report triggered and not cancelled is a `pendingFact`; a pending SR for it is `slPendingSr kind about`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Logical channel prioritization -/

def slLcp (p : String) (bytes : Int) : Act := { verb := "makes a new sidelink transmission", about := p, numbers := [bytes] }
def isSlLcp (s : Step) : Bool := causeIs "makes a new sidelink transmission" s
def slLcOf (lc dst : String) : Act := fact "the logical channel of a destination" dst lc
def slChannels (m : Memory) : List (String × String) := (m.facts.filter fun f => f.verb == "is" && f.name == "the logical channel of a destination").map fun f => (f.about, f.value)
def slPriority := "sl-Priority"
def sPbr := "sl-PrioritisedBitRate"
def sPbrInfinity := "sl-PrioritisedBitRate infinity"
def sBucket := "sl-BucketSizeDuration"
def slTypeOneAllowed := "sl-configuredGrantType1Allowed"
def slAllowedCg := "sl-AllowedCG-List"
def slFeedbackParam := "sl-HARQ-FeedbackEnabled"
def slItem (kind dst : String) (priority : Int) : Act := { fact "waiting with a sidelink item for the destination" kind (kind ++ " for " ++ dst) with numbers := [priority] }
/-- The priorities of the items of a destination that count: the SL-PRSs, the MAC CEs. With a shared COT, a MAC CE waits only if its CAPC value suits the COT. -/
def itemPriorities (m : Memory) (dst : String) (prs ces : Bool) : List Int := (m.facts.filter fun f => f.verb == "is" && f.name == "waiting with a sidelink item for the destination" && f.about == f.value ++ " for " ++ dst && (if f.value == slPrs then prs else ces)).flatMap (·.numbers)
def choosesDestination (p dst : String) : Act := { verb := "selects the destination", name := dst, about := p }
def choosesSlChannel (lc : String) : Act := { verb := "selects the sidelink logical channel", about := lc }
def servesSl (lc : String) (bytes round : Int) : Act := { verb := "includes sidelink data in the MAC PDU", about := lc, numbers := [bytes, round] }
/-- The kind of a destination: associated with NR sidelink discovery, with BRID or DAA of A2X communication. -/
def dstKind (kind dst : String) : Act := fact "a destination associated with" kind dst
def kindOfDst (m : Memory) (dst : String) : String := ((m.get "is" "a destination associated with" dst).map (·.value)).getD ""
/-- SL DRX is applied for the destination, which is not in its SL Active time at this transmission occasion. -/
def dstAsleep (dst : String) : Act := fact "a destination outside its SL Active time at the occasion" "" dst
/-- The grant of the process: a configured grant Type 1, and the index of a configured grant. -/
def slOnTypeOne (p : String) : Act := slTx "on a configured sidelink grant Type 1" p
def slCgIndex (p : String) (i : Int) : Act := known "index of the configured sidelink grant" i p
/-- The entity uses a shared COT, with type-2 LBT; its CAPC value; the destination agrees with the Layer-1 IDs and cast type of the COT initiator. -/
def slUsesCot := "within a COT shared by another UE, which the entity decides to use"
def cotReceived := fact "past the reception of COT sharing information from lower layers"
def cotCapc (v : Int) : Act := known "CAPC value of the COT sharing information" v
def slCapc := "CAPC value"
def cotMatches (dst : String) : Act := fact "a destination that matches the Layer-1 IDs and the cast type of the shared COT" "" dst
/-- With several carriers and mode 2: the carrier of the SCI is not allowed for the channel, or its CBR is above sl-threshCBR-FreqReselection of its priority. -/
def slCarrierBars (lc : String) : Act := fact "barred from the carrier of the SCI by its carriers or its CBR threshold" "" lc
def pdusWithPsfch (m : Memory) (p : String) : Bool := m.pool withPsfch (poolOf m p)
def slHasData (m : Memory) (lc : String) : Bool := (m.knows "data available for transmission" lc).any (0 < ·)
def sbjNow (m : Memory) (lc : String) : Int := (m.knows "SBj" lc).getD 0
def feedbackOn (m : Memory) (lc : String) : Bool := m.param slFeedbackParam lc == some 1
/-- The conditions on a logical channel that count both for the destination and for the channels: data, configured grant Type 1, list of configured grants, CAPC of a shared COT; and the carrier, always for the channels, but for the destination only in the general case. -/
def slChannelFits (m : Memory) (p lc : String) (carrier : Bool := true) : Bool :=
  slHasData m lc && (!m.is (slOnTypeOne p) || (m.param slTypeOneAllowed lc).all (· == 1)) && ((m.knows "index of the configured sidelink grant" p).all fun i => (listParam m slAllowedCg lc).all (·.contains i))
  && !(carrier && m.is severalCarriers && m.is (slCarrierBars lc)) && (!m.slt slUsesCot p || (match m.param slCapc lc, m.knows "CAPC value of the COT sharing information" with | some c, some t => c ≤ t | _, _ => true))
/-- For the destination, SBj counts too, and the feedback when the grant has no PSFCH. In a pool for A2X communication, only the data and SBj count. -/
def slEligible (m : Memory) (p lc : String) : Bool :=
  let positive := sbjNow m lc > 0 || !(slChannels m).any fun c => sbjNow m c.1 > 0
  if m.pool forA2x (poolOf m p) then slHasData m lc && positive else slChannelFits m p lc (!(m.slt slUsesCot p || m.anyPool forDiscovery || m.anyPool forA2x)) && positive && (m.pool forDiscovery (poolOf m p) || pdusWithPsfch m p || !feedbackOn m lc)
/-- The priorities with which a destination competes. -/
def dstPriorities (m : Memory) (p dst : String) : List Int :=
  if m.pool dedicatedPrs (poolOf m p) then itemPriorities m dst true false
  else ((slChannels m).filter fun c => c.2 == dst && slEligible m p c.1).filterMap (fun c => m.param slPriority c.1) ++ (if m.pool forA2x (poolOf m p) || m.pool forDiscovery (poolOf m p) then [] else itemPriorities m dst (!m.slt slUsesCot p) true)
/-- The destination may be chosen for this grant, its priority aside. -/
def dstAllowed (m : Memory) (p dst : String) : Bool :=
  let kind := kindOfDst m dst; let pool := poolOf m p
  dstPriorities m p dst != [] && (if m.pool dedicatedPrs pool then true else if m.slt slUsesCot p then m.is (cotMatches dst)
  else if m.pool forDiscovery pool then kind == discoveryData && !m.is (dstAsleep dst)
  else if m.pool forA2x pool then (kind == bridData && m.pool forBrid pool) || (kind == daaData && m.pool forDaa pool)
  else !m.is (dstAsleep dst) && (kind == "" || !(m.anyPool forDiscovery || m.anyPool forA2x)))
def allDestinations (m : Memory) : List String := ((slChannels m).map (·.2) ++ (m.facts.filterMap fun f => if f.verb == "is" && f.name == "waiting with a sidelink item for the destination" then some ((f.about.drop (f.value.length + 5)).toString) else none)).eraseDups
def bestPriority (m : Memory) (p : String) : Option Int := leastOf ((allDestinations m).filter (dstAllowed m p ·) |>.flatMap (dstPriorities m p))

/-- For each SCI of a new transmission, the destination chosen has the item of the highest priority among those of the destinations allowed: its logical channels that satisfy the conditions of the grant and, outside the pools for discovery and A2X, its MAC CEs and pending SL-PRSs.
The conditions on a channel: data available; SBj > 0 if any channel has SBj > 0; sl-configuredGrantType1Allowed true if configured, for a configured grant Type 1; the grant in sl-AllowedCG-List, if configured; feedback disabled if the grant has no PSFCH; with several carriers in mode 2, without pools for discovery or A2X nor a shared COT, a carrier and a CBR allowed for it; in a pool for A2X, only the first two; with a shared COT, a CAPC value not above that of the COT.
The destinations allowed: with a shared COT, those that match its Layer-1 IDs and cast type; for a grant of a discovery pool, those of discovery; of an A2X pool, those of BRID or DAA as the pool says; else, those of neither when such pools are configured; on a Dedicated SL-PRS pool, those with a pending SL-PRS. Except with a shared COT, an A2X pool or a Dedicated pool, a destination with SL DRX is in its Active time. In a discovery pool, the priority does not count. With COT sharing information received and not used, the text asks nothing. -/
abbrev slDestinationChosen : Rule (Answer "slDestinationChosen") where
  sources := [⟨"38.321", "5.22.1.4.1.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := bestPriority x.m x.act.about ≠ none ∧ (x.m.is cotReceived && !x.m.slt slUsesCot x.act.about && !x.m.pool dedicatedPrs (poolOf x.m x.act.about)) = false
  demands x := (let p := x.act.about; dstAllowed x.m p x.act.name && (x.m.pool forDiscovery (poolOf x.m p) || (bestPriority x.m p).all (dstPriorities x.m p x.act.name).contains)) = true
  respected := { m := { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE C", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5"] }, act := choosesDestination "SL 1" "UE B", cause := slLcp "SL 1" 100, did := [choosesDestination "SL 1" "UE B"] }
  broken := { m := { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE C", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5"] }, act := choosesDestination "SL 1" "UE C", cause := slLcp "SL 1" 100, did := [choosesDestination "SL 1" "UE C"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDestinationChosen.watch : Watch slDestinationChosen where read := look (answeringAll "slDestinationChosen" (fun s => s.isDeed "selects the destination"))

def chosenDst {k : String} (x : Answer k) : Option String := (x.did.find? fun a => a.verb == "selects the destination" && a.about == x.act.about).map (·.name)
/-- The channels of a destination that the grant admits, feedback aside; the feedback that the PDU then has. -/
def admitted (m : Memory) (p dst : String) : List String := ((slChannels m).filter fun c => c.2 == dst && slChannelFits m p c.1).map (·.1)
def slPsfchCapable := fact "capable of PSFCH reception"
def pduFeedbackWanted (m : Memory) (p dst : String) : Bool :=
  let l := admitted m p dst; pdusWithPsfch m p && m.is slPsfchCapable && l.any fun lc => feedbackOn m lc && l.all fun o => (m.param slPriority lc).getD 0 ≤ (m.param slPriority o).getD 0
def slChosen (m : Memory) (p dst : String) : List String := (admitted m p dst).filter fun lc => feedbackOn m lc == pduFeedbackWanted m p dst

/-- Outside a Dedicated SL-PRS pool, the logical channels selected are exactly those of the chosen destination with: data available; sl-configuredGrantType1Allowed true if configured, for a configured grant Type 1; the configured grant in sl-AllowedCG-List, if configured; with several carriers in mode 2, a carrier allowed and a CBR not above their threshold; a CAPC value not above that of a shared COT in use;
and sl-HARQ-FeedbackEnabled as in the highest-priority channel that satisfies these conditions, when PSFCH is configured for the grant and the UE can receive it, or else disabled. -/
abbrev slChannelsChosen : Rule (Answer "slChannelsChosen") where
  sources := [⟨"38.321", "5.22.1.4.1.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.pool dedicatedPrs (poolOf x.m x.act.about) = false ∧ (chosenDst x).isSome = true
  demands x := ∀ dst ∈ chosenDst x, (slChannels x.m).all (fun c => x.exactly (choosesSlChannel c.1) (c.2 == dst && (slChosen x.m x.act.about dst).contains c.1)) = true
  respected := answer _ (slLcp "SL 1" 100) [choosesDestination "SL 1" "UE B", choosesSlChannel "SLCH 4", servesSl "SLCH 4" 50 2] { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5", configured slAllowedCg [3] "SLCH 5", slCgIndex "SL 1" 1] }
  broken := answer _ (slLcp "SL 1" 100) [choosesDestination "SL 1" "UE B", choosesSlChannel "SLCH 4", choosesSlChannel "SLCH 5"] { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slFeedbackParam [1] "SLCH 5", configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slChannelsChosen.watch : Watch slChannelsChosen where read := look (answeringAll "slChannelsChosen" (isSlLcp))

def slServed {k : String} (x : Answer k) (round : Int) : List (String × Int) := (x.did.filter fun a => a.verb == "includes sidelink data in the MAC PDU" && a.at 1 == some round).map fun a => (a.about, a.num.getD 0)
def slTotal (l : List (String × Int)) (lc : String) : Int := (l.filter (·.1 == lc)).foldl (fun s p => s + p.2) 0
def slPrio (m : Memory) (lc : String) : Int := (m.param slPriority lc).getD 0
def slDataOf (m : Memory) (lc : String) : Int := (m.knows "data available for transmission" lc).getD 0
/-- SBj of a channel when the grant is processed: as set for this transmission, or as known. -/
def slWhole {k : String} (x : Answer k) (lc : String) : Int := slTotal (slServed x 1) lc + slTotal (slServed x 2) lc

/-- The MAC PDU of one SCI has data only of logical channels with the same pair of Source and Destination Layer-2 IDs, the destination chosen, for one of unicast, groupcast and broadcast; and never data of channels with sl-HARQ-FeedbackEnabled enabled together with data of channels where it is disabled. -/
abbrev slMultiplexedTogether : Rule (Answer "slMultiplexedTogether") where
  sources := [⟨"38.321", "5.22.1.4.0"⟩, ⟨"38.321", "5.22.1.4.1.3"⟩, ⟨"38.321", "5.22.1.4.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := slServed x 1 ++ slServed x 2 ≠ []
  demands x := (let l := ((slServed x 1 ++ slServed x 2).map (·.1)).eraseDups
    l.all fun a => ((chosenDst x).all fun d => (slChannels x.m).all fun c => c.1 != a || c.2 == d) && l.all fun b => ((slChannels x.m).lookup a == (slChannels x.m).lookup b) && feedbackOn x.m a == feedbackOn x.m b) = true
  respected := answer _ (slLcp "SL 1" 100) [choosesDestination "SL 1" "UE B", servesSl "SLCH 4" 50 2, servesSl "SLCH 5" 50 2] { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [2] "SLCH 5"] }
  broken := answer _ (slLcp "SL 1" 100) [choosesDestination "SL 1" "UE B", servesSl "SLCH 4" 50 2, servesSl "SLCH 5" 50 2] { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE C", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slMultiplexedTogether.watch : Watch slMultiplexedTogether where read := look (answeringAll "slMultiplexedTogether" (isSlLcp))

/-- In the first round, resources go to selected logical channels with SBj > 0 only, in decreasing order of priority, none of them passed over; a channel whose sPBR is infinite gets all its data before the sPBR of a channel of lower priority is served; then SBj of each channel decreases by the total size of the MAC SDUs served to it here. -/
abbrev slFirstRound : Rule (Answer "slFirstRound") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := slServed x 1 ≠ []
  demands x := (let l := slServed x 1; (l.all fun c => sbjNow x.m c.1 > 0 && !x.skips (choosesSlChannel c.1)) && ordered (fun a b => slPrio x.m a.1 ≤ slPrio x.m b.1) l
    && (l.all fun c => (slChannels x.m).all fun h => !(x.does (choosesSlChannel h.1) && sbjNow x.m h.1 > 0 && 0 < slDataOf x.m h.1 && slPrio x.m h.1 < slPrio x.m c.1) || slTotal l h.1 > 0)
    && (l.all fun c => !x.m.has sPbrInfinity c.1 || slTotal l c.1 ≥ slDataOf x.m c.1 || l.all fun o => slPrio x.m o.1 ≤ slPrio x.m c.1)
    && ((l.map (·.1)).eraseDups.all fun lc => x.gives "SBj" (sbjNow x.m lc - slTotal l lc) lc)) = true
  respected := answer _ (slLcp "SL 1" 100) [servesSl "SLCH 4" 50 1, servesSl "SLCH 5" 20 1, sets "SBj" (-10) "SLCH 4", sets "SBj" 0 "SLCH 5"] { facts := [dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5", sbjOf "SLCH 4" 40, sbjOf "SLCH 5" 20] }
  broken := answer _ (slLcp "SL 1" 100) [servesSl "SLCH 5" 20 1, servesSl "SLCH 4" 50 1] { facts := [dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5", sbjOf "SLCH 4" 40, sbjOf "SLCH 5" 20] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slFirstRound.watch : Watch slFirstRound where read := look (answeringAll "slFirstRound" (isSlLcp))

/-- If resources remain, the selected logical channels are served in strictly decreasing order of priority, whatever their SBj: a channel gets resources in this round only when every selected channel of higher priority has no data left. -/
abbrev slSecondRound : Rule (Answer "slSecondRound") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := slServed x 2 ≠ []
  demands x := (ordered (fun a b => slPrio x.m a.1 ≤ slPrio x.m b.1) (slServed x 2) && (slServed x 2).all fun c => !x.skips (choosesSlChannel c.1) && (slChannels x.m).all fun h => !(x.does (choosesSlChannel h.1) && slPrio x.m h.1 < slPrio x.m c.1 && slWhole x h.1 < slDataOf x.m h.1)) = true
  respected := answer _ (slLcp "SL 1" 80) [choosesSlChannel "SLCH 4", choosesSlChannel "SLCH 5", servesSl "SLCH 4" 50 2, servesSl "SLCH 5" 30 2] { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5"] }
  broken := answer _ (slLcp "SL 1" 80) [choosesSlChannel "SLCH 4", choosesSlChannel "SLCH 5", servesSl "SLCH 4" 30 2, servesSl "SLCH 5" 50 2] { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSecondRound.watch : Watch slSecondRound where read := look (answeringAll "slSecondRound" (isSlLcp))

/-- In the second round, selected logical channels of equal priority should be served equally: none gets more than another that has data left. -/
abbrev slEqualPriority : Rule (Answer "slEqualPriority") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .should
  actors := ["MAC entity"]
  applies x := slServed x 2 ≠ []
  demands x := ((slServed x 2).all fun c => (slChannels x.m).all fun h => !(x.does (choosesSlChannel h.1) && slPrio x.m h.1 == slPrio x.m c.1 && slWhole x h.1 < slDataOf x.m h.1 && slTotal (slServed x 2) h.1 < slTotal (slServed x 2) c.1)) = true
  respected := answer _ (slLcp "SL 1" 60) [choosesSlChannel "SLCH 4", choosesSlChannel "SLCH 5", servesSl "SLCH 4" 30 2, servesSl "SLCH 5" 30 2] { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [2] "SLCH 5"] }
  broken := answer _ (slLcp "SL 1" 60) [choosesSlChannel "SLCH 4", choosesSlChannel "SLCH 5", servesSl "SLCH 4" 50 2, servesSl "SLCH 5" 10 2] { facts := [slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", dataOf "SLCH 4" 50, dataOf "SLCH 5" 50, configured slPriority [2] "SLCH 4", configured slPriority [2] "SLCH 5"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slEqualPriority.watch : Watch slEqualPriority where read := look (answeringAll "slEqualPriority" (isSlLcp))

/-- The upper bound of the sidelink bucket, sPBR × sBSD, and what SBj has gained since its last increment, sPBR × T: both in bytes. -/
def slBucket (lc : String) (v : Int) : Act := known "sidelink bucket size" v lc
def slGain (lc : String) (v : Int) : Act := known "sidelink bucket gain since the last increment" v lc

/-- Before every instance of the sidelink logical channel prioritization, SBj of each logical channel is incremented by sPBR × T, T being the time since it was last incremented, and set to the sidelink bucket size, sPBR × sBSD, if it is greater. -/
abbrev sbjUpdated : Rule (Answer "sbjUpdated") where
  sources := [⟨"38.321", "5.22.1.4.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (slChannels x.m).any (fun c => (x.m.knows "sidelink bucket size" c.1).isSome && (x.m.knows "sidelink bucket gain since the last increment" c.1).isSome) = true
  demands x := ((slChannels x.m).all fun c => match x.m.knows "sidelink bucket size" c.1, x.m.knows "sidelink bucket gain since the last increment" c.1 with
    | some size, some gain => !x.skips (sets "SBj" (min size (sbjNow x.m c.1 + gain)) c.1) && (x.did.find? fun a => a.verb == "sets" && a.name == "SBj" && a.about == c.1).all fun a => a.num == some (min size (sbjNow x.m c.1 + gain)) | _, _ => true) = true
  respected := answer _ (slLcp "SL 1" 60) [sets "SBj" 100 "SLCH 4"] { facts := [slLcOf "SLCH 4" "UE B", sbjOf "SLCH 4" 80, slBucket "SLCH 4" 100, slGain "SLCH 4" 50] }
  broken := answer _ (slLcp "SL 1" 60) [sets "SBj" 130 "SLCH 4"] { facts := [slLcOf "SLCH 4" "UE B", sbjOf "SLCH 4" 80, slBucket "SLCH 4" 100, slGain "SLCH 4" 50] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sbjUpdated.watch : Watch sbjUpdated where read := look (answeringAll "sbjUpdated" (isSlLcp))

def slChannelEstablished (lc : String) : Act := { verb := "establishes a sidelink logical channel", about := lc }

/-- When a sidelink logical channel is established, its SBj is initialised to zero. -/
abbrev sbjInitialised : Rule (Answer "sbjInitialised") where
  sources := [⟨"38.321", "5.22.1.4.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.gives "SBj" 0 x.act.about = true
  respected := answer _ (slChannelEstablished "SLCH 4") [sets "SBj" 0 "SLCH 4"]
  broken := answer _ (slChannelEstablished "SLCH 4") [sets "SBj" 10 "SLCH 4"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sbjInitialised.watch : Watch sbjInitialised where read := look (answeringAll "sbjInitialised" (causeIs "establishes a sidelink logical channel"))

/-- An RLC SDU of a sidelink channel is segmented: the bytes of the segment, of the whole SDU (or partially transmitted SDU, or retransmitted RLC PDU), and what the grant still had for it. -/
def segmentsSl (lc : String) (segment whole left : Int) : Act := { verb := "segments a sidelink RLC SDU", about := lc, numbers := [segment, whole, left] }
def isSlSegment (s : Step) : Bool := s.isDeed "segments a sidelink RLC SDU"

/-- An RLC SDU, a partially transmitted SDU or a retransmitted RLC PDU should not be segmented if the whole of it fits into the remaining resources. -/
abbrev slWholeSdu : Rule (Answer "slWholeSdu") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := True
  demands x := (match x.act.numbers with | [_, whole, left] => left < whole | _ => true) = true
  respected := { m := {}, act := segmentsSl "SLCH 4" 40 100 40, cause := slLcp "SL 1" 60 }
  broken := { m := {}, act := segmentsSl "SLCH 4" 40 50 60, cause := slLcp "SL 1" 60 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slWholeSdu.watch : Watch slWholeSdu where read := look (answeringAll "slWholeSdu" (isSlSegment))

/-- If an RLC SDU of a sidelink logical channel is segmented, the segment is as large as the grant allows. -/
abbrev slLongestSegment : Rule (Answer "slLongestSegment") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := True
  demands x := (match x.act.numbers with | [segment, whole, left] => segment == min whole left | _ => true) = true
  respected := { m := {}, act := segmentsSl "SLCH 4" 40 100 40, cause := slLcp "SL 1" 60 }
  broken := { m := {}, act := segmentsSl "SLCH 4" 30 100 40, cause := slLcp "SL 1" 60 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLongestSegment.watch : Watch slLongestSegment where read := look (answeringAll "slLongestSegment" (isSlSegment))

/-- The sidelink MAC PDU is made: with these MAC CEs (`slCeIn`), this many bytes of data and of padding. -/
def makesSlPdu (p : String) (data padding : Int) : Act := { verb := "generates a sidelink MAC PDU", about := p, numbers := [data, padding] }
def isSlPdu (s : Step) : Bool := s.isDeed "generates a sidelink MAC PDU"
def slCeIn (p : String) : Act := slTx "with a Sidelink MAC CE generated for this PSSCH transmission" p
def slGrantSize (p : String) (bytes : Int) : Act := known "size of the sidelink grant in bytes" bytes p
def slSomethingAllowed (p : String) : Act := slTx "with data available and allowed for it" p

/-- The UE should maximise the transmission of data: a sidelink MAC PDU has padding only when no data available and allowed is left. -/
abbrev slDataMaximised : Rule (Answer "slDataMaximised") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := (x.act.at 1).any (0 < ·) = true
  demands x := x.m.is (slTx "with data available and allowed left out of its MAC PDU" x.act.about) = false
  respected := { m := {}, act := makesSlPdu "SL 1" 80 20, cause := slLcp "SL 1" 100 }
  broken := { m := { facts := [slTx "with data available and allowed left out of its MAC PDU" "SL 1"] }, act := makesSlPdu "SL 1" 50 50, cause := slLcp "SL 1" 100 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDataMaximised.watch : Watch slDataMaximised where read := look (answeringAll "slDataMaximised" (isSlPdu))

/-- With a sidelink grant of at least 12 bytes and data available and allowed for transmission, the entity does not transmit only padding. -/
abbrev slNotOnlyPadding : Rule (Answer "slNotOnlyPadding") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.knows "size of the sidelink grant in bytes" x.act.about).any (12 ≤ ·) = true ∧ x.m.is (slSomethingAllowed x.act.about) = true
  demands x := (x.act.at 0).any (0 < ·) = true ∨ x.m.is (slCeIn x.act.about) = true
  respected := { m := { facts := [slGrantSize "SL 1" 20, slSomethingAllowed "SL 1"] }, act := makesSlPdu "SL 1" 18 0, cause := slLcp "SL 1" 20 }
  broken := { m := { facts := [slGrantSize "SL 1" 20, slSomethingAllowed "SL 1"] }, act := makesSlPdu "SL 1" 0 18, cause := slLcp "SL 1" 20 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slNotOnlyPadding.watch : Watch slNotOnlyPadding where read := look (answeringAll "slNotOnlyPadding" (isSlPdu))

/-- No sidelink MAC PDU is generated for the HARQ entity when it would have no MAC SDU, none of the Sidelink CSI Reporting, DRX Command, Inter-UE Coordination Request and Inter-UE Coordination Information MAC CEs generated for this PSSCH transmission, and no association with an SL-PRS transmission on a Shared SL-PRS pool. -/
abbrev slEmptyPduSkipped : Rule (Answer "slEmptyPduSkipped") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.act.at 0).any (0 < ·) = true ∨ x.m.is (slCeIn x.act.about) = true ∨ x.m.slt prsAvailable x.act.about = true
  respected := { m := { facts := [slCeIn "SL 1"] }, act := makesSlPdu "SL 1" 0 10, cause := slLcp "SL 1" 20 }
  broken := { m := {}, act := makesSlPdu "SL 1" 0 20, cause := slLcp "SL 1" 20 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slEmptyPduSkipped.watch : Watch slEmptyPduSkipped where read := look (answeringAll "slEmptyPduSkipped" (isSlPdu))

/-- The sidelink items take resources in this order: each by its class. -/
def slOrder : List (List String) := [["data from SCCH"], [slCsiCe], ["Sidelink Inter-UE Coordination Request MAC CE", "Sidelink Inter-UE Coordination Information MAC CE"], [slDrxCommandCe], ["data from STCH", slPrs]]
def slClass (item : String) : Nat := slOrder.findIdx (·.contains item)
/-- The items that wait, and the one that is put in the MAC PDU. -/
def slWaits (item : String) : Act := fact "waiting for a sidelink grant of this destination" item item
def putsSl (item p : String) : Act := { verb := "gives sidelink resources to", name := item, about := p }

/-- In a sidelink MAC PDU, resources go in this order, highest priority first: data from SCCH; the Sidelink CSI Reporting MAC CE; the Sidelink Inter-UE Coordination Request and Information MAC CEs, in any order between them; the Sidelink DRX Command MAC CE; data from any STCH or SL-PRS. -/
abbrev slItemOrder : Rule (Answer "slItemOrder") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := slClass x.act.name < 5
  demands x := (slOrder.flatten.all fun i => !x.m.is (slWaits i) || slClass x.act.name ≤ slClass i) = true
  respected := { m := { facts := [slWaits slCsiCe, slWaits "data from STCH"] }, act := putsSl slCsiCe "SL 1", cause := slLcp "SL 1" 20 }
  broken := { m := { facts := [slWaits slCsiCe, slWaits "data from STCH"] }, act := putsSl "data from STCH" "SL 1", cause := slLcp "SL 1" 20 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slItemOrder.watch : Watch slItemOrder where read := look (answeringAll "slItemOrder" (fun s => s.isDeed "gives sidelink resources to"))

/-- On a grant of a Shared SL-PRS pool with an SL-PRS pending for the chosen destination: whether the data of the channels of higher priority than the SL-PRS all fit with it. -/
def prsFitsWithData (p : String) : Act := slTx "able to carry all the data of higher priority than its pending SL-PRS together with it" p
def checksPrs (p : String) : Act := { verb := "shares a grant of a Shared SL-PRS resource pool with a pending SL-PRS", about := p }
def prsVerdict (p : String) (yes : Bool) : Act := considers "pending SL-PRS" (if yes then "transmitted in the grant" else "not transmitted in the grant") p
def derivesTbs (p : String) (withPrs : Bool) : Act := { verb := "derives the Transport Block Size", about := p, value := if withPrs then "with SL-PRS" else "without SL-PRS" }

/-- For a sidelink grant of a Shared SL-PRS pool, with an SL-PRS pending for the chosen destination, the Transport Block Size is derived first as if the SL-PRS goes in the grant. If all the data of the channels of higher priority than the SL-PRS gets resources, the SL-PRS can be transmitted in the grant; if not, it cannot, and the Transport Block Size is derived without SL-PRS. -/
abbrev slPrsShared : Rule (Answer "slPrsShared") where
  sources := [⟨"38.321", "5.22.1.4.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; let yes := x.m.is (prsFitsWithData p); !x.skips (derivesTbs p true) && tells x [(prsVerdict p true, yes), (prsVerdict p false, !yes), (derivesTbs p false, !yes)]) = true
  respected := answer _ (checksPrs "SL 1") [derivesTbs "SL 1" true, prsVerdict "SL 1" false, derivesTbs "SL 1" false]
  broken := answer _ (checksPrs "SL 1") [derivesTbs "SL 1" true, prsVerdict "SL 1" true]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPrsShared.watch : Watch slPrsShared where read := look (answeringAll "slPrsShared" (causeIs "shares a grant of a Shared SL-PRS resource pool with a pending SL-PRS"))

/-! ## SL-BSR (5.22.1.6) -/

def slRetxBsr := "sl-retxBSR-Timer"
def slPeriodicBsr := "sl-periodicBSR-Timer"
def slSrDelay := "sl-logicalChannelSR-DelayTimer"
def slSrDelayApplied := "sl-logicalChannelSR-DelayTimerApplied"
def regularSl := "Regular SL-BSR"
def periodicSl := "Periodic SL-BSR"
def paddingSl := "Padding SL-BSR"
def slLcgOf (lc : String) (g : Int) : Act := configured "sl-LogicalChannelGroup" [g] lc
def inSlLcg (m : Memory) (lc : String) : Bool := (m.param "sl-LogicalChannelGroup" lc).isSome
/-- SL data becomes available to the MAC entity for this channel; `dataOf` says what the others have. -/
def slDataComes (lc : String) : Act := { verb := "gets SL data available", about := lc }
/-- RRC configures this sidelink resource allocation mode. -/
def rrcSlMode (n : Int) : Act := { fromUpper "sidelink resource allocation mode" with numbers := [n] }
/-- UL padding: bits that remain after a Padding BSR has been triggered, and the size of an SL-BSR with its subheader. -/
def slPaddingBits (bits size : Int) : Act := { verb := "has UL padding bits after a Padding BSR", numbers := [bits, size] }
def busySl (m : Memory) : List String := ((slChannels m).map (·.1)).filter fun lc => inSlLcg m lc && slHasData m lc
def slDstOf (m : Memory) (lc : String) : String := ((slChannels m).lookup lc).getD ""
/-- The kind of SL-BSR that the event triggers, if any. -/
def slBsrWanted (m : Memory) (a : Act) : List String :=
  if a.verb == "is told by upper layers" then (if a.num == some 1 && !m.is slModeOne && (slChannels m).any (fun c => slHasData m c.1) then [regularSl] else [])
  else if !m.is slModeOne then []
  else if a.verb == "gets SL data available" then
    let peers := (busySl m).filter fun lc => lc != a.about && slDstOf m lc == slDstOf m a.about
    if inSlLcg m a.about && (peers.isEmpty || peers.all fun lc => slPrio m a.about < slPrio m lc) then [regularSl] else []
  else if a.verb == "has UL padding bits after a Padding BSR" then (if (a.at 1).any fun n => (a.at 0).any (n ≤ ·) then [paddingSl] else [])
  else if a == expires slRetxBsr then (if (busySl m).isEmpty then [] else [regularSl]) else if a == expires slPeriodicBsr then [periodicSl] else []
def isSlBsrEvent (s : Step) : Bool := s.saying == .cause && (["gets SL data available", "has UL padding bits after a Padding BSR"].contains s.act.verb || s.act.name == "sidelink resource allocation mode" || s.act == expires slRetxBsr || s.act == expires slPeriodicBsr)
def triggersSl (kind : String) : Act := triggersReport kind

/-- In mode 1, an SL-BSR is triggered: a Regular one when SL data becomes available for a logical channel of an LCG of a destination and either its priority is higher than those of all the channels with data in the LCGs of that destination, or none of these has data; a Regular one when sl-retxBSR-Timer expires and a channel of an LCG has data; a Periodic one when sl-periodicBSR-Timer expires; a Padding one when the padding bits that remain after a Padding BSR can take the SL-BSR MAC CE with its subheader.
Without mode 1 until then, a Regular one when RRC configures it while SL data is available. At these events, nothing else triggers one. -/
abbrev slBsrTriggered : Rule (Answer "slBsrTriggered") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := tells x ([regularSl, periodicSl, paddingSl].map fun k => (triggersSl k, (slBsrWanted x.m x.act).contains k)) = true
  respected := answer _ (slDataComes "SLCH 4") [triggersSl regularSl] { facts := [slModeOne, slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", slLcgOf "SLCH 4" 1, slLcgOf "SLCH 5" 1, dataOf "SLCH 5" 20, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5"] }
  broken := answer _ (slDataComes "SLCH 4") [triggersSl regularSl] { facts := [slModeOne, slLcOf "SLCH 4" "UE B", slLcOf "SLCH 5" "UE B", slLcgOf "SLCH 4" 1, slLcgOf "SLCH 5" 1, dataOf "SLCH 5" 20, configured slPriority [3] "SLCH 4", configured slPriority [3] "SLCH 5"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrTriggered.watch : Watch slBsrTriggered where read := look (answeringAll "slBsrTriggered" (isSlBsrEvent))

/-- A Regular SL-BSR triggered for this logical channel: as it is known. After sl-retxBSR-Timer, it is the highest-priority channel with data. -/
def regularSlFor (lc : String) : Act := { verb := "takes as the logical channel that triggered the Regular SL-BSR", about := lc }

/-- For a Regular SL-BSR: sl-logicalChannelSR-DelayTimer starts or restarts if RRC configures sl-logicalChannelSR-DelayTimerApplied with value true for the channel that triggered it; else, it stops if it runs. -/
abbrev slBsrDelay : Rule (Answer "slBsrDelay") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let on := x.m.param slSrDelayApplied x.act.about == some 1; x.exactly (starts slSrDelay) on && (on || !x.m.runs slSrDelay || !x.skips (stops slSrDelay))) = true
  respected := { m := { facts := [configured slSrDelayApplied [1] "SLCH 4"] }, act := regularSlFor "SLCH 4", cause := slDataComes "SLCH 4", did := [starts slSrDelay] }
  broken := { m := {}, act := regularSlFor "SLCH 4", cause := slDataComes "SLCH 4", did := [starts slSrDelay] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrDelay.watch : Watch slBsrDelay where read := look (answeringAll "slBsrDelay" (fun s => s.isDeed "takes as the logical channel that triggered the Regular SL-BSR"))

/-- For an SL-BSR triggered by the expiry of sl-retxBSR-Timer, the logical channel that triggered it is taken to be the one of the highest priority with data available at that time. -/
abbrev slBsrAfterRetx : Rule (Answer "slBsrAfterRetx") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.cause = expires slRetxBsr ∧ busySl x.m ≠ []
  demands x := (slHasData x.m x.act.about && (busySl x.m).all fun lc => slPrio x.m x.act.about ≤ slPrio x.m lc) = true
  respected := { m := { facts := [slModeOne, slLcOf "SLCH 4" "UE B", slLcgOf "SLCH 4" 1, dataOf "SLCH 4" 20, configured slPriority [2] "SLCH 4"] }, act := regularSlFor "SLCH 4", cause := expires slRetxBsr }
  broken := { m := { facts := [slModeOne, slLcOf "SLCH 4" "UE B", slLcgOf "SLCH 4" 1, dataOf "SLCH 4" 20, slLcOf "SLCH 5" "UE B", slLcgOf "SLCH 5" 1, dataOf "SLCH 5" 20, configured slPriority [2] "SLCH 4", configured slPriority [3] "SLCH 5"] }, act := regularSlFor "SLCH 5", cause := expires slRetxBsr }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrAfterRetx.watch : Watch slBsrAfterRetx where read := look (answeringAll "slBsrAfterRetx" (fun s => s.isDeed "takes as the logical channel that triggered the Regular SL-BSR"))

def slBsrCe := "SL-BSR MAC CE"
def truncatedSlBsr := "Truncated SL-BSR MAC CE"
/-- An SL-BSR goes in the MAC PDU: full or Truncated, with the buffer status of this number of LCGs. -/
def includesSlBsr (truncated : Bool) (groups : Int) : Act := { includes (if truncated then truncatedSlBsr else slBsrCe) with numbers := [groups] }
def isSlBsrDeed (s : Step) : Bool := s.isDeed "includes in the MAC PDU" slBsrCe || s.isDeed "includes in the MAC PDU" truncatedSlBsr
/-- The UL grant (or its padding): the number of LCGs with data, of prioritized LCGs with data, and of those that fit in an SL-BSR with its subheader. -/
def slLcgCounts (busy prioritized fitting : Int) : Act := { verb := "knows", name := "LCGs with SL data, prioritized ones, and those that fit", numbers := [busy, prioritized, fitting] }
def slGroupCounts (m : Memory) : Option (Int × Int × Int) := (m.get "knows" "LCGs with SL data, prioritized ones, and those that fit").bind fun f => match f.numbers with | [b, p, n] => some (b, p, n) | _ => none
/-- Another BSR of 5.4.5 is triggered and not cancelled; the SL-BSR goes as Padding SL-BSR. -/
def uuBsrPending := fact "with a BSR of 5.4.5 triggered and not cancelled"
def slBsrAsPadding := fact "filling UL padding with a Padding SL-BSR"
def slBsrAlreadyFirst := fact "giving the SL-BSR its prioritized place in logical channel prioritization"

/-- An SL-BSR reports the buffer status of all the LCGs with data when the grant can take it with its subheader; the same for a Padding SL-BSR with the padding bits left. When it cannot, it is a Truncated SL-BSR with as many LCGs with data as possible. For a Regular or Periodic one, while a BSR of 5.4.5 is triggered and not cancelled and the grant cannot take an SL-BSR for even all the prioritized LCGs with data, it is a Truncated SL-BSR with as many prioritized LCGs as possible. -/
abbrev slBsrFormat : Rule (Answer "slBsrFormat") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (slGroupCounts x.m).isSome = true
  demands x := (match slGroupCounts x.m with | some (busy, prioritized, fitting) => if busy ≤ fitting then x.act.name == slBsrCe && x.act.num == some busy
    else x.act.name == truncatedSlBsr && x.act.num == some (if !x.m.is slBsrAsPadding && x.m.is uuBsrPending && !x.m.is slBsrAlreadyFirst && fitting < prioritized then min fitting prioritized else fitting) | none => true) = true
  respected := { m := { facts := [slLcgCounts 4 2 3, pendingFact regularSl, fits slBsrCe] }, act := includesSlBsr true 3, cause := newTxOn "PCell", did := [includesSlBsr true 3, starts slRetxBsr] }
  broken := { m := { facts := [slLcgCounts 3 2 3] }, act := includesSlBsr true 2, cause := newTxOn "PCell" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrFormat.watch : Watch slBsrFormat where read := look (answeringAll "slBsrFormat" (isSlBsrDeed))

def slBsrFirst : Act := { verb := "gives the SL-BSR its prioritized place in logical channel prioritization" }
/-- The entity settles what the UL grant at hand carries of a Regular or Periodic SL-BSR. -/
def sizesSlBsr : Act := { verb := "sizes the SL-BSR against the UL grant" }

/-- A Regular or Periodic SL-BSR not yet prioritized is prioritized for logical channel prioritization when a BSR of 5.4.5 is triggered and not cancelled and the UL grant cannot take an SL-BSR, with its subheader, for all the prioritized LCGs with data. In no other case does this clause prioritize it. -/
abbrev slBsrPutFirst : Rule (Answer "slBsrPutFirst") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (slGroupCounts x.m).isSome = true
  demands x := x.exactly slBsrFirst ((slGroupCounts x.m).any (fun c => c.2.2 < c.2.1) && x.m.is uuBsrPending && !x.m.is slBsrAlreadyFirst) = true
  respected := answer _ (sizesSlBsr) [slBsrFirst] { facts := [slLcgCounts 4 3 2, uuBsrPending] }
  broken := answer _ (sizesSlBsr) [slBsrFirst] { facts := [slLcgCounts 4 2 2, uuBsrPending] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrPutFirst.watch : Watch slBsrPutFirst where read := look (answeringAll "slBsrPutFirst" (causeIs "sizes the SL-BSR against the UL grant"))

def ulHighest := "value of the highest priority of the UL channels with data"
def slHighest := "value of the highest priority of the sidelink channels with data"
def prioritizesLcgs : Act := { verb := "prioritizes the LCGs for the destinations" }

/-- For a Regular or Periodic SL-BSR, the LCGs are prioritized for the destinations when sl-PrioritizationThres is configured and the value of the highest priority of the channels of an LCG with SL data is lower than it, and ul-PrioritizationThres is configured and the value of the highest priority of the channels of an LCG with UL data is equal to or higher than it. They are not otherwise. A lower value is a higher priority. -/
abbrev slLcgsPrioritized : Rule (Answer "slLcgsPrioritized") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.exactly prioritizesLcgs ((match x.m.param slThres, x.m.knows slHighest with | some t, some v => v < t | _, _ => false) && (match x.m.param ulThres, x.m.knows ulHighest with | some t, some v => t ≤ v | _, _ => false)) = true
  respected := { m := { facts := [slModeOne, configured slThres [4], configured ulThres [6], known slHighest 2, known ulHighest 7] }, act := triggersSl periodicSl, cause := expires slPeriodicBsr, did := [triggersSl periodicSl, prioritizesLcgs] }
  broken := { m := { facts := [configured slThres [4], known slHighest 2, known ulHighest 7] }, act := triggersSl periodicSl, cause := expires slPeriodicBsr, did := [prioritizesLcgs] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLcgsPrioritized.watch : Watch slLcgsPrioritized where read := look (answeringAll "slLcgsPrioritized" (fun s => s.isDeed "triggers" regularSl || s.isDeed "triggers" periodicSl))

def pendingSlBsr (m : Memory) : Bool := [regularSl, periodicSl, paddingSl].any fun k => m.is (pendingFact k)
/-- The UL-SCH resources do not suit the channel that triggered the SL-BSR: their subcarrier spacing is not in its sl-AllowedSCS-List, or its sl-MaxPUSCH-Duration is smaller than their PUSCH duration. -/
def slBsrUnsuited := fact "with UL-SCH resources that the channel that triggered the SL-BSR may not use"
def srForSlBsr : Act := triggersSrFor slBsrWord

/-- While an SL-BSR is triggered and not cancelled, when UL-SCH resources for a new transmission can take the SL-BSR MAC CE with its subheader as a result of logical channel prioritization, it is generated, sl-retxBSR-Timer starts or restarts, and sl-periodicBSR-Timer starts or restarts except when all the generated SL-BSRs are Truncated ones. Without a triggered SL-BSR, none is generated. -/
abbrev slBsrSent : Rule (Answer "slBsrSent") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let sent := x.did.filter fun a => a.verb == "includes in the MAC PDU" && (a.name == slBsrCe || a.name == truncatedSlBsr); let due := pendingSlBsr x.m && roomFor x slBsrCe
    (!due || !sent.isEmpty) && (sent.isEmpty || (pendingSlBsr x.m && !x.skips (starts slRetxBsr) && x.exactly (starts slPeriodicBsr) (sent.any (·.name == slBsrCe))))) = true
  respected := answer _ (newTxOn "PCell") [includesSlBsr false 2, starts slRetxBsr, starts slPeriodicBsr] { facts := [pendingFact regularSl, fits slBsrCe] }
  broken := answer _ (newTxOn "PCell") [includesSlBsr true 2, starts slRetxBsr, starts slPeriodicBsr] { facts := [pendingFact regularSl, fits slBsrCe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrSent.watch : Watch slBsrSent where read := look (answeringAll "slBsrSent" (isUlOpportunity))

/-- While a Regular SL-BSR is triggered and not cancelled and sl-logicalChannelSR-DelayTimer does not run, an SR is triggered when: no UL-SCH resource is available for a new transmission; or those available cannot take the SL-BSR MAC CE with its subheader as a result of logical channel prioritization; or their subcarrier spacing is not in the sl-AllowedSCS-List of the channel that triggered the SL-BSR; or the sl-MaxPUSCH-Duration of this channel is smaller than their PUSCH duration. In no other case does an SL-BSR trigger one. -/
abbrev slBsrSr : Rule (Answer "slBsrSr") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.exactly srForSlBsr (x.m.is (pendingFact regularSl) && !x.m.runs slSrDelay && (!roomFor x slBsrCe || x.m.is slBsrUnsuited)) = true
  respected := answer _ (noResources) [srForSlBsr] { facts := [pendingFact regularSl] }
  broken := answer _ (noResources) [srForSlBsr] { facts := [pendingFact regularSl], timers := [(slSrDelay, "")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrSr.watch : Watch slBsrSr where read := look (answeringAll "slBsrSr" (isUlOpportunity))

/-- What the MAC PDU to transmit contains of the SL-BSR MAC CEs: how many, and how many of them as Padding SL-BSR. -/
def slBsrsIn (all padding : Int) : Act := { verb := "assembles a MAC PDU with SL-BSR MAC CEs", numbers := [all, padding] }

/-- A MAC PDU contains at most one SL-BSR MAC CE, whatever the number of events that triggered one; a Regular or Periodic SL-BSR takes precedence over a Padding SL-BSR. -/
abbrev oneSlBsr : Rule (Answer "oneSlBsr") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.act.at 0).any (· ≤ 1) = true ∧ ((x.m.is (pendingFact regularSl) || x.m.is (pendingFact periodicSl)) → x.act.at 1 = some 0)
  respected := { m := { facts := [pendingFact periodicSl] }, act := slBsrsIn 1 0, cause := newTxOn "PCell" }
  broken := { m := { facts := [pendingFact periodicSl] }, act := slBsrsIn 1 1, cause := newTxOn "PCell" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSlBsr.watch : Watch oneSlBsr where read := look (answeringAll "oneSlBsr" (fun s => s.isDeed "assembles a MAC PDU with SL-BSR MAC CEs"))

/-- An SL grant comes for the transmission of new data on an SL-SCH. -/
def slGrantForNew : Act := { verb := "receives an SL grant for new data" }

/-- When an SL grant for the transmission of new data on an SL-SCH is received, sl-retxBSR-Timer is restarted. -/
abbrev slRetxBsrRestarted : Rule (Answer "slRetxBsrRestarted") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.fulfils (starts slRetxBsr) = true
  respected := answer _ (slGrantForNew) [starts slRetxBsr]
  broken := answer _ (slGrantForNew) [] {} [starts slRetxBsr]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slRetxBsrRestarted.watch : Watch slRetxBsrRestarted where read := look (answeringAll "slRetxBsrRestarted" (causeIs "receives an SL grant for new data"))

/-- The SL-BSR sent in a MAC PDU has the buffer status up to the last event that triggered one before its assembly; a report or an SR triggered after the assembly has the fact `slAfterAssembly`. -/
def slBsrUpToLast := "SL-BSR MAC CE up to the last event before the assembly"
def slAfterAssembly (what : String) : Act := fact "triggered after the assembly of the MAC PDU" "" what
/-- The SL grants can take all the pending SL data; all the pending aperiodic SL-PRSs; the MAC CE of this report for this destination. -/
def slGrantsSuffice (for_ : String) (key : String := "") : Act := { verb := "has SL grants that suffice", name := for_, about := key }
def forAllSlData := "all pending sidelink data"
def forAllPrs := "all pending aperiodic SL-PRS transmissions"

/-- The SL-BSRs triggered before the assembly of a MAC PDU are cancelled when it is transmitted with an SL-BSR MAC CE that has the buffer status up to the last event that triggered one before the assembly. When RRC configures mode 2, all the triggered SL-BSRs are cancelled, and sl-retxBSR-Timer and sl-periodicBSR-Timer are stopped. -/
abbrev slBsrCancelled : Rule (Answer "slBsrCancelled") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let two := x.act == rrcSlMode 2; ([regularSl, periodicSl, paddingSl].all fun k => !x.m.is (pendingFact k) || (!two && x.m.is (slAfterAssembly k)) || !x.skips (cancelsReport k))
    && (!two || [slRetxBsr, slPeriodicBsr].all fun t => !x.m.runs t || !x.skips (stops t))) = true
  respected := answer _ (rrcSlMode 2) [cancelsReport regularSl, stops slRetxBsr] { facts := [pendingFact regularSl], timers := [(slRetxBsr, "")] }
  broken := answer _ (sendsCe slBsrUpToLast) [] { facts := [pendingFact regularSl] } [cancelsReport regularSl]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrCancelled.watch : Watch slBsrCancelled where read := look (answeringAll "slBsrCancelled" (fun s => s.saying == .cause && (s.act == sendsCe slBsrUpToLast || s.act == rrcSlMode 2)))

/-- All the triggered SL-BSRs may be cancelled when the SL grants can take all the pending data available for transmission; the triggered SL-PRS Resource Request, when the SL grant can take all the pending aperiodic SL-PRS transmissions. -/
abbrev slBsrMayCancel : Rule (Answer "slBsrMayCancel") where
  sources := [⟨"38.321", "5.22.1.6"⟩, ⟨"38.321", "5.22.1.12"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := x.cause.verb = "has SL grants that suffice"
  demands x := x.cause.name = (if x.act.name == slPrsRequest then forAllPrs else forAllSlData)
  respected := { m := { facts := [pendingFact regularSl] }, act := cancelsReport regularSl, cause := slGrantsSuffice forAllSlData }
  broken := { m := { facts := [pendingFact regularSl] }, act := cancelsReport regularSl, cause := slGrantsSuffice forAllPrs }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBsrMayCancel.watch : Watch slBsrMayCancel where read := look (answeringAll "slBsrMayCancel" (fun s => s.saying == .deed && s.act.verb == "cancels" && [regularSl, periodicSl, paddingSl, slPrsRequest].contains s.act.name))

/-- A destination has at most eight LCGs: the LCG of a sidelink logical channel is one of 0 to 7. -/
abbrev slLcgLimit : Rule (Answer "slLcgLimit") where
  sources := [⟨"38.321", "5.22.1.6"⟩]
  strength := .must
  actors := ["RRC", "gNB"]
  applies x := True
  demands x := x.act.num.any (fun g => 0 ≤ g && g ≤ 7) = true
  respected := { m := {}, act := slLcgOf "SLCH 4" 7, cause := { verb := "begins" } }
  broken := { m := {}, act := slLcgOf "SLCH 4" 8, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLcgLimit.watch : Watch slLcgLimit where read := look (answeringAll "slLcgLimit" (fun s => s.saying == .fact && s.act.verb == "is configured with" && s.act.name == "sl-LogicalChannelGroup"))

/-! ## SR for the sidelink (5.22.1.5) -/

def slPendingSr (kind about cfg : String) : Act := pendingFact srWord (srFor kind about) cfg
/-- A pending SR triggered by this procedure. `srFor kind about` is its source. -/
def slPendingSrs (m : Memory) (kind : String) : List (String × String) := (m.facts.filter fun f => f.verb == "is" && f.name == "pending " ++ srWord && (f.about == kind || f.about.startsWith (kind ++ " "))).map fun f => (f.about, f.value)
def slPrsUpToLast := "SL-PRS Resource Request MAC CE up to the last event before the assembly"
/-- The event ends the SRs of a procedure: the procedure, its destination when it counts, and whether those triggered after the assembly stay. -/
def slSrEnds (m : Memory) (a : Act) : List (String × String × Bool) :=
  if a == sendsCe slBsrUpToLast then [(slBsrWord, "", true)]
  else if a == sendsCe slLbtCe then [(slLbtFailure, "", false)]
  else if a == sendsCe slPrsUpToLast then [(slPrsRequest, "", true)]
  else if a == rrcSlMode 2 then [(slBsrWord, "", false), (slCsiReporting, "", false), (slDrxIndication, "", false)]
  else if a == slGrantsSuffice forAllSlData then [(slBsrWord, "", false)] else if a == slGrantsSuffice forAllPrs then [(slPrsRequest, "", false)]
  else if a == slGrantsSuffice slCsiReporting a.about || a == cancelsReport slCsiReporting a.about then [(slCsiReporting, a.about, false)]
  else if a == slGrantsSuffice slDrxIndication a.about then [(slDrxIndication, a.about, false)]
  else if a.verb == "cancels" && a.name == slLbtFailure && (m.facts.filter fun f => f.name == "pending " ++ slLbtFailure && f.about != a.about).isEmpty then [(slLbtFailure, "", false)] else []
def isSlSrEnd (s : Step) : Bool := (s.saying == .cause && ((s.act.verb == "transmits a MAC PDU with the MAC CE" && [slBsrUpToLast, slLbtCe, slPrsUpToLast].contains s.act.name) || s.act == rrcSlMode 2 || s.act.verb == "has SL grants that suffice"))
  || s.isDeed "cancels" slCsiReporting || s.isDeed "cancels" slLbtFailure

/-- Pending SRs of the sidelink are cancelled, with their sr-ProhibitTimer stopped: those of SL-BSR triggered before the assembly, when a MAC PDU is transmitted with an SL-BSR MAC CE up to the last event before the assembly, and all of them when the SL grants can take all the pending data; those of Sidelink consistent LBT failure recovery, when a MAC PDU with an SL LBT failure MAC CE is transmitted or when all the triggered failures of the SL BWP are cancelled;
those of SL-CSI reporting for a destination, when the SL grants can take its MAC CE or the reporting is cancelled because its latency is not met; those of SL DRX Command indication for a destination, when the SL grants can take its MAC CE; those of the SL-PRS Resource Request, as for SL-BSR, with its MAC CE or when the SL grants can take all the pending aperiodic SL-PRSs. When RRC configures mode 2, those of SL-BSR, SL-CSI reporting and SL DRX Command indication are all cancelled; nothing is said of their timers then. -/
abbrev slSrCancelled : Rule (Answer "slSrCancelled") where
  sources := [⟨"38.321", "5.22.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := slSrEnds x.m x.act ≠ []
  demands x := ((slSrEnds x.m x.act).all fun e => (slPendingSrs x.m e.1).all fun p => (e.2.1 != "" && p.1 != srFor e.1 e.2.1) || (e.2.2 && x.m.is (slAfterAssembly p.1)) || (!x.skips (cancelsSr p.1) && (x.act == rrcSlMode 2 || !x.m.runs srProhibitTimer p.2 || !x.skips (stops srProhibitTimer p.2)))) = true
  respected := answer _ (sendsCe slBsrUpToLast) [cancelsSr slBsrWord, stops srProhibitTimer "SR 1"] { facts := [slPendingSr slBsrWord "" "SR 1"], timers := [(srProhibitTimer, "SR 1")] }
  broken := answer _ (rrcSlMode 2) [] { facts := [slPendingSr slCsiReporting "UE B" "SR 1"] } [cancelsSr (srFor slCsiReporting "UE B")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSrCancelled.watch : Watch slSrCancelled where read := look (answeringAll "slSrCancelled" (isSlSrEnd))

/-- The SR configuration that RRC maps to a sidelink logical channel (its name), to Sidelink consistent LBT failure recovery, to SL-CSI reporting, or to the SL-PRS resource request. -/
def slSrMapping (to_ cfg : String) : Act := fact "mapped to the sidelink SR configuration" cfg to_
/-- The SR triggered for the sidelink takes an SR configuration and a priority. For SL-BSR, `about` is the logical channel that triggered it. -/
def slSrTakes (kind about cfg : String) (priority : Int) : Act := { verb := "takes for the triggered sidelink SR", name := kind, about, value := cfg, numbers := [priority] }
def isSlSrTaken (s : Step) : Bool := s.isDeed "takes for the triggered sidelink SR"
def slSrSource (a : Act) : String := if a.name == slBsrWord then a.about else if a.name == slDrxIndication then slCsiReporting else a.name

/-- The SR configuration of an SR triggered for the sidelink is: for SL-BSR, that of the logical channel that triggered it; for SL-CSI reporting, the one mapped to it, the same for all PC5-RRC connections, and also for the SL DRX Command indication; for Sidelink consistent LBT failure recovery and for the SL-PRS resource request, the one mapped to each. -/
abbrev slSrConfigured : Rule (Answer "slSrConfigured") where
  sources := [⟨"38.321", "5.22.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.get "is" "mapped to the sidelink SR configuration" (slSrSource x.act)).isSome = true
  demands x := x.m.is (slSrMapping (slSrSource x.act) x.act.value) = true
  respected := { m := { facts := [slSrMapping slCsiReporting "SR 2"] }, act := slSrTakes slDrxIndication "UE B" "SR 2" 1, cause := { verb := "begins" } }
  broken := { m := { facts := [slSrMapping "SLCH 4" "SR 1", slSrMapping "SLCH 5" "SR 2"] }, act := slSrTakes slBsrWord "SLCH 4" "SR 2" 1, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSrConfigured.watch : Watch slSrConfigured where read := look (answeringAll "slSrConfigured" (isSlSrTaken))

/-- The priority of a Sidelink MAC CE, and the priorities of the SL-PRSs indicated in the SL-PRS Resource Request MAC CE. -/
def slCePriority (kind : String) (v : Int) : Act := known "priority of the MAC CE" v kind
def requestedPrs (values : List Int) : Act := { verb := "knows", name := "priorities of the SL-PRSs in the request", numbers := values }
def slSrPriority (m : Memory) (a : Act) : Option Int := if a.name == slBsrWord then m.param slPriority a.about else if a.name == slPrsRequest then (m.get "knows" "priorities of the SL-PRSs in the request").bind fun f => leastOf f.numbers else m.knows "priority of the MAC CE" a.name

/-- The priority of an SR triggered for the sidelink is: for SL-BSR, that of the logical channel that triggered it; for SL-CSI reporting, the SL DRX Command indication and Sidelink consistent LBT failure recovery, that of their MAC CE; for the SL-PRS resource request, the lowest priority value among the SL-PRSs that its MAC CE indicates. -/
abbrev slSrPriorityTaken : Rule (Answer "slSrPriorityTaken") where
  sources := [⟨"38.321", "5.22.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (slSrPriority x.m x.act).isSome = true
  demands x := x.act.num = slSrPriority x.m x.act
  respected := { m := { facts := [requestedPrs [5, 3, 6]] }, act := slSrTakes slPrsRequest "" "SR 3" 3, cause := { verb := "begins" } }
  broken := { m := { facts := [configured slPriority [4] "SLCH 4"] }, act := slSrTakes slBsrWord "SLCH 4" "SR 1" 1, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSrPriorityTaken.watch : Watch slSrPriorityTaken where read := look (answeringAll "slSrPriorityTaken" (isSlSrTaken))

/-- At most one PUCCH resource for SR is configured per UL BWP for a sidelink logical channel, for SL-CSI reporting, for the SL DRX Command indication, for Sidelink consistent LBT failure recovery or for the SL-PRS resource request. -/
abbrev slSrPucch : Rule (Answer "slSrPucch") where
  sources := [⟨"38.321", "5.22.1.5"⟩]
  strength := .must
  actors := ["RRC", "gNB"]
  applies x := True
  demands x := x.act.num.any (· ≤ 1) = true
  respected := { m := {}, act := configured "number of PUCCH resources for the sidelink SR on the UL BWP" [1] slCsiReporting, cause := { verb := "begins" } }
  broken := { m := {}, act := configured "number of PUCCH resources for the sidelink SR on the UL BWP" [2] slCsiReporting, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSrPucch.watch : Watch slSrPucch where read := look (answeringAll "slSrPucch" (fun s => s.saying == .fact && s.act.verb == "is configured with" && s.act.name == "number of PUCCH resources for the sidelink SR on the UL BWP"))

def slCsiEnabled := fact "enabled by RRC for the SL-CSI reporting procedure"

/-- Each sidelink logical channel, Sidelink consistent LBT failure recovery and the SL-PRS resource request are mapped to at most one SR configuration; the SL-CSI reporting, if its procedure is enabled, to one, the same for all PC5-RRC connections. -/
abbrev slSrOneMapping : Rule (Answer "slSrOneMapping") where
  sources := [⟨"38.321", "5.22.1.5"⟩]
  strength := .must
  actors := ["RRC", "gNB"]
  applies x := True
  demands x := (let maps := fun k => (x.m.facts.filter fun f => f.verb == "is" && f.name == "mapped to the sidelink SR configuration" && f.about == k).map (·.value)
    if x.act == slCsiEnabled then (maps slCsiReporting).eraseDups.length == 1 else (maps x.act.about).all (· == x.act.value)) = true
  respected := { m := { facts := [slSrMapping slCsiReporting "SR 2"] }, act := slCsiEnabled, cause := { verb := "begins" } }
  broken := { m := { facts := [slSrMapping "SLCH 4" "SR 2"] }, act := slSrMapping "SLCH 4" "SR 1", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSrOneMapping.watch : Watch slSrOneMapping where read := look (answeringAll "slSrOneMapping" (fun s => s.saying == .fact && s.act.verb == "is" && (s.act.name == "mapped to the sidelink SR configuration" || s.act == slCsiEnabled)))

/-- When an SR triggered by Sidelink consistent LBT failure recovery is pending and has no corresponding SR configuration, a Random Access procedure is initiated on the Serving Cell and the pending SR is cancelled. -/
abbrev slLbtSrWithoutConfiguration : Rule (Answer "slLbtSrWithoutConfiguration") where
  sources := [⟨"38.321", "5.22.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.get "is" "mapped to the sidelink SR configuration" slLbtFailure).isSome = false
  demands x := (!x.omitted.any fun a => a.verb == "initiates" && a.name == raProcedure) = true ∧ x.skips (cancelsSr x.act.about) = false
  respected := { m := {}, act := triggersSrFor slLbtFailure "RB set 1", cause := noResources, did := [initiates "PCell", cancelsSr (srFor slLbtFailure "RB set 1")] }
  broken := { m := {}, act := triggersSrFor slLbtFailure "RB set 1", cause := noResources, did := [initiates "PCell"], omitted := [cancelsSr (srFor slLbtFailure "RB set 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLbtSrWithoutConfiguration.watch : Watch slLbtSrWithoutConfiguration where read := look (answeringAll "slLbtSrWithoutConfiguration" (fun s => s.isDeed "triggers" srWord && s.act.about.startsWith slLbtFailure))

/-! ## SL-CSI, IUC and SL-PRS requests (5.22.1.7, 5.22.1.9, 5.22.1.10, 5.22.1.12) -/

def slCsiTimer := "sl-CSI-ReportTimer"
def slIucTimer := "sl-IUC-ReportTimer"
/-- The reporting has been triggered for this key: for SL-CSI, by an SCI, a carrier of a pair of Layer-2 IDs; for the IUC information, by a request, a pair. -/
def timerOfReport (kind : String) : String := if kind == slCsiReporting then slCsiTimer else slIucTimer
def latencyOf (kind : String) : String := if kind == slCsiReporting then "sl-LatencyBoundCSI-Report" else "sl-LatencyBoundIUC-Report"
/-- The IUC information was triggered by a condition, for a destination: no timer then. -/
def byCondition (key : String) : Act := fact "triggered to report Inter-UE Coordination Information by a condition" "" key
def timedReport (m : Memory) (kind key : String) : Bool := kind == slCsiReporting || (kind == iucReporting && !m.is (byCondition key))

/-- When an SL-CSI reporting is triggered by an SCI for a carrier of an established PC5-RRC connection, sl-CSI-ReportTimer starts for the carrier if it does not run. When an SL-IUC Information reporting is triggered by an Inter-UE Coordination Request MAC CE, alone or with an SCI, sl-IUC-ReportTimer starts for the pair if it does not run. -/
abbrev slReportTimerStarted : Rule (Answer "slReportTimerStarted") where
  sources := [⟨"38.321", "5.22.1.7"⟩, ⟨"38.321", "5.22.1.10.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := timedReport x.m x.act.name x.act.about = true ∧ x.m.runs (timerOfReport x.act.name) x.act.about = false
  demands x := x.fulfils (starts (timerOfReport x.act.name) x.act.about) = true
  respected := { m := {}, act := triggersReport slCsiReporting "pair 1 carrier 1", cause := receivesSci "SL 1" "pair 1", did := [starts slCsiTimer "pair 1 carrier 1"] }
  broken := { m := {}, act := triggersReport iucReporting "pair 1", cause := receivesSci "SL 1" "pair 1", omitted := [starts slIucTimer "pair 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slReportTimerStarted.watch : Watch slReportTimerStarted where read := look (answeringAll "slReportTimerStarted" (fun s => s.isDeed "triggers" slCsiReporting || s.isDeed "triggers" iucReporting))

/-- The timer of a report takes this value. -/
def timerLasts (timer key : String) (v : Int) : Act := { verb := "runs the timer with the value", name := timer, about := key, numbers := [v] }

/-- The value of sl-CSI-ReportTimer is the latency requirement of sl-LatencyBoundCSI-Report, and that of sl-IUC-ReportTimer the one of sl-LatencyBoundIUC-Report, which RRC configures for the PC5-RRC connection. -/
abbrev slReportTimerValue : Rule (Answer "slReportTimerValue") where
  sources := [⟨"38.321", "5.22.1.7"⟩, ⟨"38.321", "5.22.1.10.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.param (if x.act.name == slCsiTimer then latencyOf slCsiReporting else latencyOf iucReporting) x.act.about).isSome = true
  demands x := x.act.num = x.m.param (if x.act.name == slCsiTimer then latencyOf slCsiReporting else latencyOf iucReporting) x.act.about
  respected := { m := { facts := [configured (latencyOf iucReporting) [20] "pair 1"] }, act := timerLasts slIucTimer "pair 1" 20, cause := { verb := "begins" } }
  broken := { m := { facts := [configured (latencyOf slCsiReporting) [20] "pair 1"] }, act := timerLasts slCsiTimer "pair 1" 30, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slReportTimerValue.watch : Watch slReportTimerValue where read := look (answeringAll "slReportTimerValue" (fun s => s.isDeed "runs the timer with the value"))

/-- When sl-CSI-ReportTimer or sl-IUC-ReportTimer of a triggered reporting expires, this reporting is cancelled, and its MAC CE is not generated. -/
abbrev slReportExpired : Rule (Answer "slReportExpired") where
  sources := [⟨"38.321", "5.22.1.7"⟩, ⟨"38.321", "5.22.1.10.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let kind := if x.act.name == slCsiTimer then slCsiReporting else iucReporting; !x.m.is (pendingFact kind x.act.about) || (!x.skips (cancelsReport kind x.act.about) && !x.did.any fun a => a.verb == "includes in the MAC PDU" && a.about == x.act.about)) = true
  respected := answer _ (expires slCsiTimer "pair 1 carrier 1") [cancelsReport slCsiReporting "pair 1 carrier 1"] { facts := [pendingFact slCsiReporting "pair 1 carrier 1"] }
  broken := answer _ (expires slIucTimer "pair 1") [] { facts := [pendingFact iucReporting "pair 1"] } [cancelsReport iucReporting "pair 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slReportExpired.watch : Watch slReportExpired where read := look (answeringAll "slReportExpired" (fun s => s.saying == .cause && s.act.verb == "expires" && (s.act.name == slCsiTimer || s.act.name == slIucTimer)))

def interlaced := "sl-TransmissionStructureForPSCCHandPSSCH interlaceRB"
def iucInfoCe (enhanced : Bool) : String := (if enhanced then "Enhanced" else "Sidelink") ++ " Inter-UE Coordination Information MAC CE"
def iucRequestCeOf (enhanced : Bool) : String := (if enhanced then "Enhanced" else "Sidelink") ++ " Inter-UE Coordination Request MAC CE"
/-- The MAC CE of each report. -/
def slReportCe (m : Memory) (kind : String) : String := if kind == slCsiReporting then slCsiCe else if kind == iucReporting then iucInfoCe (m.has interlaced) else iucRequestCeOf (m.has interlaced)
def slReports : List String := [slCsiReporting, iucReporting, iucRequest]

/-- While an SL-CSI reporting, an SL-IUC Information reporting or a Sidelink Inter-UE Coordination Request is triggered and not cancelled, when SL resources for a new transmission (for SL-CSI, on the carrier where the request was received) can take its MAC CE with its subheader as a result of logical channel prioritization, this MAC CE is generated, the report or request is cancelled, and its timer, for those that have one, is stopped. Otherwise the MAC CE is not generated, and for SL-CSI in resource allocation mode 1 an SR is triggered. -/
abbrev slReportsSent : Rule (Answer "slReportsSent") where
  sources := [⟨"38.321", "5.22.1.7"⟩, ⟨"38.321", "5.22.1.9"⟩, ⟨"38.321", "5.22.1.10.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := slReports.any (fun k => aboutsOf x.m ("pending " ++ k) != []) = true
  demands x := (slReports.all fun k => (aboutsOf x.m ("pending " ++ k)).all fun key => let ce := slReportCe x.m k; let room := slRoomFor x ce key
    x.exactly (includesFor ce key) room && (!room || (!x.skips (cancelsReport k key) && (!timedReport x.m k key || !x.m.runs (timerOfReport k) key || !x.skips (stops (timerOfReport k) key))))
    && (k != slCsiReporting || if room then !x.does (triggersSrFor k key) else !x.m.is slModeOne || !x.skips (triggersSrFor k key))) = true
  respected := answer _ (slNewTx "pair 1") [includesFor (iucInfoCe false) "pair 1", stops slIucTimer "pair 1", cancelsReport iucReporting "pair 1"] { facts := [pendingFact iucReporting "pair 1", fitsFor (iucInfoCe false) "pair 1"], timers := [(slIucTimer, "pair 1")] }
  broken := answer _ (slNewTx "pair 1") [includesFor (iucRequestCeOf false) "pair 1"] { facts := [pendingFact iucRequest "pair 1", fitsFor (iucRequestCeOf false) "pair 1"] } [cancelsReport iucRequest "pair 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slReportsSent.watch : Watch slReportsSent where read := look (answeringAll "slReportsSent" (isSlOpportunity))

/-- The MAC entity triggers an SR for SL-CSI reporting only when it is configured with resource allocation mode 1. -/
abbrev slCsiMaySr : Rule (Answer "slCsiMaySr") where
  sources := [⟨"38.321", "5.22.1.7"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := True
  demands x := x.m.is slModeOne = true
  respected := { m := { facts := [slModeOne] }, act := triggersSrFor slCsiReporting "pair 1", cause := noSlResources }
  broken := { m := {}, act := triggersSrFor slCsiReporting "pair 1", cause := noSlResources }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCsiMaySr.watch : Watch slCsiMaySr where read := look (answeringAll "slCsiMaySr" (fun s => s.isDeed "triggers" srWord && s.act.about.startsWith slCsiReporting))

/-- For a resource pool in an SL BWP where sl-TransmissionStructureForPSCCHandPSSCH is interlaceRB, the Enhanced Inter-UE Coordination Request and Information MAC CEs are used; otherwise the Sidelink ones. -/
abbrev iucFormatChosen : Rule (Answer "iucFormatChosen") where
  sources := [⟨"38.321", "5.22.1.9"⟩, ⟨"38.321", "5.22.1.10.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.act.name == iucInfoCe true || x.act.name == iucRequestCeOf true) = x.m.has interlaced
  respected := { m := { facts := [configured interlaced []] }, act := includesFor (iucInfoCe true) "pair 1", cause := slNewTx "pair 1" }
  broken := { m := {}, act := includesFor (iucRequestCeOf true) "pair 1", cause := slNewTx "pair 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iucFormatChosen.watch : Watch iucFormatChosen where read := look (answeringAll "iucFormatChosen" (fun s => [iucInfoCe, iucRequestCeOf].any fun f => s.isDeed "includes in the MAC PDU" (f true) || s.isDeed "includes in the MAC PDU" (f false)))

/-- How the coordination information goes: what it was triggered by, its cast, and its resource set. -/
def sendsIuc (byRequest : Bool) (cast : String) (preferredSet : Bool) : Act := { verb := "sends Inter-UE Coordination Information", name := cast, value := if preferredSet then "preferred" else "non-preferred", numbers := [if byRequest then 1 else 0] }

/-- Inter-UE Coordination Information goes in unicast for a preferred or a non-preferred resource set, whether an explicit request or another condition triggered it; in groupcast or broadcast, only for a non-preferred resource set and only when a condition other than an explicit request triggered it. -/
abbrev iucCast : Rule (Answer "iucCast") where
  sources := [⟨"38.321", "5.22.1.10.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := True
  demands x := x.act.name = castUnicast ∨ ((x.act.name = castGroupcast ∨ x.act.name = castBroadcast) ∧ x.act.value = "non-preferred" ∧ x.act.num = some 0)
  respected := { m := {}, act := sendsIuc false castGroupcast false, cause := slNewTx "group 1" }
  broken := { m := {}, act := sendsIuc false castGroupcast true, cause := slNewTx "group 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iucCast.watch : Watch iucCast where read := look (answeringAll "iucCast" (fun s => s.isDeed "sends Inter-UE Coordination Information"))

/-- A Sidelink Inter-UE Coordination Information MAC CE is received from another UE, with a resource set; the UE uses full or partial sensing in the pool of this set. -/
def receivesIuc (ue : String) (preferredSet : Bool) : Act := { verb := "receives Inter-UE Coordination Information", about := ue, value := if preferredSet then "preferred" else "non-preferred" }
def sensesThere (ue : String) : Act := fact "configured with full or partial sensing in the pool of the received resource set" "" ue
def nonPreferredWord := "received non-preferred resource set"

/-- When a Sidelink Inter-UE Coordination Information MAC CE is received from another UE, its non-preferred resource set is indicated to the physical layer exactly when it has one, sl-InterUE-CoordinationScheme1 is configured, and the UE is configured to use full or partial sensing in the pool where this set is located. -/
abbrev nonPreferredTold : Rule (Answer "nonPreferredTold") where
  sources := [⟨"38.321", "5.22.1.10.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.exactly (indicates lower nonPreferredWord x.act.about) (x.m.has iucScheme1 && x.act.value == "non-preferred" && x.m.is (sensesThere x.act.about)) = true
  respected := answer _ (receivesIuc "UE B" false) [indicates lower nonPreferredWord "UE B"] { facts := [configured iucScheme1 [], sensesThere "UE B"] }
  broken := answer _ (receivesIuc "UE B" false) [indicates lower nonPreferredWord "UE B"] { facts := [configured iucScheme1 []] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonPreferredTold.watch : Watch nonPreferredTold where read := look (answeringAll "nonPreferredTold" (causeIs "receives Inter-UE Coordination Information"))

def slPrsRequestCe := "SL-PRS Resource Request MAC CE"
/-- An aperiodic SL-PRS is triggered, by lower layer signalling of the peer UE or by the UE's own upper layers. -/
def aperiodicPrs : Act := { verb := "has an aperiodic SL-PRS triggered" }

/-- With sidelink resource allocation scheme 1 for SL-PRS transmission, an aperiodic SL-PRS that is triggered triggers the SL-PRS Resource Request. -/
abbrev prsRequestTriggered : Rule (Answer "prsRequestTriggered") where
  sources := [⟨"38.321", "5.22.1.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slModeOne = true
  demands x := x.fulfils (triggersReport slPrsRequest) = true
  respected := answer _ (aperiodicPrs) [triggersReport slPrsRequest] { facts := [slModeOne] }
  broken := answer _ (aperiodicPrs) [] { facts := [slModeOne] } [triggersReport slPrsRequest]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsRequestTriggered.watch : Watch prsRequestTriggered where read := look (answeringAll "prsRequestTriggered" (causeIs "has an aperiodic SL-PRS triggered"))

/-- While an SL-PRS Resource Request is triggered and not cancelled: if UL-SCH resources for a new transmission can take its MAC CE with its subheader as a result of logical channel prioritization, this MAC CE is generated; else an SR is triggered for it. Not both. -/
abbrev prsRequestSent : Rule (Answer "prsRequestSent") where
  sources := [⟨"38.321", "5.22.1.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (pendingFact slPrsRequest) = true
  demands x := tells x [(includes slPrsRequestCe, roomFor x slPrsRequestCe), (triggersSrFor slPrsRequest, !roomFor x slPrsRequestCe)] = true
  respected := answer _ (newTxOn "PCell") [includes slPrsRequestCe] { facts := [pendingFact slPrsRequest, fits slPrsRequestCe] }
  broken := answer _ (newTxOn "PCell") [triggersSrFor slPrsRequest] { facts := [pendingFact slPrsRequest, fits slPrsRequestCe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsRequestSent.watch : Watch prsRequestSent where read := look (answeringAll "prsRequestSent" (isUlOpportunity))

def prsForAllPending := "SL-PRS Resource Request MAC CE for all the pending aperiodic SL-PRSs"

/-- The triggered SL-PRS Resource Request is cancelled when a MAC PDU is transmitted with an SL-PRS Resource Request MAC CE that asks for all the aperiodic SL-PRS transmissions pending since the last transmission of this MAC CE. -/
abbrev prsRequestCancelled : Rule (Answer "prsRequestCancelled") where
  sources := [⟨"38.321", "5.22.1.12"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (pendingFact slPrsRequest) = true
  demands x := x.fulfils (cancelsReport slPrsRequest) = true
  respected := answer _ (sendsCe prsForAllPending) [cancelsReport slPrsRequest] { facts := [pendingFact slPrsRequest] }
  broken := answer _ (sendsCe prsForAllPending) [] { facts := [pendingFact slPrsRequest] } [cancelsReport slPrsRequest]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsRequestCancelled.watch : Watch prsRequestCancelled where read := look (answeringAll "prsRequestCancelled" (ceSent prsForAllPending))

def slLcpSubject : Subject where
  title := "Logical channel prioritization on the sidelink"
  members := [⟨slDestinationChosen.watch⟩, ⟨slChannelsChosen.watch⟩, ⟨slMultiplexedTogether.watch⟩, ⟨slFirstRound.watch⟩, ⟨slSecondRound.watch⟩, ⟨slEqualPriority.watch⟩, ⟨sbjUpdated.watch⟩, ⟨sbjInitialised.watch⟩, ⟨slWholeSdu.watch⟩, ⟨slLongestSegment.watch⟩, ⟨slDataMaximised.watch⟩, ⟨slNotOnlyPadding.watch⟩, ⟨slEmptyPduSkipped.watch⟩, ⟨slItemOrder.watch⟩, ⟨slPrsShared.watch⟩]
  scenario := exhibit 1 slDestinationChosen.respected .deed ++ exhibit 2 slChannelsChosen.respected ++ exhibit 3 slMultiplexedTogether.respected ++ exhibit 4 slFirstRound.respected ++ exhibit 5 slSecondRound.respected ++ exhibit 6 slEqualPriority.respected ++ exhibit 7 sbjUpdated.respected ++ exhibit 8 sbjInitialised.respected ++ exhibit 9 slWholeSdu.respected .deed ++ exhibit 10 slLongestSegment.respected .deed ++ exhibit 11 slDataMaximised.respected .deed ++ exhibit 12 slNotOnlyPadding.respected .deed ++ exhibit 13 slEmptyPduSkipped.respected .deed ++ exhibit 14 slItemOrder.respected .deed ++ exhibit 15 slPrsShared.respected
  together := Or.inr (by decide +kernel)

def slBsrSubject : Subject where
  title := "Sidelink Buffer Status Reporting"
  members := [⟨slBsrTriggered.watch⟩, ⟨slBsrDelay.watch⟩, ⟨slBsrAfterRetx.watch⟩, ⟨slBsrFormat.watch⟩, ⟨slBsrPutFirst.watch⟩, ⟨slLcgsPrioritized.watch⟩, ⟨slBsrSent.watch⟩, ⟨slBsrSr.watch⟩, ⟨oneSlBsr.watch⟩, ⟨slRetxBsrRestarted.watch⟩, ⟨slBsrCancelled.watch⟩, ⟨slBsrMayCancel.watch⟩, ⟨slLcgLimit.watch⟩]
  scenario := exhibit 1 slBsrTriggered.respected ++ exhibit 2 slBsrDelay.respected .deed ++ exhibit 3 slBsrAfterRetx.respected .deed ++ exhibit 4 slBsrFormat.respected .deed ++ exhibit 5 slBsrPutFirst.respected ++ exhibit 6 slLcgsPrioritized.respected .deed ++ exhibit 7 slBsrSent.respected ++ exhibit 8 slBsrSr.respected ++ exhibit 9 oneSlBsr.respected .deed ++ exhibit 10 slRetxBsrRestarted.respected ++ exhibit 11 slBsrCancelled.respected ++ exhibit 12 slBsrMayCancel.respected .deed ++ exhibit 13 slLcgLimit.respected .fact
  together := Or.inr (by decide +kernel)

def slSrSubject : Subject where
  title := "Scheduling Request for the sidelink"
  members := [⟨slSrCancelled.watch⟩, ⟨slSrConfigured.watch⟩, ⟨slSrPriorityTaken.watch⟩, ⟨slSrPucch.watch⟩, ⟨slSrOneMapping.watch⟩, ⟨slLbtSrWithoutConfiguration.watch⟩]
  scenario := exhibit 1 slSrCancelled.respected ++ exhibit 2 slSrConfigured.respected .deed ++ exhibit 3 slSrPriorityTaken.respected .deed ++ exhibit 4 slSrPucch.respected .fact ++ exhibit 5 slSrOneMapping.respected .fact ++ exhibit 6 slLbtSrWithoutConfiguration.respected .deed
  together := Or.inr (by decide +kernel)

def slReportSubject : Subject where
  title := "SL-CSI, Inter-UE Coordination and SL-PRS requests"
  members := [⟨slReportTimerStarted.watch⟩, ⟨slReportTimerValue.watch⟩, ⟨slReportExpired.watch⟩, ⟨slReportsSent.watch⟩, ⟨slCsiMaySr.watch⟩, ⟨iucFormatChosen.watch⟩, ⟨iucCast.watch⟩, ⟨nonPreferredTold.watch⟩, ⟨prsRequestTriggered.watch⟩, ⟨prsRequestSent.watch⟩, ⟨prsRequestCancelled.watch⟩]
  scenario := exhibit 1 slReportTimerStarted.respected .deed ++ exhibit 2 slReportTimerValue.respected .deed ++ exhibit 3 slReportExpired.respected ++ exhibit 4 slReportsSent.respected ++ exhibit 5 slCsiMaySr.respected .deed ++ exhibit 6 iucFormatChosen.respected .deed ++ exhibit 7 iucCast.respected .deed ++ exhibit 8 nonPreferredTold.respected ++ exhibit 9 prsRequestTriggered.respected ++ exhibit 10 prsRequestSent.respected ++ exhibit 11 prsRequestCancelled.respected
  together := Or.inr (by decide +kernel)

end FiveG.Mac
