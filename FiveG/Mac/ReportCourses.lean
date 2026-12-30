import FiveG.Mac.Headroom

/-! The courses of events of the subjects in `ReportSubjects`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

def tx (kind p : String) (size : Int) (fl : List String := []) : Act := txInfo kind "PCell" p 1 14 0 (kind == configuredGrant) (if kind == configuredGrant then 0 else -1) (-1) (-1) size fl

/-- Logical channel prioritization: a first grant served in two allocations, LCH1 with additionalPriority while its PDCP SDU is priority adjustable; a configured grant Type 1 that no logical channel may use and whose padding-only PDU is skipped;
a grant to the source MAC entity of a DAPS handover; a MAC CE over sidelink; a new logical channel. -/
def lcpCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"),
  (.fact, configured priorityWord [3] "LCH1"), (.fact, configured additionalPriority [1] "LCH1"), (.fact, configured "priorityAdjustmentThreshold" [10] "LCH1"), (.fact, discardTimeOf "LCH1" 4),
  (.fact, configured "prioritisedBitRate" [8] "LCH1"), (.fact, configured "bucketSizeDuration" [5] "LCH1"), (.fact, bjOf "LCH1" 30), (.fact, elapsedOf "LCH1" 2), (.fact, dataOf "LCH1" 90),
  (.fact, configured priorityWord [2] "LCH2"), (.fact, configured "prioritisedBitRate" [5] "LCH2"), (.fact, configured "bucketSizeDuration" [4] "LCH2"), (.fact, bjOf "LCH2" 5), (.fact, elapsedOf "LCH2" 1), (.fact, dataOf "LCH2" 30),
  (.fact, configured "configuredGrantType1Allowed" [0] "LCH1"), (.fact, configured "configuredGrantType1Allowed" [0] "LCH2"),
  (.cause, tx cRnti "PCell HARQ 0" 94), (.deed, performs "5.4.3.1"), (.deed, performs "6.1.2"), (.deed, sets "Bj" 40 "LCH1"), (.deed, sets "Bj" 10 "LCH2"),
  (.deed, considers pdcpSdu adjustable "LCH1"), (.deed, appliesPriority additionalPriority "LCH1"), (.deed, selectsLc "LCH1"), (.deed, selectsLc "LCH2"),
  (.deed, includes "MAC CE for Single Entry PHR"), (.deed, serves "LCH1" 40 1), (.deed, serves "LCH2" 10 1), (.deed, sets "Bj" 0 "LCH1"), (.deed, sets "Bj" 0 "LCH2"),
  (.deed, appliesPriority priorityWord "LCH1"), (.deed, serves "LCH2" 20 2), (.deed, segments "LCH1" 20 50 20), (.deed, serves "LCH1" 20 2), (.deed, generatesPdu "PCell HARQ 0"),
  (.fact, bjOf "LCH1" 0), (.fact, elapsedOf "LCH1" 1), (.fact, bjOf "LCH2" 0), (.fact, elapsedOf "LCH2" 1),
  (.cause, tx configuredGrant "PCell HARQ 1" 94), (.deed, sets "Bj" 8 "LCH1"), (.deed, sets "Bj" 5 "LCH2"), (.deed, considers pdcpSdu adjustable "LCH1"), (.deed, appliesPriority additionalPriority "LCH1"),
  (.deed, includes paddingBsr), (.deed, includes padding),
  (.fact, dapsDrb "LCH1"), (.fact, dataOf "LCH1" 30),
  (.cause, tx cRnti "PCell HARQ 2" 40 [dapsSource]), (.deed, sets "Bj" 8 "LCH1"), (.deed, sets "Bj" 5 "LCH2"), (.deed, considers pdcpSdu adjustable "LCH1"), (.deed, appliesPriority additionalPriority "LCH1"),
  (.deed, selectsLc "LCH1"), (.deed, serves "LCH1" 8 1), (.deed, sets "Bj" 0 "LCH1"), (.deed, appliesPriority priorityWord "LCH1"), (.deed, serves "LCH1" 22 2), (.deed, includes padding), (.deed, generatesPdu "PCell HARQ 2"),
  (.cause, slOverlap bsrCe), (.deed, considers uplinkWord overSidelink),
  (.cause, lcEstablished "LCH3"), (.deed, sets "Bj" 0 "LCH3")]

/-- Scheduling Requests: one for a BSR, signalled twice, the second time over a configured grant; cancelled by the MAC PDU with a Long BSR; one for beam failure recovery of an SCell cancelled by its deactivation;
one for a BSR without valid PUCCH resource, which starts a Random Access procedure that the entity then stops. -/
def srCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, srMapping "LCH1" "SR0"), (.fact, configured "sr-TransMax" [4] "SR0"), (.fact, srMapping (srFor "SCell BFR" "SCell1") "SR2"),
  (.cause, dataArrives "LCH1"), (.deed, triggersSr "BSR" "LCH1" "SR0"), (.deed, sets srCounter 0 "SR0"), (.fact, pendingSr "BSR" "LCH1" "SR0"),
  (.cause, srEvaluation "SR0" [srOccasionFlag, noConflict]), (.deed, considers srTransmission prioritized "SR0"), (.deed, instructs signalSr "SR0"), (.deed, sets srCounter 1 "SR0"), (.deed, starts srProhibitTimer "SR0"),
  (.cause, expires srProhibitTimer "SR0"), (.fact, overlapGrant configuredGrant "PCell HARQ 2" (some 5) false true false),
  (.cause, srEvaluation "SR0" [srOccasionFlag, lchWins]), (.deed, considers srTransmission prioritized "SR0"), (.deed, considers uplinkGrant deprioritized "PCell HARQ 2"), (.deed, instructs signalSr "SR0"), (.deed, sets srCounter 2 "SR0"), (.deed, starts srProhibitTimer "SR0"),
  (.noFact, overlapGrant configuredGrant "PCell HARQ 2" (some 5) false true false),
  (.cause, pduSent cRnti [bsrItem longBsr]), (.deed, cancelsSr (srFor "BSR" "LCH1")), (.deed, stops srProhibitTimer "SR0"), (.noFact, pendingSr "BSR" "LCH1" "SR0"),
  (.cause, { verb := "detects a beam failure", about := "SCell1" }), (.deed, triggersSr "SCell BFR" "SCell1" "SR2"), (.deed, sets srCounter 0 "SR2"), (.fact, pendingSr "SCell BFR" "SCell1" "SR2"),
  (.cause, sCellDeactivated "SCell1"), (.deed, cancelsSr (srFor "SCell BFR" "SCell1")), (.noFact, pendingSr "SCell BFR" "SCell1" "SR2"),
  (.cause, dataArrives "LCH1"), (.deed, triggersSr "BSR" "LCH1" "SR0"), (.deed, sets srCounter 0 "SR0"), (.fact, pendingSr "BSR" "LCH1" "SR0"), (.fact, raForSr "BSR" "LCH1"),
  (.cause, srEvaluation "SR0" [noValidPucch]), (.deed, initiates spCell), (.deed, cancelsSr (srFor "BSR" "LCH1")), (.noFact, pendingSr "BSR" "LCH1" "SR0"),
  (.cause, pduSent cRnti [bsrItem shortBsr]), (.deed, stopsRa)]

/-- Buffer status reports: a Regular BSR with its SR, a Long BSR that cancels it, a Padding BSR in a Long Truncated BSR then cancelled by grants that leave no room for it, a Periodic BSR and a Regular BSR at retxBSR-Timer expiry. -/
def bsrCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"),
  (.fact, configured priorityWord [1] "LCH1"), (.fact, configured "logicalChannelGroup" [0] "LCH1"), (.fact, configured priorityWord [2] "LCH2"), (.fact, configured "logicalChannelGroup" [1] "LCH2"),
  (.fact, noUlSch), (.fact, dataOf "LCH1" 30),
  (.cause, dataArrives "LCH1"), (.deed, triggersReport regularBsr "LCH1"), (.deed, triggersSr "BSR" "LCH1" "SR0"), (.fact, pendingFact regularBsr "LCH1"), (.fact, pendingSr "BSR" "LCH1" "SR0"),
  (.noFact, noUlSch), (.fact, dataOf "LCH2" 20),
  (.cause, dataArrives "LCH2"),
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData]), (.deed, starts retxBsrTimer),
  (.fact, fits bsrCe),
  (.cause, tx cRnti "PCell HARQ 0" 100), (.deed, includesBsr regularBsr longBsr [0, 1]), (.deed, performs "6.1.3.1"), (.deed, starts periodicBsrTimer), (.deed, starts retxBsrTimer),
  (.cause, pduSent cRnti [bsrItem longBsr]), (.deed, cancelsReport regularBsr "LCH1"), (.deed, cancelsSr (srFor "BSR" "LCH1")), (.noFact, pendingFact regularBsr "LCH1"), (.noFact, pendingSr "BSR" "LCH1" "SR0"),
  (.fact, paddingBits 24), (.fact, sizeOf shortBsr 16), (.fact, sizeOf longBsr 40),
  (.cause, resourcesAllocated), (.deed, triggersReport paddingBsrWord), (.fact, pendingFact paddingBsrWord),
  (.cause, tx cRnti "PCell HARQ 1" 100), (.deed, includesPaddingBsr longTruncated [0, 1]), (.deed, performs "6.1.3.1"), (.deed, starts retxBsrTimer),
  (.cause, accommodatesBut [bsrWordCe]), (.deed, cancelsReport paddingBsrWord), (.noFact, pendingFact paddingBsrWord),
  (.cause, expires periodicBsrTimer), (.deed, triggersReport periodicBsrWord), (.fact, pendingFact periodicBsrWord),
  (.cause, expires retxBsrTimer), (.deed, triggersReport regularBsr "LCH1"), (.fact, pendingFact regularBsr "LCH1")]

/-- Pre-emptive BSR, Timing Advance report and DSR: triggered, an SR for each while no resource is available, their MAC CEs in a new transmission, cancelled by the transmitted MAC PDU; a second DSR cancelled when its PDCP SDUs are discarded. -/
def otherReportsCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured preemptiveWord), (.fact, configured "timingAdvanceSR" [1]), (.fact, configured "offsetThresholdTA" [4]),
  (.fact, configured priorityWord [1] "LCH1"), (.fact, configured "logicalChannelGroup" [0] "LCH1"), (.fact, configured "remainingTimeThreshold" [20] "0"),
  (.cause, childBsr), (.deed, triggersReport preemptiveWord), (.fact, pendingFact preemptiveWord),
  (.cause, offsetConfigured), (.deed, triggersReport taReportWord), (.fact, pendingFact taReportWord),
  (.cause, taEstimate 2),
  (.cause, dsrTimeLow "LCH1"), (.deed, triggersReport dsrWord "LCH1"), (.fact, pendingFact dsrWord "LCH1"),
  (.cause, noResources), (.deed, triggersSr preemptiveWord "" "SR0"), (.deed, triggersSr taReportWord "" "SR0"), (.deed, triggersSr dsrWord "LCH1" "SR0"), (.fact, pendingSr preemptiveWord "" "SR0"), (.fact, pendingSr taReportWord "" "SR0"), (.fact, pendingSr dsrWord "LCH1" "SR0"),
  (.fact, fits preemptiveCe), (.fact, fits taReport), (.fact, fits singleDsr),
  (.cause, tx cRnti "PCell HARQ 0" 100), (.deed, includes preemptiveCe), (.deed, includes taReportCe), (.deed, includes singleDsr),
  (.cause, pduSent cRnti [preemptiveBsr, taReport, dsrCeAll] "LCH1"), (.deed, cancelsReport preemptiveWord), (.deed, cancelsReport taReportWord), (.deed, cancelsReport dsrWord "LCH1"),
  (.noFact, pendingFact preemptiveWord), (.noFact, pendingFact taReportWord), (.noFact, pendingFact dsrWord "LCH1"),
  (.cause, dsrTimeLow "LCH1"), (.deed, triggersReport dsrWord "LCH1"), (.fact, pendingFact dsrWord "LCH1"),
  (.cause, dsrDiscarded "LCH1"), (.deed, cancelsReport dsrWord "LCH1"), (.noFact, pendingFact dsrWord "LCH1")]

/-- Power headroom: a PHR at configuration reported in the first new transmission, a path loss change ignored while phr-ProhibitTimer runs and counted after, cancelled during SDT by grants with no room for it, and the expiry of phr-PeriodicTimer. -/
def phrCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, firstSinceReset), (.fact, configured "phr-Tx-PowerFactorChange" [3]), (.fact, ulForNew),
  (.cause, phrEvent configuresPhr), (.deed, triggersReport phrWord), (.fact, pendingFact phrWord),
  (.fact, fits phrCe),
  (.cause, tx cRnti "PCell HARQ 0" 100), (.deed, obtainsValue type1 "PCell"), (.deed, obtainsValue pcmaxFc "PCell"), (.deed, includes "MAC CE for Single Entry PHR"),
  (.deed, starts phrPeriodicTimer), (.deed, starts phrProhibitTimer), (.deed, cancelsReport phrWord), (.noFact, pendingFact phrWord),
  (.noFact, firstSinceReset),
  (.cause, phrEvent pathlossChange 4),
  (.cause, expires phrProhibitTimer),
  (.cause, phrEvent pathlossChange 4), (.deed, triggersReport phrWord), (.fact, pendingFact phrWord),
  (.fact, sdtOngoing),
  (.cause, accommodatesBut [phrCe]), (.deed, cancelsReport phrWord), (.noFact, pendingFact phrWord),
  (.cause, expires phrPeriodicTimer), (.deed, triggersReport phrWord), (.fact, pendingFact phrWord)]

end FiveG.Mac
