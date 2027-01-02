import FiveG.NrRrc.ReconfFull

/-! The application layer measurement configuration (38.331 5.3.5.13d).

A configuration is named by its measConfigAppLayerId. An entry of measConfigAppLayerToAddModList has its parts in fields named after it, as in `("measConfigAppLayerToAddModList", "3")`, `("pauseReporting of 3", "true")`. A part that the entry leaves out and that the UE keeps from before is a stored value: `hasValue "serviceType of 3" "streaming"`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

def appAdds := "measConfigAppLayerToAddModList"
def appReleases := "measConfigAppLayerToReleaseList"
def appHeeds {l : List Act} (x : RrcDeed l) : Bool := (reconfHeeds x || resumeHeeds x) && x.message.has "appLayerMeasConfig"
def appListed : SiCase := fun x => (x.message.all appAdds).contains (reconfItem x)
/-- A part of the entry that the deed is about. -/
def appPart {l : List Act} (x : RrcDeed l) (f id : String) : Option String := (x.message.get (resumeEntryOf f id)).orElse fun _ => x.value (resumeEntryOf f id)
def appSays (f v : String) : SiCase := fun x => appListed x && x.message.says (resumeEntryOf f (reconfItem x)) v

/-! ## Release -/

def appReleaseSteps : List Act := [appLayerForward, discarding "application layer measurement reports received from upper layers for the measConfigAppLayerId", appLayerReleaseWithVariables, appLayerNotReporting]
def appReleaseCases : List (Act × SiCase) := appReleaseSteps.map fun d => (d, fun x => (x.message.all appReleases).contains (reconfItem x))
/-- What else may end such a configuration in the same turn: the RPLMN or the cell for one with appLayerIdleInactiveConfig, the release of the SCG. -/
def appEndsElsewhere {l : List Act} (x : RrcDeed l) : Bool := x.is appLayerWithIdle || x.earlier.any fun a => a.name == "5.3.5.4"
/-- For each measConfigAppLayerId of measConfigAppLayerToReleaseList, in RRCReconfiguration or RRCResume, the UE forwards it and tells upper layers that the application layer measurement configuration is released, discards the reports of it that it received from upper layers, releases the configuration with its fields in VarAppLayerIdleConfig and VarAppLayerPLMN-ListConfig, and takes itself as not configured to send reports for it. It does this for no other identity, what other clauses end in the same turn left aside. -/
abbrev appReleasesListed : Rule (RrcDeed (appReleaseCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13d"⟩]
  strength := .must
  actors := ["UE"]
  applies x := appHeeds x ∧ (siDue x appReleaseCases = true ∨ appEndsElsewhere x = false) ∧ rcfJudged x appReleaseCases []
  demands x := x.done = siDue x appReleaseCases
  respected := reconfAt [("appLayerMeasConfig", present), (appReleases, "3")] (reconfOn appLayerForward "3")
  broken := reconfAt [("appLayerMeasConfig", present), (appReleases, "3")] (reconfOn appLayerNotReporting "4")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appReleasesListed.watch : Watch appReleasesListed where read := rrcDeeds (appReleaseCases.map (·.1))

/-! ## Addition and modification -/

/-- What the UE gives upper layers, or stores, for an entry, with the parts that go with it, where they are configured. -/
def appCarried : List (String × List String × List String) :=
  [("forwarding to upper layers of measConfigAppLayerId with the measurement container", ["measConfigAppLayerContainer"], ["serviceType"]), ("forwarding to upper layers of measConfigAppLayerId with transmissionOfSessionStartStop", [], ["transmissionOfSessionStartStop"]),
   ("forwarding to upper layers of measConfigAppLayerId with the RAN visible parameters", [], ["ran-VisiblePeriodicity", "numberOfBufferLevelEntries", "reportPlayoutDelayForMediaStartup"]),
   ("storing in VarAppLayerIdleConfig", [], ["qoe-Reference", "serviceType", "qoe-MeasurementType", "qoe-AreaScope", "mce-Id", "availableRAN-VisibleMetrics", "appLayerMeasPriority"])]
def appCarrier (i : Nat) : String := (appCarried.map (·.1)).getD i ""
/-- The occasion of each of them, for this entry of the message. -/
def appCarries {l : List Act} (x : RrcDeed l) (what id : String) : Bool :=
  let says (f v : String) := x.message.says (resumeEntryOf f id) v
  (x.message.all appAdds).contains id && ((what == appCarrier 0 && x.message.has (resumeEntryOf "measConfigAppLayerContainer" id)) || what == appCarrier 1 || (what == appCarrier 2 && says "ran-VisibleParameters" setupValue) || (what == appCarrier 3 && says "appLayerIdleInactiveConfig" setupValue))
/-- The deed gives each part as the entry, or what is kept from before, has it: the container only as the message has it. -/
def appWhole {l : List Act} (x : RrcDeed l) : Bool := appCarried.any fun (what, new, kept) =>
  let e := rcfEntry x
  x.deed.name == what && (new.all fun f => e.get f == x.message.get (resumeEntryOf f e.name)) && kept.all fun f => e.get f == appPart x f e.name
/-- For each measConfigAppLayerId of measConfigAppLayerToAddModList, the UE forwards to upper layers, with this identity: measConfigAppLayerContainer and the serviceType, if the entry has the container; transmissionOfSessionStartStop, if it is configured; with ran-VisibleParameters set to setup, ran-VisiblePeriodicity, numberOfBufferLevelEntries and reportPlayoutDelayForMediaStartup, each if it is configured.
    With appLayerIdleInactiveConfig set to setup, it stores in VarAppLayerIdleConfig, with this identity, the qoe-Reference, serviceType, qoe-MeasurementType, qoe-AreaScope, mce-Id, availableRAN-VisibleMetrics and, if it is there, appLayerMeasPriority. It gives and stores each only in its case, and with the values received. -/
abbrev appForwardsAndStores : Rule (RrcDeed (appCarried.map fun c => rcfKind c.1)) where
  sources := [⟨"38.331", "5.3.5.13d"⟩]
  strength := .must
  actors := ["UE"]
  applies x := appHeeds x
  demands x := x.done = (appCarries x x.deed.name (rcfEntry x).name && appWhole x)
  respected := reconfAt [("appLayerMeasConfig", present), (appAdds, "3"), ("ran-VisibleParameters of 3", setupValue), ("ran-VisiblePeriodicity of 3", "ms240")] (rcfAct (appCarrier 2) "3" [("ran-VisiblePeriodicity", "ms240")])
  broken := reconfAt [("appLayerMeasConfig", present), (appAdds, "3"), ("measConfigAppLayerContainer of 3", "c"), ("serviceType of 3", "vr")] (rcfAct (appCarrier 0) "3" [("measConfigAppLayerContainer", "c"), ("serviceType", "mtsi")])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appForwardsAndStores.watch : Watch appForwardsAndStores where read := rrcDeeds (appCarried.map fun c => rcfKind c.1)

/-- The stored value that is the registered PLMN. -/
def appRplmn := "the RPLMN"
def appPlmns {l : List Act} (x : RrcDeed l) (id : String) : List String := (x.value appRplmn).toList ++ x.message.all (resumeEntryOf "plmn-IdentityList" id)
def appSetsPlmns := "setting of plmn-IdentityList in VarAppLayerPLMN-ListConfig"
/-- For each entry of measConfigAppLayerToAddModList with appLayerIdleInactiveConfig set to setup, and for no other, the UE sets plmn-IdentityList in VarAppLayerPLMN-ListConfig to hold the RPLMN and, if its qoe-AreaScope has plmn-IdentityList, the PLMNs of this list, and nothing else. -/
abbrev appSetsPlmnList : Rule (RrcDeed [rcfKind appSetsPlmns]) where
  sources := [⟨"38.331", "5.3.5.13d"⟩]
  strength := .must
  actors := ["UE"]
  applies x := appHeeds x
  demands x := let id := (rcfEntry x).name; let set := (rcfEntry x).all "PLMN"; if (x.message.all appAdds).contains id && x.message.says (resumeEntryOf "appLayerIdleInactiveConfig" id) setupValue then x.done = true ∧ (appPlmns x id).all set.contains = true ∧ set.all (appPlmns x id).contains = true else x.done = false
  respected := siWithValues (reconfAt [("appLayerMeasConfig", present), (appAdds, "3"), ("appLayerIdleInactiveConfig of 3", setupValue), ("plmn-IdentityList of 3", "b")] (rcfAct appSetsPlmns "3" [("PLMN", "a"), ("PLMN", "b")])) [(appRplmn, "a")]
  broken := siWithValues (reconfAt [("appLayerMeasConfig", present), (appAdds, "3"), ("appLayerIdleInactiveConfig of 3", setupValue), ("plmn-IdentityList of 3", "b")] (rcfAct appSetsPlmns "3" [("PLMN", "b")])) [(appRplmn, "a")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appSetsPlmnList.watch : Watch appSetsPlmnList where read := rrcDeeds [rcfKind appSetsPlmns]

/-- Kinds for `reconfHas`, about a measConfigAppLayerId: a MeasurementReportAppLayer with a report of it has some of its segments submitted and not all; the submission of its report containers is suspended; the UE holds containers of it whose transmission, of a message or of one of its segments, lower layers have not confirmed; it has containers stored that wait. -/
def appHalfSent := "MeasurementReportAppLayer submitted in part"
def appPaused := "suspended submission of report containers"
def appUnconfirmed := "report container not confirmed by lower layers"
def appWaiting := "stored report container"
def appPauses : SiCase := appSays "pauseReporting" "true"
def appResumes : SiCase := fun x => appSays "pauseReporting" "false" x && reconfOwns x appPaused
def appEntryCases : List (Act × SiCase) :=
  [(considering "configured to send application layer measurement reports for the measConfigAppLayerId" "yes", appListed), (ranVisibleForward, appSays "ran-VisibleParameters" releaseValue), (ranVisibleDiscard, appSays "ran-VisibleParameters" releaseValue),
   (carriesOut "submission of the remaining segments of MeasurementReportAppLayer", fun x => appPauses x && reconfOwns x appHalfSent), (suspending "submission of application layer measurement report containers", appPauses),
   (storing "application layer measurement report containers not confirmed by lower layers", fun x => appPauses x && reconfOwns x appUnconfirmed),
   (carriesOut "submission of the stored application layer measurement report containers", fun x => appResumes x && reconfOwns x appWaiting), (resuming "submission of application layer measurement report containers", appResumes),
   (releasing "appLayerIdleInactiveConfig", appSays "appLayerIdleInactiveConfig" releaseValue)]
/-- For each measConfigAppLayerId of measConfigAppLayerToAddModList, each of these only in its case: the UE takes itself as configured to send application layer measurement reports for it, as 5.7.16 says;
    with ran-VisibleParameters set to release, it forwards the identity and tells upper layers that the RAN visible configuration is released, and discards the RAN visible reports that it received from them;
    with pauseReporting set to true, it submits the remaining segments of a MeasurementReportAppLayer of which some segments, and not all, were submitted, suspends the submission of report containers, and stores those that it has received and whose transmission lower layers have not confirmed for the message or at least one segment;
    with pauseReporting set to false, if this submission was suspended, it submits the stored containers, if any, and resumes the submission; with appLayerIdleInactiveConfig set to release, it releases it. -/
abbrev appConfigures : Rule (RrcDeed (appEntryCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13d"⟩]
  strength := .must
  actors := ["UE"]
  applies x := appHeeds x ∧ rcfJudged x appEntryCases []
  demands x := x.done = siDue x appEntryCases
  respected := reconfAt [("appLayerMeasConfig", present), (appAdds, "3"), ("pauseReporting of 3", "true")] (reconfOn (carriesOut "submission of the remaining segments of MeasurementReportAppLayer") "3") [reconfHas appHalfSent "3"]
  broken := reconfAt [("appLayerMeasConfig", present), (appAdds, "3"), ("pauseReporting of 3", "false")] (reconfOn (resuming "submission of application layer measurement report containers") "3")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appConfigures.watch : Watch appConfigures where read := rrcDeeds (appEntryCases.map (·.1))

/-! ## While the reporting is paused -/

/-- Cause: upper layers give a report container for this measConfigAppLayerId. -/
def appReportComes (id : String) : Act := askedByUpper "sending of an application layer measurement report container" id
def appLaterDeeds : List Act := [storing "application layer measurement report container from upper layers", carriesOut "submission of the application layer measurement report container to lower layers"]
/-- While the submission of report containers is suspended for a measConfigAppLayerId, the UE stores each container of it that upper layers give, and does not submit it to lower layers. -/
abbrev appKeepsPausedReports : Rule (RrcDeed appLaterDeeds) where
  sources := [⟨"38.331", "5.3.5.13d"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (appReportComes x.cause.value) ∧ x.is (reconfHas appPaused x.cause.value)
  demands x := x.done = (x.deed.verb == (storing "").verb)
  respected := upon (appReportComes "3") (storing "application layer measurement report container from upper layers") [reconfHas appPaused "3"]
  broken := upon (appReportComes "3") (carriesOut "submission of the application layer measurement report container to lower layers") [reconfHas appPaused "3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appKeepsPausedReports.watch : Watch appKeepsPausedReports where read := rrcDeeds appLaterDeeds

/-- Cause: while the reporting is paused, the memory reserved for the report containers is full. -/
def appMemoryFull := meetsInRrc "memory reserved for the application layer measurement reports full while the reporting is paused"
/-- Fact: this report is stored; it came at this rank, the first one 0, and its configuration has this appLayerMeasPriority, if it has one. -/
def appStored (report : String) (arrival : Nat) (priority : Option Nat := none) : Act :=
  { verb := "stores the report", about := pack ({ name := report, numbers := ("arrival", arrival) :: priority.toList.map ("appLayerMeasPriority", ·) } : RrcMessage) }
/-- The priority of a report as a rank: a larger value of the field is a lower priority, and no value the lowest. -/
def appRank (m : RrcMessage) : Nat := (m.number "appLayerMeasPriority").getD 17
/-- The first of two stored reports to be discarded: the one of lower priority, or else the older. -/
def appGoesFirst (a b : RrcMessage) : Bool := appRank a > appRank b || (appRank a == appRank b && (a.number "arrival").getD 0 < (b.number "arrival").getD 0)
def appDiscards (report : String) : Act := reconfOn (discarding "stored application layer measurement report") report
def appStoredNow {l : List Act} (x : RrcDeed l) : List RrcMessage := (x.known.filter fun a => a.verb == (appStored "" 0).verb).map fun a => unpack a.about
/-- The reports that go before this one and that are still there. -/
def appBefore {l : List Act} (x : RrcDeed l) : List RrcMessage :=
  (appStoredNow x).filter fun m => !x.didEarlier (appDiscards m.name) && (appStoredNow x).any fun n => n.name == reconfItem x && appGoesFirst m n
/-- When the memory reserved for the report containers is full while the reporting is paused, the UE discards stored reports: first those of the lowest priority, where a larger appLayerMeasPriority is a lower priority and a configuration without it has the lowest; among those of equal priority, or when no configuration has a priority, the older ones first. It discards at least the first one in this order, and none before another that has to go first. -/
abbrev appDiscardsInOrder : Rule (RrcDeed [discarding "stored application layer measurement report"]) where
  sources := [⟨"38.331", "5.3.5.13d"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after appMemoryFull ∧ ((appStoredNow x).any fun m => m.name == reconfItem x) = true ∧ (x.done = true ∨ x.earlier = [])
  demands x := x.done = (appBefore x).isEmpty
  respected := upon appMemoryFull (appDiscards "b") [appStored "a" 0 (some 2), appStored "b" 1 (some 9)]
  broken := upon appMemoryFull (appDiscards "b") [appStored "a" 0, appStored "b" 1]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appDiscardsInOrder.watch : Watch appDiscardsInOrder where read := rrcDeeds [discarding "stored application layer measurement report"]

/-! ## The subjects -/

/-- A UE releases one configuration, adds a second, which goes on in RRC_IDLE, and pauses it; another resumes the reporting of one. -/
def appConfigScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("appLayerMeasConfig", present), (appReleases, "1"), (appAdds, "2"), ("measConfigAppLayerContainer of 2", "c"), ("serviceType of 2", "vr"), ("pauseReporting of 2", "true"), ("appLayerIdleInactiveConfig of 2", setupValue), ("qoe-Reference of 2", "q")]))
     [asSecurityOn, reconfHas appHalfSent "2"] [appReleaseCases, appEntryCases] ["1", "2"] [(appRplmn, "a")] ++
     [(.deed, rcfAct (appCarrier 0) "2" [("measConfigAppLayerContainer", "c"), ("serviceType", "vr")]), (.deed, rcfAct (appCarrier 1) "2"), (.deed, rcfAct (appCarrier 3) "2" [("qoe-Reference", "q"), ("serviceType", "vr")]), (.deed, rcfAct appSetsPlmns "2" [("PLMN", "a")])],
   reconfTurn (receivesRrc (reconfMsg [("appLayerMeasConfig", present), (appAdds, "2"), ("pauseReporting of 2", "false"), ("ran-VisibleParameters of 2", releaseValue)])) [asSecurityOn, reconfHas appPaused "2", reconfHas appWaiting "2"] [appEntryCases] ["2"]]
def appConfigSubject : Subject where
  title := "Application layer measurement configuration"
  members := [⟨appReleasesListed.watch⟩, ⟨appForwardsAndStores.watch⟩, ⟨appConfigures.watch⟩, ⟨appSetsPlmnList.watch⟩]
  scenario := appConfigScenario
  together := Or.inr (by decide +kernel)

/-- Upper layers give a report for a paused configuration; then the memory is full, and the older of two reports of the lowest priority goes. -/
def appPauseScenario : List Event := siCourse
  [siPlain (appReportComes "3") [reconfHas appPaused "3"] [storing "application layer measurement report container from upper layers"] [carriesOut "submission of the application layer measurement report container to lower layers"] ++
   siPlain appMemoryFull [appStored "a" 0 (some 2), appStored "b" 1 (some 9), appStored "c" 2] [appDiscards "c", appDiscards "b"]]
def appPauseSubject : Subject where
  title := "Reports while the reporting is paused"
  members := [⟨appKeepsPausedReports.watch⟩, ⟨appDiscardsInOrder.watch⟩]
  scenario := appPauseScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
