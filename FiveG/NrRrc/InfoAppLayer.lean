import FiveG.NrRrc.ReconfReception
import FiveG.NrRrc.ResumeReception
import FiveG.NrRrc.InfoTransfer
import FiveG.NrRrc.ReconfAppLayer

/-! The reporting of application layer measurements (38.331 5.7.16).

**A configuration** is the fact `infoApp id fields`, for its measConfigAppLayerId. What it has to send: ("idle", present), an appLayerIdleInactiveConfig not transmitted since RRCSetup; ("stored container", c), one not transmitted since RRCSetup; ("container", c), one received from upper layers and not transmitted; ("session", "start"), the latest indication of a session; ("RAN visible", present), a RAN visible report, with ("buffer level", v), the newest first, ("playout delay", v), ("PDU session", s) and ("QFI of PDU session s", q). What governs it: ("transmissionOfSessionStartStop", "true"), ("suspended", "true") for 5.3.5.13d, ("reportingSRB", "SRB5"), ("ran-VisibleReportingSRB", "SRB5"), and the number numberOfBufferLevelEntries.
**A part** is what the UE puts in one MeasReportAppLayer, always with the measConfigAppLayerId of the configuration: the deed `infoAppPuts part entry`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)
open FiveG.NrIdle (inRrc)

def infoAppKind := "application layer measurement configuration"
def infoApp (id : String) (fields : List (String × String)) (numbers : List (String × Nat) := []) : Act := measHolds infoAppKind id fields numbers
def infoAppSupport := supporting "application layer measurement reporting"
def infoAppConfigured : SiCase := fun x => (x.known.any fun a => a.verb == (measHolds "" "" [] []).verb && a.name == infoAppKind) || x.is appLayerWithIdle || x.is appLayerWithoutIdle
def infoAppReady : SiCase := fun x => x.inState connectedState && x.is infoAppSupport && infoAppConfigured x && (x.is (configuredWith "SRB4") || x.is (configuredWith "SRB5"))
/-- Cause: the UE has something to report on the application layer. -/
def infoAppNews := meetsInRrc "application layer measurement information to report"
/-- A UE capable of application layer measurement reporting may start it in RRC_CONNECTED when at least one measConfigAppLayer, and SRB4 or SRB5, are configured. -/
abbrev infoAppMay : Rule (RrcDeed [resumeReportsIdleLogs]) where
  sources := [⟨"38.331", "5.7.16.1"⟩, ⟨"38.331", "5.7.16.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.cause = infoAppNews ∧ infoAppReady (x.retag []) = true
  demands x := x.done = true
  respected := siOn infoAppNews resumeReportsIdleLogs [inRrc connectedState, infoAppSupport, infoApp "3" [], configuredWith "SRB5"]
  broken := siOn infoAppNews resumeReportsIdleLogs [inRrc connectedState, infoAppSupport, infoApp "3" [], configuredWith "SRB5"] false
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoAppMay.watch : Watch infoAppMay where read := rrcDeeds [resumeReportsIdleLogs]

/-- For what it has to report, it does not start it in another state, without this capability, without such a configuration, or without SRB4 and SRB5. -/
abbrev infoAppOnly : Rule (RrcDeed [resumeReportsIdleLogs]) where
  sources := [⟨"38.331", "5.7.16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = infoAppNews ∧ infoAppReady (x.retag []) = false
  demands x := x.done = false
  respected := siOn infoAppNews resumeReportsIdleLogs [inRrc inactiveState, infoAppSupport, infoApp "3" [], configuredWith "SRB4"] false
  broken := siOn infoAppNews resumeReportsIdleLogs [inRrc connectedState, infoAppSupport, infoApp "3" []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoAppOnly.watch : Watch infoAppOnly where read := rrcDeeds [resumeReportsIdleLogs]

theorem infoAppMay_apart_infoAppOnly : Apart infoAppMay infoAppOnly := ⟨fun _ h k => Bool.noConfusion (h.2.symm.trans k.2)⟩
/-- What the UE has to report comes from its upper layers, not in a message of the network. -/
theorem infoAppNews_notGot {l : List Act} (x : RrcDeed l) (name : String) (h : x.cause = infoAppNews) : x.got name = false := by
  have v : (infoAppNews.verb == (receivesRrc {}).verb) = false := by decide +kernel
  simp [RrcDeed.got, h, v]
theorem infoAppNews_notResumed {l : List Act} (x : RrcDeed l) (h : x.cause = infoAppNews) : resumeHeeds x = false := by simp [resumeHeeds, infoAppNews_notGot x _ h]
theorem infoAppNews_notReconfigured {l : List Act} (x : RrcDeed l) (h : x.cause = infoAppNews) : reconfHeeds x = false := by simp [reconfHeeds, infoAppNews_notGot x _ h]
theorem infoAppMay_apart_reconfReportsAppLayer : Apart infoAppMay reconfReportsAppLayer := ⟨fun x h k => Bool.noConfusion ((infoAppNews_notReconfigured x h.1).symm.trans k)⟩
theorem infoAppMay_apart_resumeReportsAppLayer : Apart infoAppMay resumeReportsAppLayer := ⟨fun x h k => Bool.noConfusion ((infoAppNews_notResumed x h.1).symm.trans k)⟩
theorem infoAppOnly_apart_reconfReportsAppLayer : Apart infoAppOnly reconfReportsAppLayer := ⟨fun x h k => Bool.noConfusion ((infoAppNews_notReconfigured x h.1).symm.trans k)⟩
theorem infoAppOnly_apart_resumeReportsAppLayer : Apart infoAppOnly resumeReportsAppLayer := ⟨fun x h k => Bool.noConfusion ((infoAppNews_notResumed x h.1).symm.trans k)⟩

/-! ## The content -/

def infoAppParts := ["idle configuration", "stored containers", "report of upper layers", "RAN visible measurements"]
def infoAppPuts (part : String) (entry : RrcMessage) : Act := { verb := "puts in a MeasReportAppLayer of MeasurementReportAppLayer", name := part, about := pack entry }
def infoAppSession := "appLayerSessionStatus"
def infoAppBuffer := "appLayerBufferLevelList"
/-- The fields of a part, in the order of the message, for a configuration `c`; no field when the part is not due. -/
def infoAppExpected (c : RrcMessage) (part : String) : List (String × String) :=
  let all (from_ to : String) : List (String × String) := (c.all from_).map ((to, ·))
  let open_ := !c.says "suspended" "true"
  if part == "idle configuration" then (if c.has "idle" then ("appLayerIdleInactiveConfig", "values stored in VarAppLayerIdleConfig") :: (if c.says "transmissionOfSessionStartStop" "true" then [(infoAppSession, (c.get "session").getD "stop")] else []) else [])
  else if part == "stored containers" then (if open_ then all "stored container" "measReportAppLayerContainerList" else [])
  else if part == "report of upper layers" then (if open_ then all "container" "measReportAppLayerContainer" else []) ++ all "session" infoAppSession
  else if c.has "RAN visible" then (match c.number "numberOfBufferLevelEntries" with | none => all "buffer level" infoAppBuffer | some n => (all "buffer level" infoAppBuffer).take n) ++ all "playout delay" "playoutDelayForMediaStartup" ++
    (c.all "PDU session").flatMap fun s => ("pdu-SessionIdList", s) :: (c.all ("QFI of PDU session " ++ s)).map ((resumeEntryOf "QFI" s, ·))
  else []
def infoAppDue (c : RrcMessage) (part : String) : Bool := infoAppExpected c part != [] || (part == "RAN visible measurements" && c.has "RAN visible")
/-- After the start of the procedure, the UE puts in MeasurementReportAppLayer, for each configuration and with its measConfigAppLayerId, each of these parts that it has, and nothing else.
    An appLayerIdleInactiveConfig not transmitted since the last RRCSetup, with the values of VarAppLayerIdleConfig; and, if transmissionOfSessionStartStop is true, appLayerSessionStatus with the latest indication of upper layers on a session start or stop, or stop if there was none.
    The stored report containers not transmitted since RRCSetup, in measReportAppLayerContainerList, if the reporting of this configuration is not suspended as 5.3.5.13d says.
    The container received from upper layers and not transmitted, in measReportAppLayerContainer, if the reporting is not suspended; and in appLayerSessionStatus the latest session start or stop information received, suspended or not.
    A RAN visible report: in appLayerBufferLevelList the buffer levels received, the newest first, numberOfBufferLevelEntries at most if it is configured; playoutDelayForMediaStartup if the report has it; in pdu-SessionIdList the PDU session IDs that it has, each with its QoS flow identities. -/
abbrev infoAppContent : Rule (RrcDeed ((infoAppParts.map fun p => FiveG.NrIdle.kind (infoAppPuts p {})))) where
  sources := [⟨"38.331", "5.7.16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.didEarlier resumeReportsIdleLogs = true ∧ measHas x infoAppKind (unpack x.deed.about : RrcMessage).name = true
  demands x := x.done = infoAppDue (measHeld x infoAppKind (unpack x.deed.about : RrcMessage).name) x.deed.name ∧ (x.done = true → (unpack x.deed.about : RrcMessage).fields = infoAppExpected (measHeld x infoAppKind (unpack x.deed.about : RrcMessage).name) x.deed.name)
  respected := siAfterDeeds (siOn infoAppNews (infoAppPuts "RAN visible measurements" { name := "3", fields := [(infoAppBuffer, "90"), ("pdu-SessionIdList", "5"), ("QFI of 5", "1")] }) [infoApp "3" [("RAN visible", present), ("buffer level", "90"), ("buffer level", "70"), ("PDU session", "5"), ("QFI of PDU session 5", "1")] [("numberOfBufferLevelEntries", 1)]]) [resumeReportsIdleLogs]
  broken := siAfterDeeds (siOn infoAppNews (infoAppPuts "report of upper layers" { name := "3", fields := [("measReportAppLayerContainer", "c1")] }) [infoApp "3" [("container", "c1"), ("suspended", "true")]]) [resumeReportsIdleLogs]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoAppContent.watch : Watch infoAppContent where read := rrcDeeds ((infoAppParts.map fun p => FiveG.NrIdle.kind (infoAppPuts p {})))

def infoAppSrb (c : RrcMessage) (field : String) : String := (c.get field).getD "SRB4"
/-- When the SRB of reportingSRB and the one of ran-VisibleReportingSRB, each SRB4 if absent, are not the same for a configuration, no MeasurementReportAppLayer has both its ran-VisibleMeasurements and its measReportAppLayerContainer or appLayerSessionStatus. A field of the message is named here after its configuration, "ran-VisibleMeasurements of 3". -/
abbrev infoAppSeparate : Rule (RrcDeed [submission measurementReportAppLayer]) where
  sources := [⟨"38.331", "5.7.16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := (x.known.all fun a => a.verb != (measHolds "" "" [] []).verb || a.name != infoAppKind || infoAppSrb (unpack a.about) "reportingSRB" == infoAppSrb (unpack a.about) "ran-VisibleReportingSRB" || !x.sent.has (resumeEntryOf "ran-VisibleMeasurements" a.value) || !(x.sent.has (resumeEntryOf "measReportAppLayerContainer" a.value) || x.sent.has (resumeEntryOf infoAppSession a.value))) = true
  respected := siOn infoAppNews (submitsRrc { name := measurementReportAppLayer, fields := [("ran-VisibleMeasurements of 3", present)] }) [infoApp "3" [("reportingSRB", "SRB5")]]
  broken := siOn infoAppNews (submitsRrc { name := measurementReportAppLayer, fields := [("ran-VisibleMeasurements of 3", present), ("measReportAppLayerContainer of 3", "c1")] }) [infoApp "3" [("reportingSRB", "SRB5")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoAppSeparate.watch : Watch infoAppSeparate where read := rrcDeeds [submission measurementReportAppLayer]

/-! ## The transmission -/

/-- Cause: a MeasurementReportAppLayer is encoded, for this SRB: the one of reportingSRB or of ran-VisibleReportingSRB, and SRB4 where the field is absent. Fact: rrc-SegAllowedSRB4, or rrc-SegAllowedSRB5, of appLayerMeasConfig enables the segmentation on it. -/
def infoAppSrbs := ["SRB4", "SRB5"]
def infoAppEncoded (srb : String) : Act := meetsInRrc "encoded MeasurementReportAppLayer to send" srb
def infoAppSegmentation (srb : String) : Act := configuredWith "rrc-SegAllowed of appLayerMeasConfig" srb
def infoAppSegments (srb : String) : Act := initiates "5.7.7" ("MeasurementReportAppLayer via " ++ srb)
def infoAppVia (srb : String) : Act := { verb := "submits MeasurementReportAppLayer via", name := srb }
def infoAppWayCases : List (Act × SiCase) := infoAppSrbs.flatMap (fun s =>
  [(infoAppSegments s, fun x => x.cause == infoAppEncoded s && x.is infoTooLarge && x.is (infoAppSegmentation s)), (infoAppVia s, fun x => x.cause == infoAppEncoded s && x.isNot infoTooLarge)]) ++
  [(discarding "encoded MeasurementReportAppLayer", fun x => x.is infoTooLarge && x.isNot (infoAppSegmentation x.cause.value)), (submission measurementReportAppLayer, siNone [infoTooLarge])]
/-- The UE submits each encoded MeasurementReportAppLayer to lower layers via its SRB, SRB4 or SRB5: that of reportingSRB or ran-VisibleReportingSRB, SRB4 where they are absent. If it is larger than the maximum size of a PDCP SDU, it is not submitted as it is: the UE starts the segmentation of 5.7.7 for this SRB if rrc-SegAllowedSRB4, or rrc-SegAllowedSRB5, of appLayerMeasConfig enables it, and otherwise discards the message. -/
abbrev infoAppWay : Rule (RrcDeed (infoAppWayCases.map (·.1))) where
  sources := [⟨"38.331", "5.7.16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (infoAppSrbs.map infoAppEncoded).contains x.cause = true ∧ siInCases x infoAppWayCases
  demands x := x.done = siDue x infoAppWayCases
  respected := siOn (infoAppEncoded "SRB5") (infoAppSegments "SRB5") [infoTooLarge, infoAppSegmentation "SRB5"]
  broken := siOn (infoAppEncoded "SRB5") (infoAppSegments "SRB5") [infoTooLarge, infoAppSegmentation "SRB4"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infoAppWay.watch : Watch infoAppWay where read := rrcDeeds (infoAppWayCases.map (·.1))

/-- A UE reports for two configurations, on SRB4 then on SRB5; another has no SRB for it. -/
def infoAppLayerScenario : List Event := siCourse
  [siPlain infoAppNews [inRrc connectedState, infoAppSupport, configuredWith "SRB4", configuredWith "SRB5", infoApp "3" [("idle", present), ("transmissionOfSessionStartStop", "true")], infoApp "4" [("container", "c1"), ("RAN visible", present), ("playout delay", "20"), ("ran-VisibleReportingSRB", "SRB5")]]
   [resumeReportsIdleLogs, infoAppPuts "idle configuration" { name := "3", fields := [("appLayerIdleInactiveConfig", "values stored in VarAppLayerIdleConfig"), (infoAppSession, "stop")] }, infoAppPuts "report of upper layers" { name := "4", fields := [("measReportAppLayerContainer", "c1")] }, infoAppPuts "RAN visible measurements" { name := "4", fields := [("playoutDelayForMediaStartup", "20")] }]
   [infoAppPuts "stored containers" { name := "4" }] ++
   uponCause (infoAppEncoded "SRB4") [infoAppVia "SRB4", submitsRrc { name := measurementReportAppLayer, fields := [("measReportAppLayerContainer of 4", "c1")] }] ++ uponCause (infoAppEncoded "SRB5") [infoAppVia "SRB5", submitsRrc { name := measurementReportAppLayer, fields := [("ran-VisibleMeasurements of 4", present)] }],
   siPlain infoAppNews [inRrc connectedState, infoAppSupport, infoApp "3" []] [] [resumeReportsIdleLogs]]
def infoAppLayerSubject : Subject where
  title := "Application layer measurement reporting"
  members := [⟨infoAppMay.watch⟩, ⟨infoAppOnly.watch⟩, ⟨infoAppContent.watch⟩, ⟨infoAppSeparate.watch⟩, ⟨infoAppWay.watch⟩]
  scenario := infoAppLayerScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
