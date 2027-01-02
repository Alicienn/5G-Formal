import FiveG.NrRrc.ClauseAdditions
import FiveG.NrRrc.Timers
import FiveG.NrRrc.ResumeComplete
import FiveG.NrRrc.AssistContents

/-! What the first readings found missing in the general clauses of 38.331: the logical channels of the signalling radio bearers (4.2.2), ciphering without integrity protection (5.3.1.2), fields of SIB1, and what the table of the timers leaves out (7.1.1). -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.NrIdle (inRrc inSib1)
open FiveG.Gtpu (pack unpack)

/-! ## Logical channels (4.2.2) -/

/-- Deed: the node sends the RRC messages of this signalling radio bearer on this logical channel of Uu. -/
def generalUsesChannel (srb channel : String) : Act := { verb := "sends on a logical channel the messages of", name := srb, value := channel }
def generalSrbs : List String := ["SRB0", "SRB1", "SRB2", "SRB3", "SRB4", "SRB5", "SRB6"]
def generalChannelUses : List Act := generalSrbs.flatMap fun s => ["CCCH", "DCCH"].map (generalUsesChannel s)

/-- The RRC messages of SRB0 use the CCCH logical channel, those of SRB1 to SRB6 the DCCH, and none of them the other channel. This is not said of SRB0, SRB1 and SRB2 of an L2 U2N Remote UE or of an L2 Intermediate U2N Relay UE, which `generalSrbsThroughRelay` is about. -/
abbrev generalChannelOfSrb : Rule (RrcDeed generalChannelUses) where
  sources := [⟨"38.331", "4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ ((x.is remoteUe || x.is intermediateRelay) && ["SRB0", "SRB1", "SRB2"].contains x.deed.name) = false
  demands x := x.deed.value = (if x.deed.name == "SRB0" then "CCCH" else "DCCH")
  respected := upon (meetsInRrc "a message to send") (generalUsesChannel "SRB3" "DCCH") [asSecurityOn]
  broken := upon (meetsInRrc "a message to send") (generalUsesChannel "SRB1" "CCCH")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalChannelOfSrb.watch : Watch generalChannelOfSrb where read := rrcDeeds generalChannelUses

/-! ## Ciphering and integrity protection (5.3.1.2) -/

/-- Ciphering of RRC signalling is never activated alone: a UE that has it configured has integrity protection applied by the same message. The opposite case is in `generalCipheringWithIntegrity`. -/
abbrev generalIntegrityWithCiphering : Rule (RrcDeed [cipheringAfter]) where
  sources := [⟨"38.331", "5.3.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.didEarlier integrityAtOnce = true
  respected := { deed := cipheringAfter, cause := receivesRrc { name := securityModeCommand }, earlier := [integrityAtOnce] }
  broken := { deed := cipheringAfter, cause := receivesRrc { name := securityModeCommand } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalIntegrityWithCiphering.watch : Watch generalIntegrityWithCiphering where read := rrcDeeds [cipheringAfter]

/-! ## SIB1 -/

def sib1ForOthers : List (Act × SiCase) := [(sib1Heeds "cellBarredNTN", siNone [siNtnCapable]), (sib1Heeds "cellBarredATG", siNone [siAtgCapable])]

/-- cellBarredNTN is only for UEs capable of NTN, and cellBarredATG only for UEs capable of ATG: another UE lets the field count for nothing. -/
abbrev sib1BarringForOthers : Rule (RrcDeed (sib1ForOthers.map (·.1))) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siDue x sib1ForOthers = true
  demands x := x.done = false
  respected := upon (meetsInRrc "the reading of SIB1") (sib1Heeds "cellBarredNTN") [siAtgCapable] (done := false)
  broken := upon (meetsInRrc "the reading of SIB1") (sib1Heeds "cellBarredATG") [siNtnCapable]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1BarringForOthers.watch : Watch sib1BarringForOthers where read := rrcDeeds (sib1ForOthers.map (·.1))

/-- The value that SIB1 has in this field. -/
def sib1Value {l : List Act} (x : RrcDeed l) (field : String) : Option String := (x.known.find? fun a => a.verb == (sib1Says "" "").verb && a.name == field).map (·.value)
/-- Deed: the UE gives this parameter of 38.304 a value, in dB; the value is what the deed is about. -/
def sib1Gives (parameter : String) (dB : Nat) : Act := (carriesOut ("choice of a value in dB for " ++ parameter)).of (pack dB)
/-- The two offsets of 38.304, each with its field and the number of dB for one unit of the field. -/
def sib1Offsets : List (String × String × Nat) := [("Qrxlevminoffset", "q-RxLevMinOffset", 2), ("Qqualminoffset", "q-QualMinOffset", 1)]
def sib1OffsetDeeds : List Act := sib1Offsets.map fun r => FiveG.NrIdle.kind (sib1Gives r.1 0)

/-- From the fields of SIB1, the UE takes as Qrxlevminoffset twice the value of q-RxLevMinOffset, in dB, and as Qqualminoffset the value of q-QualMinOffset itself, in dB. -/
abbrev sib1OffsetValues : Rule (RrcDeed sib1OffsetDeeds) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ (sib1Offsets.any fun r => FiveG.NrIdle.kind x.deed == FiveG.NrIdle.kind (sib1Gives r.1 0) && (sib1Value x r.2.1).isSome) = true
  demands x := (sib1Offsets.all fun r => FiveG.NrIdle.kind x.deed != FiveG.NrIdle.kind (sib1Gives r.1 0) || (sib1Value x r.2.1).all fun v => (unpack x.deed.about : Nat) == r.2.2 * assistNumber v) = true
  respected := upon sib1NeedsValue (sib1Gives "Qrxlevminoffset" 6) [sib1Says "q-RxLevMinOffset" "3"]
  broken := upon sib1NeedsValue (sib1Gives "Qqualminoffset" 6) [sib1Says "q-QualMinOffset" "3"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1OffsetValues.watch : Watch sib1OffsetValues where read := rrcDeeds sib1OffsetDeeds

/-- Fact: SIB1 has this list, with these entries in order. -/
def sib1Lists (field : String) (entries : List String) : Act := { verb := "reads in SIB1 the list", name := field, about := pack entries }
def sib1Entries {l : List Act} (x : RrcDeed l) (field : String) : Option (List String) := (x.known.find? fun a => a.verb == (sib1Lists "" []).verb && a.name == field).map fun a => unpack a.about
/-- Value: the place of the network that the access is for among all the PLMNs and SNPNs of SIB1, those of the PLMN list first, then those of the NPN list; the first has the place 1. -/
def sib1Place := "place of the selected network among the PLMNs and SNPNs of SIB1"
/-- Deed: the UE judges by this value, a, b, c or notConfigured, whether Access Category 1 is for it. -/
def sib1JudgesBy (value : String) : Act := reconfOn (carriesOut "choice of the assistance value for Access Category 1") value
def sib1NewAssistance := "uac-AC1-SelectAssistInfo"
def sib1CommonAssistance := "plmnCommon of uac-AccessCategory1-SelectionAssistanceInfo"
def sib1ListAssistance := "individualPLMNList of uac-AccessCategory1-SelectionAssistanceInfo"
/-- The value for the selected network: from the new list if SIB1 has it; if not, the common value, or the entry of the old list. -/
def sib1Assistance {l : List Act} (x : RrcDeed l) : Option String :=
  let own (entries : List String) : Option String := (x.value sib1Place).bind fun p => if assistNumber p == 0 then none else entries[assistNumber p - 1]?
  (sib1Entries x sib1NewAssistance).elim ((sib1Value x sib1CommonAssistance).or ((sib1Entries x sib1ListAssistance).bind own)) own

/-- To know whether Access Category 1 is for it, the UE takes from SIB1 the value that goes with its network. In uac-AC1-SelectAssistInfo, and in individualPLMNList of uac-AccessCategory1-SelectionAssistanceInfo, the first entry is for the first network among all the PLMNs and SNPNs of the two lists of identities, the second entry for the second, and so on; plmnCommon is one value for all of them. In uac-AC1-SelectAssistInfo, notConfigured says that Access Category 1 is not configured for the network. Where SIB1 has uac-AC1-SelectAssistInfo, it is this list that counts. -/
abbrev sib1AssistancePerNetwork : Rule (RrcDeed [FiveG.NrIdle.kind (sib1JudgesBy "")]) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ (sib1Assistance x).isSome = true
  demands x := sib1Assistance x = some (reconfItem x)
  respected := siWithValues (upon (meetsInRrc "an access attempt") (sib1JudgesBy "c") [sib1Lists sib1NewAssistance ["a", "c", "notConfigured"], sib1Says sib1CommonAssistance "b"]) [(sib1Place, "2")]
  broken := siWithValues (upon (meetsInRrc "an access attempt") (sib1JudgesBy "a") [sib1Lists sib1ListAssistance ["a", "b"]]) [(sib1Place, "2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1AssistancePerNetwork.watch : Watch sib1AssistancePerNetwork where read := rrcDeeds [FiveG.NrIdle.kind (sib1JudgesBy "")]

def sib1MusimMessages : List Act := [submission rrcSetupComplete, submission rrcResumeComplete, submission rrcReestablishmentComplete]

/-- musim-CapRestrictionAllowed in SIB1 is what lets the UE send musim-CapRestrictionInd: without this field, RRCSetupComplete, RRCResumeComplete and RRCReestablishmentComplete do not have it. -/
abbrev sib1MusimOnlyIfAllowed : Rule (RrcDeed sib1MusimMessages) where
  sources := [⟨"38.331", "SIB1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.isNot (sibHas inSib1 "musim-CapRestrictionAllowed") = true
  demands x := x.sent.has "musim-CapRestrictionInd" = false
  respected := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete })
  broken := gets { name := rrcSetup } (submitsRrc { name := rrcSetupComplete, fields := [("musim-CapRestrictionInd", "true")] })
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1MusimOnlyIfAllowed.watch : Watch sib1MusimOnlyIfAllowed where read := rrcDeeds sib1MusimMessages

/-! ## What the table of the timers leaves out (7.1.1)

The table is informative, and a procedure may start or stop a timer in a case that it does not name. So these rules only judge the events that the table has, those of `timersEvent`: an event in the row of one timer is no reason to start, or to stop, another. -/

/-- On the events of the table of timers, a timer does not start when none of them is a start event of its own row in `timersStarts`. -/
abbrev timersStartOnlyThen : Rule (RrcDeed (timersNames.map starts)) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = timersNow ∧ timersMeets x timersStarts = false
  demands x := x.done = false
  respected := siOn timersNow (starts "T316") [timersEvent "RRCSetupRequest transmitted"] false
  broken := siOn timersNow (starts "T316") [timersEvent "RRCSetupRequest transmitted"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersStartOnlyThen.watch : Watch timersStartOnlyThen where read := rrcDeeds (timersNames.map starts)

/-- On the events of the table of timers, a running timer does not stop when none of them is a stop event of its own row in `timersStops`. -/
abbrev timersStopOnlyThen : Rule (RrcDeed (timersNames.map stops)) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.cause = timersNow ∧ x.runs x.deed.name = true ∧ timersMeets x timersStops = false
  demands x := x.done = false
  respected := siOn timersNow (stops "T311") [timerRuns "T311", timersEvent "entry in RRC_IDLE"] false
  broken := siOn timersNow (stops "T311") [timerRuns "T311", timersEvent "entry in RRC_IDLE"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersStopOnlyThen.watch : Watch timersStopOnlyThen where read := rrcDeeds (timersNames.map stops)

/-- When T348 expires, the UE does not apply the restriction that no SCG is supported unless it had named the PSCell, by its ServCellIndex, among the cells to release. -/
abbrev timersKeepScg : Rule (RrcDeed [timersWithoutScg]) where
  sources := [⟨"38.331", "7.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires "T348") = true ∧ x.isNot timersPsCellNamed = true
  demands x := x.done = false
  respected := siOn (expires "T348") timersWithoutScg [] false
  broken := siOn (expires "T348") timersWithoutScg
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timersKeepScg.watch : Watch timersKeepScg where read := rrcDeeds [timersWithoutScg]

/-- A UE reads SIB1, asks for access, sets up its connection and its security. -/
def generalRepairScenario : List Event := siCourse
  [siPlain (meetsInRrc "the reading of SIB1") [] [] [sib1Heeds "cellBarredNTN", sib1Heeds "cellBarredATG"] ++ siPlain sib1NeedsValue [sib1Says "q-RxLevMinOffset" "3", sib1Says "q-QualMinOffset" "3"] [sib1Gives "Qrxlevminoffset" 6, sib1Gives "Qqualminoffset" 3] ++
   siPlain (meetsInRrc "an access attempt") [sib1Lists sib1NewAssistance ["a", "c"]] [sib1JudgesBy "c", generalUsesChannel "SRB0" "CCCH"] [] [(sib1Place, "2")] ++ uponCause (receivesRrc { name := rrcSetup }) [submitsRrc { name := rrcSetupComplete }, generalUsesChannel "SRB1" "DCCH"] ++
   uponCause (receivesRrc { name := securityModeCommand }) [integrityAtOnce, cipheringAfter]]
def generalRepairSubject : Subject where
  title := "Logical channels, ciphering, fields of SIB1"
  members := [⟨generalChannelOfSrb.watch⟩, ⟨generalIntegrityWithCiphering.watch⟩, ⟨sib1BarringForOthers.watch⟩, ⟨sib1OffsetValues.watch⟩, ⟨sib1AssistancePerNetwork.watch⟩, ⟨sib1MusimOnlyIfAllowed.watch⟩]
  scenario := generalRepairScenario
  together := Or.inr (by decide +kernel)

/-- A UE sends RRCSetupRequest, receives the answer, and later sees T348 expire. -/
def timersRepairScenario : List Event := siCourse
  [siPlain timersNow [timersEvent "RRCSetupRequest transmitted"] [starts "T300"] [starts "T316"] ++ siPlain timersNow [timerRuns "T300", timerRuns "T320", timersEvent "RRCSetup or RRCReject received"] [stops "T300"] [stops "T320"] ++ uponCause (expires "T348") [] [timersWithoutScg]]
def timersRepairSubject : Subject where
  title := "Timers that an event does not concern"
  members := [⟨timersStartOnlyThen.watch⟩, ⟨timersStopOnlyThen.watch⟩, ⟨timersKeepScg.watch⟩]
  scenario := timersRepairScenario
  together := Or.inr (by decide +kernel)

/-! An event of the table is in the row of a timer or is not. -/
theorem timersStart_apart_timersStartOnlyThen : Apart timersStart timersStartOnlyThen := ⟨fun _ h k => Bool.noConfusion (h.2.symm.trans k.2)⟩
theorem timersStop_apart_timersStopOnlyThen : Apart timersStop timersStopOnlyThen := ⟨fun _ h k => Bool.noConfusion (h.2.2.symm.trans k.2.2)⟩

end FiveG.NrRrc
