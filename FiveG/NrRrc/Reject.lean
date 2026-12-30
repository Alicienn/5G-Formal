import FiveG.NrRrc.Reading

/-! RRC connection reject (38.331 5.3.15): what a UE does when the network refuses its establishment or its resumption.

## How a reject is written

* The cause is the reception of RRCReject; the request that it answers is the last message that the UE submitted (`answered`): RRCSetupRequest, RRCResumeRequest or RRCResumeRequest1.
* Why the UE tried is a fact: `rejectUpperRequest` (upper layers asked for it), `rejectUpperResume` (they triggered the resumption), `rejectRnaUpdate`, `rejectForSdt`, `rejectT380Expired`, `rejectForMulticast`.
* T302 is started with the waitTime of the message in `about`: `(starts t302).of (letters "s10")`.
* An L2 U2N Relay UE writes the indication to upper layers before 5.8.9.10, when it writes both. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires letters)

/-! ## Words of this clause -/

/-- Facts on the attempt that was refused. -/
def rejectUpperRequest := fact "connecting because upper layers asked for it"
def rejectUpperResume := fact "resuming because upper layers triggered it"
def rejectRnaUpdate := fact "resuming for an RNA update"
def rejectForSdt := fact "resuming for SDT"
def rejectT380Expired := fact "having seen T380 expire"
def rejectForMulticast := fact "resuming for multicast reception"
/-- Facts: SRB2 is resumed; a DRB is not suspended; radio bearers are configured for SDT. -/
def rejectSrb2Resumed := fact "with SRB2 resumed"
def rejectDrbActive := fact "with a DRB not suspended"
def rejectSdtBearers := fact "with radio bearers configured for SDT"

def rejectResumeRequests : List String := [rrcResumeRequest, rrcResumeRequest1]
/-- The UE gets RRCReject while it tries to set up or resume a connection. -/
def rejectGot {l : List Act} (x : RrcDeed l) : Bool := x.got rrcReject && x.answers (rrcSetupRequest :: rejectResumeRequests)
/-- A reject that answers a request of resumption. -/
def rejectOfResume {l : List Act} (x : RrcDeed l) : Bool := rejectGot x && x.answers rejectResumeRequests

/-- Deeds. -/
def rejectReleasesMacGroup := releasing "default MAC Cell Group configuration"
def rejectSetupFailure := informsUpper "failure to set up the RRC connection"
def rejectResumeFailure := informsUpper "failure to resume the RRC connection"
def rejectPendingRna := setsValue "pendingRNA-Update" "true"
def rejectKeys : List Act := [kgnb, kRrcEnc, kRrcInt, kUpInt, kUpEnc].map discarding
def rejectSrbSteps : List Act := [carriesOut "PDCP SDU discard for SRB1", reestablishing "RLC entity of SRB1"]
def rejectSrb2Steps : List Act := [carriesOut "PDCP SDU discard for SRB2", reestablishing "RLC entity of SRB2"]
def rejectDrbSteps : List Act := [tellsLower "PDCP suspend of each DRB not suspended", reestablishing "RLC entity of each DRB not suspended"]
def rejectSuspendsSrb1 := suspending "SRB1"
def rejectSuspendsSdtBearers := suspending "radio bearers configured for SDT"
def rejectPc5Indication := informsUpper "need of PC5 unicast link release with remote or child UEs"
def rejectStopsPaging := carriesOut "end of the monitoring of paging"
def rejectTimers : List String := [t300, t319, t319a, t302]

/-- An example: this deed upon RRCReject with these fields, which answers a message of this name. -/
def rejectAt {l : List Act} (req : String) (fields : List (String × String)) (deed : Act) (known : List Act := []) (done : Bool := true) : RrcDeed l :=
  { gets (l := l) { name := rrcReject, fields := fields } deed known done with answered := { name := req } }

/-! ## Rules -/

/-- When RRCReject comes while the UE tries to set up or resume a connection, it stops each of T300, T319, T319a and T302 that runs. -/
abbrev rejectStopsTimers : Rule (RrcDeed (rejectTimers.map stops)) where
  sources := [⟨"38.331", "5.3.15.1"⟩, ⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x ∧ x.runs x.deed.name
  demands x := x.done = true
  respected := rejectAt rrcSetupRequest [] (stops t300) [timerRuns t300]
  broken := rejectAt rrcSetupRequest [] (stops t300) [timerRuns t300] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectStopsTimers.watch : Watch rejectStopsTimers where read := rrcDeeds (rejectTimers.map stops)

/-- Stopping T319a, the UE considers that SDT is no longer ongoing. -/
abbrev rejectEndsSdt : Rule (RrcDeed [sdtOver]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x ∧ x.runs t319a
  demands x := x.done = true
  respected := rejectAt rrcResumeRequest [] sdtOver [timerRuns t319a]
  broken := rejectAt rrcResumeRequest [] sdtOver [timerRuns t319a] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectEndsSdt.watch : Watch rejectEndsSdt where read := rrcDeeds [sdtOver]

/-- The UE resets MAC and releases the default MAC Cell Group configuration, unless the refused attempt was a resumption for multicast reception: then it does neither. -/
abbrev rejectResetsMac : Rule (RrcDeed [macReset, rejectReleasesMacGroup]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x = true
  demands x := x.done = !(x.answers rejectResumeRequests && x.is rejectForMulticast)
  respected := rejectAt rrcResumeRequest [] macReset [rejectForMulticast] (done := false)
  broken := rejectAt rrcResumeRequest [] macReset [rejectForMulticast]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectResetsMac.watch : Watch rejectResetsMac where read := rrcDeeds [macReset, rejectReleasesMacGroup]

/-- The UE starts T302 exactly when the message has waitTime, and with that value. -/
abbrev rejectStartsT302 : Rule (RrcDeed [starts t302]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x = true
  demands x := x.done = (x.message.get waitTime).any (fun w => x.deed.about == letters w)
  respected := rejectAt rrcSetupRequest [(waitTime, "s10")] ((starts t302).of (letters "s10"))
  broken := rejectAt rrcSetupRequest [(waitTime, "s10")] ((starts t302).of (letters "s4"))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectStartsT302.watch : Watch rejectStartsT302 where read := rrcDeeds [starts t302]

/-- The UE tells upper layers that barring applies to every access category but 0 and 2 exactly when they had asked for the refused attempt. -/
abbrev rejectTellsBarring : Rule (RrcDeed [barringExceptZeroAndTwo]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x = true
  demands x := x.done = x.is rejectUpperRequest
  respected := rejectAt rrcSetupRequest [] barringExceptZeroAndTwo [rejectUpperRequest]
  broken := rejectAt rrcSetupRequest [] barringExceptZeroAndTwo []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectTellsBarring.watch : Watch rejectTellsBarring where read := rrcDeeds [barringExceptZeroAndTwo]

/-- Refused a setup, the UE tells upper layers that the setup failed, and not that a resumption failed; refused a resumption that upper layers triggered, it tells them that the resumption failed, and not that a setup failed. -/
abbrev rejectTellsFailure : Rule (RrcDeed [rejectSetupFailure, rejectResumeFailure]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x ∧ (x.answers [rrcSetupRequest] ∨ x.is rejectUpperResume)
  demands x := x.done = (if x.isDeed rejectSetupFailure then x.answers [rrcSetupRequest] else x.answers rejectResumeRequests)
  respected := rejectAt rrcResumeRequest1 [] rejectResumeFailure [rejectUpperResume]
  broken := rejectAt rrcResumeRequest1 [] rejectSetupFailure [rejectUpperResume]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectTellsFailure.watch : Watch rejectTellsFailure where read := rrcDeeds [rejectSetupFailure, rejectResumeFailure]

/-- Refused a resumption for an RNA update, or for SDT after T380 expired, the UE sets pendingRNA-Update to true; in no other case does the reject set it. -/
abbrev rejectSetsPendingRna : Rule (RrcDeed [rejectPendingRna]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x = true
  demands x := x.done = (x.answers rejectResumeRequests && (x.is rejectRnaUpdate || (x.is rejectForSdt && x.is rejectT380Expired)))
  respected := rejectAt rrcResumeRequest [] rejectPendingRna [rejectForSdt, rejectT380Expired]
  broken := rejectAt rrcResumeRequest [] rejectPendingRna [rejectForSdt]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectSetsPendingRna.watch : Watch rejectSetsPendingRna where read := rrcDeeds [rejectPendingRna]

/-- Refused a resumption, the UE discards KgNB and the four keys derived from it in 5.3.13.3; refused a setup, it has ended the procedure and discards none of them. -/
abbrev rejectDiscardsKeys : Rule (RrcDeed rejectKeys) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x = true
  demands x := x.done = x.answers rejectResumeRequests
  respected := rejectAt rrcResumeRequest [] (discarding kgnb)
  broken := rejectAt rrcSetupRequest [] (discarding kgnb)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectDiscardsKeys.watch : Watch rejectDiscardsKeys where read := rrcDeeds rejectKeys

/-- Refused a resumption for SDT, the UE has the PDCP entity discard its SDUs and re-establishes the RLC entity, for SRB1, and for SRB2 when it is resumed; it indicates PDCP suspend to lower layers and re-establishes the RLC entity of each DRB not suspended.
It does these steps in no other case. -/
abbrev rejectSdtSteps : Rule (RrcDeed (rejectSrbSteps ++ rejectSrb2Steps ++ rejectDrbSteps)) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x = true
  demands x := x.done = (rejectOfResume x && x.is rejectForSdt && (rejectSrbSteps.contains x.deed || (rejectSrb2Steps.contains x.deed && x.is rejectSrb2Resumed)
    || (rejectDrbSteps.contains x.deed && x.is rejectDrbActive)))
  respected := rejectAt rrcResumeRequest [] (reestablishing "RLC entity of SRB2") [rejectForSdt, rejectSrb2Resumed]
  broken := rejectAt rrcResumeRequest [] (reestablishing "RLC entity of SRB2") [rejectForSdt]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectSdtSteps.watch : Watch rejectSdtSteps where read := rrcDeeds (rejectSrbSteps ++ rejectSrb2Steps ++ rejectDrbSteps)

/-- Refused a resumption, the UE suspends SRB1, and the radio bearers configured for SDT if there are any; refused a setup, it suspends neither. -/
abbrev rejectSuspendsBearers : Rule (RrcDeed [rejectSuspendsSrb1, rejectSuspendsSdtBearers]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := rejectGot x = true
  demands x := x.done = (rejectOfResume x && (x.isDeed rejectSuspendsSrb1 || x.is rejectSdtBearers))
  respected := rejectAt rrcResumeRequest [] rejectSuspendsSrb1
  broken := rejectAt rrcResumeRequest [] rejectSuspendsSrb1 (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectSuspendsBearers.watch : Watch rejectSuspendsBearers where read := rrcDeeds [rejectSuspendsSrb1, rejectSuspendsSdtBearers]

/-- An L2 U2N Relay UE that gets RRCReject does one of two things, not both: it indicates to upper layers that the PC5 unicast links with its remote or child UEs are to be released, or it sends them NotificationMessageSidelink as 5.8.9.10 says. -/
abbrev rejectRelayTells : Rule (RrcDeed [actsAs "5.8.9.10"]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.got rrcReject ∧ (x.is relayUe ∨ x.is intermediateRelay)
  demands x := x.done = !x.didEarlier rejectPc5Indication
  respected := { rejectAt (l := [actsAs "5.8.9.10"]) rrcSetupRequest [] (actsAs "5.8.9.10") [relayUe] (done := false) with earlier := [rejectPc5Indication] }
  broken := rejectAt rrcSetupRequest [] (actsAs "5.8.9.10") [relayUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectRelayTells.watch : Watch rejectRelayTells where read := rrcDeeds [actsAs "5.8.9.10"]

/-- In RRC_INACTIVE, while T302 runs, the UE does not stop monitoring paging. -/
abbrev rejectKeepsPaging : Rule (RrcDeed [rejectStopsPaging]) where
  sources := [⟨"38.331", "5.3.15.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inState inactiveState ∧ x.runs t302
  demands x := x.done = false
  respected := upon (expires t300) rejectStopsPaging [FiveG.NrIdle.inactive, timerRuns t302] (done := false)
  broken := upon (expires t300) rejectStopsPaging [FiveG.NrIdle.inactive, timerRuns t302]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectKeepsPaging.watch : Watch rejectKeepsPaging where read := rrcDeeds [rejectStopsPaging]

end FiveG.NrRrc
