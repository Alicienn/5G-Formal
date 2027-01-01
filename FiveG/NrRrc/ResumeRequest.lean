import FiveG.NrRrc.ResumeInitiation
import FiveG.NrRrc.ReestInitiation
import FiveG.NrRrc.EstablishmentFailure

/-! The request to resume, and the failures that end a resumption (38.331 5.3.13.3, 5.3.13.5). The choice between the two request messages is in `resumeSubmits`. The steps of 5.3.13.3 belong to the turn in which the UE initiates the procedure. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact starts stops expires)
open FiveG.NrIdle (inRrc inSib1)
open FiveG.Gtpu (pack unpack)

/-! ## 5.3.13.3: what the request says -/

def resumeFullId := sibHas inSib1 "useFullResumeID"
/-- The resumeIdentity of the request is the fullI-RNTI that the UE stores when SIB1 has useFullResumeID, and its shortI-RNTI when it has not. -/
abbrev resumeIdentitySet : Rule (RrcDeed resumeRequests) where
  sources := [⟨"38.331", "5.3.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeSends x
  demands x := (x.sent.get sib1ResumeIdentity).isSome ∧ x.sent.get sib1ResumeIdentity = x.value (if x.is resumeFullId then pagingFullIRnti else sib1ShortIRnti)
  respected := siWithValues (upon (askedByUpper resumeRequest) (resumeExample "mo-Data")) resumeExampleValues
  broken := siWithValues (upon (askedByUpper resumeRequest) (resumeExample "mo-Data") [resumeFullId]) resumeExampleValues
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeIdentitySet.watch : Watch resumeIdentitySet where read := rrcDeeds resumeRequests

/-- The resumeMAC-I of the request is the 16 least significant bits of the MAC-I that the next rule describes. -/
abbrev resumeMacSet : Rule (RrcDeed resumeRequests) where
  sources := [⟨"38.331", "5.3.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeSends x
  demands x := (x.sent.get "resumeMAC-I").isSome ∧ x.sent.get "resumeMAC-I" = x.value resumeMacBits
  respected := siWithValues (upon (askedByUpper resumeRequest) (resumeExample "mo-Data")) resumeExampleValues
  broken := siWithValues (upon (askedByUpper resumeRequest) (resumeExample "mo-Data" "0000")) resumeExampleValues
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeMacSet.watch : Watch resumeMacSet where read := rrcDeeds resumeRequests

/-- Deed: the UE calculates the MAC-I for resumeMAC-I over this, with this key and this algorithm, and these COUNT, BEARER and DIRECTION. -/
def resumeCalculatesMac (over key algorithm : String) (count bearer direction : Nat) : Act :=
  { verb := "calculates the MAC-I for resumeMAC-I", about := pack ({ name := over, fields := [("key", key), ("algorithm", algorithm)], numbers := [("COUNT", count), ("BEARER", bearer), ("DIRECTION", direction)] } : RrcMessage) }
def resumeMacKind : Act := { verb := (resumeCalculatesMac "" "" "" 0 0 0).verb }
def resumeMacInput := "VarResumeMAC-Input encoded as in clause 8"
def resumeStoredKey := "KRRCint of the UE Inactive AS context"
def resumeStoredAlgorithm := "integrity protection algorithm configured before"
/-- The MAC-I behind resumeMAC-I is calculated over the encoding of VarResumeMAC-Input, with the KRRCint of the UE Inactive AS context, not the key derived for the resumption, and the integrity protection algorithm configured before, every bit of COUNT (32), BEARER (5) and DIRECTION (1) being one. -/
abbrev resumeMacCalculation : Rule (RrcDeed [resumeMacKind]) where
  sources := [⟨"38.331", "5.3.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.deed = resumeCalculatesMac resumeMacInput resumeStoredKey resumeStoredAlgorithm (2 ^ 32 - 1) 31 1
  respected := upon (askedByUpper resumeRequest) (resumeCalculatesMac resumeMacInput resumeStoredKey resumeStoredAlgorithm (2 ^ 32 - 1) 31 1)
  broken := upon (askedByUpper resumeRequest) (resumeCalculatesMac resumeMacInput resumeStoredKey resumeStoredAlgorithm 0 0 0)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeMacCalculation.watch : Watch resumeMacCalculation where read := rrcDeeds [resumeMacKind]

/-! ## 5.3.13.3: context, keys, bearers -/

/-- Deed: the UE restores this from its stored UE Inactive AS context. -/
def resumeRestores (what : String) : Act := carriesOut ("restoration of " ++ what ++ " from the UE Inactive AS context")
def resumeKgnb := "KgNB, from the current KgNB or the NH with the nextHopChainingCount stored from the last RRCRelease, as 33.501 says"
def resumeIntegrity := asksLower "apply at once integrity protection with the configured algorithm and the new KRRCint and KUPint to all radio bearers but SRB0 and MRBs"
def resumeCiphering := asksLower "apply ciphering with the configured algorithm and the new KRRCenc and KUPenc to all radio bearers but SRB0 and MRBs"
def resumeSecuresOthers := asksLower "apply integrity protection or ciphering to SRB0 or to MRBs"
def resumeForSdtCase (needs : List Act) : SiCase := fun x => resumeSdtFulfilled x && needs.all x.is
/-- The bearers configured for SDT, some of which are a DRB with this function. -/
def resumeEhcDrb := configuredWith "Ethernet Header Compression on a DRB for SDT"
def resumeUdcDrb := configuredWith "UDC on a DRB for SDT"
def resumeRohcDrb := configuredWith "ROHC on a DRB for SDT"
def resumeRohcCell := configuredWith "sdt-DRB-ContinueROHC" "cell"
def resumeRohcRna := configuredWith "sdt-DRB-ContinueROHC" "rna"
def resumeSameCell := fact "in the PCell where it received the previous RRCRelease"
def resumeSameRna := fact "in a cell of the same RNA as the PCell where it received the previous RRCRelease"
def resumeRohcGoesOn {l : List Act} (x : RrcDeed l) : Bool := (x.is resumeRohcCell && x.is resumeSameCell) || (x.is resumeRohcRna && x.is resumeSameRna)
def resumePrepares : List (Act × SiCase) :=
  [(resumeRestores "the RRC configuration, the ROHC, EHC and UDC states, the QoS flow to DRB mapping rules, KgNB and KRRCint", siAlways),
   (resumeRestores "the whole masterCellGroup", fun _ => false), (resumeRestores "mrdc-SecondaryCellGroup", fun _ => false), (resumeRestores "pdcp-Config of a bearer not configured for SDT", fun _ => false),
   (derives resumeKgnb, siAlways), (derives kRrcEnc, siAlways), (derives kRrcInt, siAlways), (derives kUpInt, siAlways), (derives kUpEnc, siAlways),
   (resumeIntegrity, siAlways), (resumeCiphering, siAlways), (resumeSecuresOthers, fun _ => false), (reestablishing "PDCP entities for SRB1", siAlways), (resuming "SRB1", siAlways),
   (resumeRestores "the RLC-BearerConfig of masterCellGroup and the pdcp-Config of SRB1 and of each bearer configured for SDT", resumeForSdtCase []),
   (tellsLower "ethernetHeaderCompression not configured, for each DRB for SDT with Ethernet Header Compression", resumeForSdtCase [resumeEhcDrb]),
   (tellsLower "uplinkDataCompression not configured, for each DRB for SDT with UDC", resumeForSdtCase [resumeUdcDrb]),
   (tellsLower "drb-continueROHC configured, for each DRB for SDT with ROHC", fun x => resumeForSdtCase [resumeRohcDrb] x && resumeRohcGoesOn x),
   (tellsLower "drb-continueROHC not configured, for each DRB for SDT with ROHC", fun x => resumeForSdtCase [resumeRohcDrb] x && !resumeRohcGoesOn x),
   (reestablishing "PDCP entity of each bearer configured for SDT, without a PDCP status report", resumeForSdtCase []), (reestablishing "PDCP entity of a bearer configured for SDT, with a PDCP status report", fun _ => false),
   (resuming "all radio bearers configured for SDT", resumeForSdtCase []), (resuming "a radio bearer other than SRB1 that is not configured for SDT", fun _ => false)]

/-- Before the request, the UE restores from its UE Inactive AS context the RRC configuration, the header and data compression states, the mapping of QoS flows to DRBs, KgNB and KRRCint, but not masterCellGroup, mrdc-SecondaryCellGroup or pdcp-Config. It derives the new KgNB with the stored nextHopChainingCount, then KRRCenc, KRRCint, KUPint and KUPenc; has lower layers protect and cipher with them all bearers but SRB0 and MRBs; re-establishes PDCP for SRB1 and resumes SRB1.
    For SDT it also restores the RLC bearer configuration and pdcp-Config of SRB1 and of the bearers for SDT, tells lower layers for their DRBs that Ethernet header compression and UDC are not configured, and that drb-continueROHC is, if sdt-DRB-ContinueROHC is cell in the cell of the last RRCRelease or rna in the same RNA, and is not otherwise; re-establishes PDCP of these bearers without a status report; and resumes them. Without SDT it does none of this, and it resumes no other bearer at this point. -/
abbrev resumePreparesRequest : Rule (RrcDeed (resumePrepares.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeGoesOn x ∧ siInCases x resumePrepares
  demands x := x.done = siDue x resumePrepares
  respected := siAfterDeeds (upon (askedByUpper resumeRequest) (resuming "SRB1")) [resumeStart]
  broken := siAfterDeeds (upon (askedByUpper resumeRequest) (resuming "all radio bearers configured for SDT")) [resumeStart]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumePreparesRequest.watch : Watch resumePreparesRequest where read := rrcDeeds (resumePrepares.map (·.1))

def resumeAfterKeys : List Act := [derives kRrcInt, resumeIntegrity, resumeCiphering, resuming "SRB1"]
/-- The UE submits the request only after it has derived the new keys, has had lower layers apply them, and has resumed SRB1. -/
abbrev resumeSubmitsLast : Rule (RrcDeed resumeRequests) where
  sources := [⟨"38.331", "5.3.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeSends x ∧ resumeInitiated x
  demands x := resumeAfterKeys.all x.didEarlier
  respected := siWithValues (siAfterDeeds (upon (askedByUpper resumeRequest) (resumeExample "mo-Data")) (resumeStart :: resumeAfterKeys)) resumeExampleValues
  broken := siAfterDeeds (upon (askedByUpper resumeRequest) (submitsNamed rrcResumeRequest)) [resumeStart]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeSubmitsLast.watch : Watch resumeSubmitsLast where read := rrcDeeds resumeRequests

/-! ## 5.3.13.3: while the UE waits for the answer -/

def resumeWaiting {l : List Act} (x : RrcDeed l) : Bool := x.inState inactiveState && (x.runs t319 || x.is sdtOngoing)
/-- During the resumption, an (e)RedCap UE whose RedCap-specific initial downlink BWP is not associated with CD-SSB may go on with the measurements and the evaluation of cell re-selection. -/
abbrev resumeRedCapMayReselect : Rule (RrcDeed [setupKeepsReselecting]) where
  sources := [⟨"38.331", "5.3.13.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := resumeWaiting x ∧ x.is setupRedCapWithoutCdSsb ∧ x.deed = setupKeepsReselecting
  demands x := x.done = true
  respected := upon (meetsInRrc "measurement occasion") setupKeepsReselecting [inRrc inactiveState, timerRuns t319, setupRedCapWithoutCdSsb]
  broken := upon (meetsInRrc "measurement occasion") setupKeepsReselecting [inRrc inactiveState, timerRuns t319, setupRedCapWithoutCdSsb] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeRedCapMayReselect.watch : Watch resumeRedCapMayReselect where read := rrcDeeds [setupKeepsReselecting]

/-- During the resumption, any other UE goes on with them. -/
abbrev resumeKeepsMeasuring : Rule (RrcDeed [setupKeepsReselecting]) where
  sources := [⟨"38.331", "5.3.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeWaiting x ∧ x.isNot setupRedCapWithoutCdSsb ∧ x.deed = setupKeepsReselecting
  demands x := x.done = true
  respected := upon (meetsInRrc "measurement occasion") setupKeepsReselecting [inRrc inactiveState, timerRuns t319]
  broken := upon (meetsInRrc "measurement occasion") setupKeepsReselecting [inRrc inactiveState, timerRuns t319] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeKeepsMeasuring.watch : Watch resumeKeepsMeasuring where read := rrcDeeds [setupKeepsReselecting]

def resumeReselects := actsAs "5.3.13.6" "cell re-selection"
/-- When the conditions for cell re-selection are fulfilled during the resumption, the UE performs it as 5.3.13.6 says. -/
abbrev resumeReselectsWhenDue : Rule (RrcDeed [resumeReselects]) where
  sources := [⟨"38.331", "5.3.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeWaiting x ∧ x.is setupReselectionDue ∧ x.deed = resumeReselects
  demands x := x.done = true
  respected := upon (meetsInRrc "measurement occasion") resumeReselects [inRrc inactiveState, sdtOngoing, setupReselectionDue]
  broken := upon (meetsInRrc "measurement occasion") resumeReselects [inRrc inactiveState, sdtOngoing, setupReselectionDue] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeReselectsWhenDue.watch : Watch resumeReselectsWhenDue where read := rrcDeeds [resumeReselects]

/-! ## 5.3.13.5: failure -/

def resumeToIdle := goesToIdle "RRC Resume failure"
/-- What the UE does with the failure reports when T319 expires. The facts are those of the expiry of T300. -/
def resumeExpiryCases : List (Act × SiCase) :=
  [(establishmentAppends, fun x => siAll [establishmentMultipleCef, establishmentReportHeld, establishmentReportOurs, establishmentRoomInList] x && x.isNot establishmentSameCell),
   (establishmentCountReset, fun x => (x.is establishmentReportHeld && x.isNot establishmentReportOurs) || x.isNot establishmentSameCell),
   (establishmentClearsList, siAll [establishmentMultipleCef, establishmentListHeld, establishmentListForeign])] ++
  (establishmentReportSteps.take 3).map (fun d => (d, siAlways)) ++
  [(setsValue establishmentNetworkId establishmentPlmnId, siNone [establishmentSnpnMode]), (setsValue establishmentNetworkId establishmentSnpnId, siAll [establishmentSnpnMode])] ++
  establishmentIfAvailable.map (fun (d, needs) => (d, siAll needs)) ++ [(resumeToIdle, siAlways)]

/-- On the expiry of T319 a UE that supports multiple CEF reports appends VarConnEstFailReport to VarConnEstFailReportList if it is of the registered network and of another cell than the current one and maxCEFReport-r17 is not reached; and clears the list if it is of another network. The UE sets numberOfConnFail to 0 if the report is of another network or cell, and clears the rest of the report. It stores in it the network selected, as PLMN outside SNPN access mode and as SNPN in it; the identity, tracking area and SSB measurements of the failed cell; its random access information as 5.7.10.5 says; neighbour measurements, by decreasing rank within the limits of number, and location information, when available. It increments numberOfConnFail if it is below 8, and goes to RRC_IDLE with the release cause RRC Resume failure. Each step is left out where its condition fails. -/
abbrev resumeExpires : Rule (RrcDeed (resumeExpiryCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.13.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (expires t319) ∧ siInCases x resumeExpiryCases
  demands x := x.done = siDue x resumeExpiryCases
  respected := upon (expires t319) resumeToIdle
  broken := upon (expires t319) (setsValue establishmentNetworkId establishmentPlmnId) [establishmentSnpnMode]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeExpires.watch : Watch resumeExpires where read := rrcDeeds (resumeExpiryCases.map (·.1))

def resumeRlcFails := toldByLower "maximum number of retransmissions reached in the MCG RLC"
def resumeAccessFails := toldByLower "random access problem in the MCG MAC"
def resumeCgExpires := toldByLower "expiry of cg-SDT-TimeAlignmentTimer or configuredGrantTimer before the answer to the CG-SDT transmission with the CCCH message"
/-- The failures that end a resumption: an integrity check failure while T319 runs; during SDT, one of the indications of lower layers; the expiry of T319a. -/
def resumeSdtFails {l : List Act} (x : RrcDeed l) : Bool := !x.after (expires t319) && !(x.after (toldByLower integrityFailure) && x.runs t319) &&
  (x.after (expires t319a) || (x.is sdtOngoing && [resumeRlcFails, resumeAccessFails, resumeCgExpires, toldByLower integrityFailure].any x.after))
def resumeFails {l : List Act} (x : RrcDeed l) : Bool := (x.after (toldByLower integrityFailure) && x.runs t319) || resumeSdtFails x

/-- The UE goes to RRC_IDLE with the release cause RRC Resume failure on an integrity check failure while T319 runs; and, after it has taken SDT as no longer ongoing, when during SDT the MCG RLC reaches its maximum number of retransmissions, the MCG MAC has a random access problem, cg-SDT-TimeAlignmentTimer or configuredGrantTimer expires before the answer to the CG-SDT transmission with the CCCH message, or the integrity check fails, and when T319a expires. -/
abbrev resumeFailsToIdle : Rule (RrcDeed [resumeToIdle, sdtOver]) where
  sources := [⟨"38.331", "5.3.13.3"⟩, ⟨"38.331", "5.3.13.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := resumeFails x ∧ (x.deed = resumeToIdle ∨ (resumeSdtFails x ∧ x.deed = sdtOver))
  demands x := x.done = true
  respected := upon (expires t319a) resumeToIdle [sdtOngoing]
  broken := upon (expires t319a) resumeToIdle [sdtOngoing] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeFailsToIdle.watch : Watch resumeFailsToIdle where read := rrcDeeds [resumeToIdle, sdtOver]

def resumeTwoDaysOn := fact "48 hours or more after the last detected failure to resume"
/-- From 48 hours after the last detected failure to resume, the UE may release VarConnEstFailReport and VarConnEstFailReportList. -/
abbrev resumeMayDiscardOld : Rule (RrcDeed [establishmentDiscardsReports]) where
  sources := [⟨"38.331", "5.3.13.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is resumeTwoDaysOn ∧ x.deed = establishmentDiscardsReports
  demands x := x.done = true
  respected := upon (meetsInRrc "time passing") establishmentDiscardsReports [resumeTwoDaysOn]
  broken := upon (meetsInRrc "time passing") establishmentDiscardsReports [resumeTwoDaysOn] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeMayDiscardOld.watch : Watch resumeMayDiscardOld where read := rrcDeeds [establishmentDiscardsReports]

/-- When its resumption fails, an L2 U2N Relay UE does one of two things, not both: it has upper layers trigger the release of the PC5 unicast links with its remote or child UEs, or it sends them NotificationMessageSidelink as 5.8.9.10 says. -/
abbrev resumeRelayTells : Rule (RrcDeed [actsAs "5.8.9.10"]) where
  sources := [⟨"38.331", "5.3.13.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.after (expires t319) ∨ resumeFails x) ∧ (x.is relayUe ∨ x.is intermediateRelay)
  demands x := x.done = !x.didEarlier rejectPc5Indication
  respected := siAfterDeeds (upon (expires t319) (actsAs "5.8.9.10") [relayUe] (done := false)) [rejectPc5Indication]
  broken := upon (expires t319) (actsAs "5.8.9.10") [relayUe] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeRelayTells.watch : Watch resumeRelayTells where read := rrcDeeds [actsAs "5.8.9.10"]

end FiveG.NrRrc
