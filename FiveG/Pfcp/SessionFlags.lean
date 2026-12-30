import FiveG.Pfcp.NodeElements

/-! The flags that the tables of the session related messages ask to set (29.244 7.5), stated once over the table `sessionFlags`, as `NodeElements.lean` does for the elements. A flag that another rule already covers is not in it: DETEID, SNDEM, TLMIP, PLLSSM, JMBSSM, IQFISN, the markings of the QER Indications, RADI, ISTM, MNOP, SSPOC, ASPOC, RCSR, DUPL, NN19DT, JMTI, N19DTR, PSDBU, PPPCP, PURU and AURI. -/
namespace FiveG.Pfcp

/-- One flag of a table. `container`: the table; `type`, `octet`, `bit`: the element and the place of the flag in its content. `need`: `.conditional` when the sender sets it if `when` is met, `.optional` when it may. `on`: the reference points for which the table has an X for this flag. `only`: the condition without which it is not set.
From: 29.244 7.5.1 -/
structure FlagRow where
  name : String
  container : Container
  type : Nat
  octet : Nat := 1
  bit : Nat
  need : Need := .conditional
  on : List Interface
  when : List (List Condition) := []
  only : List (List Condition) := []
deriving DecidableEq

def hrSboMode : String := "a V-SMF that supports HR-SBO sends to a V-UPF that is a local PSA of a PDU session in HR-SBO mode"
def dropAsked : String := "the CP function asks the UP function to drop the packets buffered for the session"
def pauseAsked : String := "the CP function has the UP function stop the measurement of the URRs with ASPOC"
def resumeAsked : String := "the CP function has the UP function resume the measurement of the URRs with ASPOC"
def mappedAddressAsked : String := "a V-SMF asks the UP function to assign the mapped N6 IP address"

/-- The flags of the tables. -/
def sessionFlags : List FlagRow := [
  -- 7.5.2.1: PFCPSEReq-Flags (8.2.136) and MBSN4mbReq-Flags
  { name := "RESTI", container := .message .sessionEstablishmentRequest, type := 186, bit := 1, on := [.sxa, .sxb, .n4],
    when := [[.holds "the CP function re-establishes an existing session whose F-TEIDs or UE IP addresses the UP function allocates"]],
    only := [[.holds "the CP function re-establishes an existing session whose F-TEIDs or UE IP addresses the UP function allocates"]] },
  { name := "HRSBOM", container := .message .sessionEstablishmentRequest, type := 186, bit := 3, on := [.n4],
    when := [[.holds hrSboMode]], only := [[.holds hrSboMode]] },
  { name := "EPRI", container := .message .sessionEstablishmentRequest, type := 186, bit := 4, on := [.sxb, .n4],
    when := [[.holds "both functions support SSET or MPAS and the session is to stay out of the restoration after a failure of the SMF"]],
    only := [[.holds "both functions support SSET or MPAS and the session is to stay out of the restoration after a failure of the SMF"]] },
  { name := "MBS RESTI", container := .group 300, type := 307, bit := 3, on := [.n4mb],
    when := [[.holds "the MB-SMF re-establishes an existing session"]], only := [[.holds "the MB-SMF re-establishes an existing session"]] },
  -- 7.5.4.1: PFCPSMReq-Flags (8.2.31)
  { name := "DROBU", container := .message .sessionModificationRequest, type := 49, bit := 1, on := [.sxa, .n4],
    when := [[.holds dropAsked]], only := [[.holds dropAsked]] },
  { name := "QAURR", container := .message .sessionModificationRequest, type := 49, bit := 3, on := allInterfaces,
    when := [[.holds "the CP function asks for immediate usage reports of all the URRs of the session"]], only := [[.holds "the CP function asks for immediate usage reports of all the URRs of the session"]] },
  { name := "HRSBOM", container := .message .sessionModificationRequest, type := 49, bit := 7, on := [.n4],
    when := [[.holds hrSboMode]], only := [[.holds hrSboMode]] },
  -- 7.5.9.1: PFCPSRRsp-Flags (8.2.32)
  { name := "DROBU", container := .message .sessionReportResponse, type := 50, bit := 1, on := [.sxa, .n4],
    when := [[.holds dropAsked]], only := [[.holds dropAsked]] },
  -- 7.5.2.3: Header Handling Reporting Indication (8.2.232)
  { name := "OTRI", container := .group 362, type := 380, bit := 1, on := [.n4],
    when := [[.holds "the SMF asks the UPF to report the applied action only at its first occurrence in a data flow"]], only := [[.holds "the SMF asks the UPF to report the applied action only at its first occurrence in a data flow"]] },
  -- 7.5.2.8, 7.5.4.16: Steering Mode Indicator (8.2.181)
  { name := "ALBI", container := .group 165, type := 289, bit := 1, on := [.n4],
    when := [[.holds "the SMF lets the UPF balance the load by itself in the load-balancing steering mode"]], only := [[.holds "the SMF lets the UPF balance the load by itself in the load-balancing steering mode"]] },
  { name := "UEAI", container := .group 165, type := 289, bit := 2, on := [.n4],
    when := [[.holds "the SMF allows load balancing assisted by the UE in the load-balancing steering mode"]], only := [[.holds "the SMF allows load balancing assisted by the UE in the load-balancing steering mode"]] },
  { name := "ALBI", container := .group 169, type := 289, bit := 1, on := [.n4],
    when := [[.holds "the SMF lets the UPF balance the load by itself in the load-balancing steering mode"]], only := [[.holds "the SMF lets the UPF balance the load by itself in the load-balancing steering mode"]] },
  { name := "UEAI", container := .group 169, type := 289, bit := 2, on := [.n4],
    when := [[.holds "the SMF allows load balancing assisted by the UE in the load-balancing steering mode"]], only := [[.holds "the SMF allows load balancing assisted by the UE in the load-balancing steering mode"]] },
  -- 7.5.2.9: Measurement Indication (8.2.211) and Traffic Parameter Measurement Indication (8.2.202)
  { name := "DQFI", container := .group 242, type := 337, bit := 1, on := [.n4],
    when := [[.holds "the QoS flow to monitor is the one of the default QoS rule"]], only := [[.holds "the QoS flow to monitor is the one of the default QoS rule"]] },
  { name := "ULPMI", container := .group 323, type := 328, bit := 1, on := [.n4],
    when := [[.holds "the SMF asks the UPF to measure the UL periodicity, not having it from the PCF"]], only := [[.holds "the SMF asks the UPF to measure the UL periodicity, not having it from the PCF"]] },
  { name := "DLPMI", container := .group 323, type := 328, bit := 2, on := [.n4],
    when := [[.holds "the SMF asks the UPF to measure the DL periodicity, not having it from the PCF"]], only := [[.holds "the SMF asks the UPF to measure the DL periodicity, not having it from the PCF"]] },
  { name := "N6JMI", container := .group 323, type := 328, bit := 3, on := [.n4],
    when := [[.holds "the SMF asks the UPF to measure the N6 jitter"]], only := [[.holds "the SMF asks the UPF to measure the N6 jitter"]] },
  -- 7.5.2.4, 7.5.4.4: Measurement Information (8.2.68)
  { name := "MBQE", container := .group 6, type := 100, bit := 1, on := [.sxb, .sxc, .n4],
    when := [[.holds "the usage is to be measured before any QoS enforcement"]], only := [[.holds "the usage is to be measured before any QoS enforcement"]] },
  { name := "INAM", container := .group 6, type := 100, bit := 2, on := [.sxb, .n4],
    when := [[.holds "the measurement of the URR is to be paused"]], only := [[.holds "the measurement of the URR is to be paused"]] },
  { name := "CIAM", container := .group 6, type := 100, bit := 8, on := [.sxb, .n4],
    when := [[.holds "the CP function asks the UP function to stop or resume by INAM the measurement of a URR with ASPOC"]], only := [[.holds "the CP function asks the UP function to stop or resume by INAM the measurement of a URR with ASPOC"]] },
  { name := "MBQE", container := .group 13, type := 100, bit := 1, on := [.sxb, .sxc, .n4],
    when := [[.holds "the usage is to be measured before any QoS enforcement"]], only := [[.holds "the usage is to be measured before any QoS enforcement"]] },
  { name := "INAM", container := .group 13, type := 100, bit := 2, on := [.sxb, .n4],
    when := [[.holds "the measurement of the URR is to be paused"]], only := [[.holds "the measurement of the URR is to be paused"]] },
  { name := "CIAM", container := .group 13, type := 100, bit := 8, on := [.sxb, .n4],
    when := [[.holds "the CP function asks the UP function to stop or resume by INAM the measurement of a URR with ASPOC"]], only := [[.holds "the CP function asks the UP function to stop or resume by INAM the measurement of a URR with ASPOC"]] },
  -- 7.5.2.1 and 7.5.4.1, for the Pause of Charging: PFCPSEReq-Flags and PFCPSMReq-Flags
  { name := "SUMPC", container := .message .sessionEstablishmentRequest, type := 186, bit := 2, on := [.sxb, .n4],
    when := [[.holds pauseAsked]], only := [[.holds pauseAsked]] },
  { name := "SUMPC", container := .message .sessionModificationRequest, type := 49, bit := 4, on := [.sxb, .n4],
    when := [[.holds pauseAsked]], only := [[.holds pauseAsked]] },
  { name := "RUMUC", container := .message .sessionModificationRequest, type := 49, bit := 5, on := [.sxb, .n4],
    when := [[.holds resumeAsked]], only := [[.holds resumeAsked]] },
  -- 7.5.2.2 and 7.5.2.7: Mapped N6 IP Address (8.2.242)
  { name := "CHV4", container := .group 2, type := 350, bit := 1, on := [.n4],
    when := [[.alongside 350], [.upAnnounces .mappedAddresses], [.holds mappedAddressAsked]], only := [[.holds mappedAddressAsked]] },
  { name := "CHV4", container := .group 127, type := 350, bit := 1, on := [.n4],
    when := [[.alongside 350], [.upAnnounces .mappedAddresses], [.holds mappedAddressAsked]], only := [[.holds mappedAddressAsked]] }]

/-- One flag of the table, held against a message or a grouped element that a node sends. `place`: which flag of `sessionFlags`. `set`: the flag is 1; an element that is not there has it at 0.
From: 29.244 7.5.1 -/
structure FlagUse where
  place : Nat
  interfaces : List Interface := [.n4]
  set : Bool := false
  truths : List (Condition × Bool) := []
deriving DecidableEq

def FlagUse.flag (x : FlagUse) : Option FlagRow := sessionFlags[x.place]?
def FlagUse.applicable (x : FlagUse) (f : FlagRow) : Bool := x.interfaces.any f.on.contains
def FlagUse.meets (x : FlagUse) (c : List (List Condition)) : Option Bool := allOf (c.map fun l => anyOf (l.map fun k => (x.truths.find? (·.1 = k)).map (·.2)))

/-- Each flag of the table, for each message sent. -/
def sentFlags (s : PfcpStep) : List FlagUse := match s.happens with
  | .passes m _ =>
    let now := m.message.all
    (containersOf m.message).flatMap fun (c, l) => (sessionFlags.zipIdx.filter fun (f, _) => f.container == c).map fun (f, i) =>
      { place := i, interfaces := s.before.interfaces m.source m.target, set := ((l.first f.type).map (bitOf · f.octet f.bit)).getD false
        truths := (f.when.flatten ++ f.only.flatten).filterMap fun k => (truthOf s.before m now l k).map (k, ·) }
  | _ => []

/-- The sender sets a flag when the table asks it to. -/
abbrev flagsSetWhenDue : Rule FlagUse where
  sources := [⟨"29.244", "7.5.2.1"⟩, ⟨"29.244", "7.5.2.2"⟩, ⟨"29.244", "7.5.2.3"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.2.7"⟩, ⟨"29.244", "7.5.2.8"⟩, ⟨"29.244", "7.5.2.9"⟩, ⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.4.4"⟩, ⟨"29.244", "7.5.4.16"⟩, ⟨"29.244", "7.5.9.1"⟩]
  strength := .must
  actors := ["CP function", "SMF", "MB-SMF", "V-SMF"]
  applies x := ∃ f ∈ x.flag, f.need = .conditional ∧ x.applicable f = true ∧ x.meets f.when = some true
  demands x := x.set = true
  respected := { place := 4, interfaces := [.n4], set := true, truths := [(.holds dropAsked, true)] }
  broken := { place := 4, interfaces := [.n4], set := false, truths := [(.holds dropAsked, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsSetWhenDue.watch : Watch flagsSetWhenDue where read := observe sentFlags

/-- A flag is not set outside the occasion that the table gives it. -/
abbrev noFlagOutsideItsCondition : Rule FlagUse where
  sources := [⟨"29.244", "7.5.2.1"⟩, ⟨"29.244", "7.5.2.2"⟩, ⟨"29.244", "7.5.2.3"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.2.7"⟩, ⟨"29.244", "7.5.2.8"⟩, ⟨"29.244", "7.5.2.9"⟩, ⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.4.4"⟩, ⟨"29.244", "7.5.4.16"⟩, ⟨"29.244", "7.5.9.1"⟩]
  strength := .must
  actors := ["CP function", "SMF", "MB-SMF", "V-SMF"]
  applies x := ∃ f ∈ x.flag, f.only ≠ [] ∧ x.set = true ∧ (x.meets f.only).isSome = true
  demands x := ∃ f ∈ x.flag, x.meets f.only = some true
  respected := { place := 4, interfaces := [.n4], set := true, truths := [(.holds dropAsked, true)] }
  broken := { place := 4, interfaces := [.n4], set := true, truths := [(.holds dropAsked, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFlagOutsideItsCondition.watch : Watch noFlagOutsideItsCondition where read := observe sentFlags

/-- A flag is not set over a reference point for which the table has no X for it. -/
abbrev noFlagWhereNotApplicable : Rule FlagUse where
  sources := [⟨"29.244", "7.5.2.1"⟩, ⟨"29.244", "7.5.2.2"⟩, ⟨"29.244", "7.5.2.4"⟩, ⟨"29.244", "7.5.2.7"⟩, ⟨"29.244", "7.5.4.1"⟩, ⟨"29.244", "7.5.4.4"⟩]
  strength := .must
  actors := ["CP function", "SMF", "MB-SMF", "V-SMF"]
  applies x := x.interfaces ≠ [] ∧ x.set = true ∧ x.flag.isSome = true
  demands x := ∃ f ∈ x.flag, x.applicable f = true
  respected := { place := 4, interfaces := [.n4], set := true, truths := [(.holds dropAsked, true)] }
  broken := { place := 4, interfaces := [.sxb], set := true, truths := [(.holds dropAsked, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFlagWhereNotApplicable.watch : Watch noFlagWhereNotApplicable where read := observe sentFlags

end FiveG.Pfcp
