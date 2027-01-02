import FiveG.NrRrc.ReconfFull

/-! The configuration of BAP and of the IP addresses of an IAB node, and the activation and deactivation of the SCG (38.331 5.3.5.12, 5.3.5.12a, 5.3.5.13a, 5.3.5.13b, 5.3.5.13b1).

An entry of iab-IP-AddressToAddModList is named by its iab-IP-AddressIndex; its parts are fields named after it: `("iPv4-Address of 3", "a")`, `("iab-IP-Usage of 3", "f1-C")`, `("iab-donor-DU-BAP-Address of 3", "d")`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## BAP -/

def bapSetup : SiCase := resumeSetTo "bap-Config" setupValue
def bapOther {l : List Act} (x : RrcDeed l) : Act := mrdcBapOf (if rcfGroup x == "SCG" then "MCG" else "SCG")
/-- The fields of bap-Config, each with what the BAP entity is then configured to do; such a deed names the value of the field. -/
def bapParts : List (String × Act) :=
  [("bap-Address", carriesOut "configuration of the BAP entity to use this BAP address as the one of the node"), ("defaultUL-BAP-RoutingID", carriesOut "configuration of the BAP entity to apply this default UL BAP routing ID"),
   ("defaultUL-BH-RLC-Channel", carriesOut "configuration of the BAP entity to apply this default UL BH RLC channel"), ("flowControlFeedbackType", carriesOut "configuration of the BAP entity to apply this flow control feedback")]
def bapCases : List (Act × SiCase) :=
  [(establishing "BAP entity as in 38.340", fun x => bapSetup x && x.isNot mrdcBapEntity), (releasing "the concerned bap-Config", resumeSetTo "bap-Config" releaseValue),
   (releasing "BAP entity as in 38.340", fun x => resumeSetTo "bap-Config" releaseValue x && x.isNot (bapOther x))] ++ bapParts.map fun (f, d) => (d, fun x => bapSetup x && x.message.says f (reconfItem x))
/-- With bap-Config set to setup, the IAB-MT establishes a BAP entity as 38.340 says if it has none, and configures this entity by each field that is there, with its value: bap-Address, the BAP address of the node; defaultUL-BAP-RoutingID; defaultUL-BH-RLC-Channel; flowControlFeedbackType. With bap-Config set to release, it releases the bap-Config of the cell group that the message configures and, unless the other cell group has one, the BAP entity. Each of these only in its case; what an MR-DC release does in the same turn is left aside. -/
abbrev bapConfigures : Rule (RrcDeed (bapCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ x.is iabMt ∧ (!siDue x bapCases && x.didEarlier (actsAs "5.3.5.10")) = false ∧ rcfJudged x bapCases []
  demands x := x.done = siDue x bapCases
  respected := reconfAt [("bap-Config", setupValue), ("bap-Address", "7")] (reconfOn (carriesOut "configuration of the BAP entity to use this BAP address as the one of the node") "7") [iabMt]
  broken := reconfAt [("bap-Config", releaseValue)] (releasing "BAP entity as in 38.340") [iabMt, mrdcBapOf "SCG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bapConfigures.watch : Watch bapConfigures where read := rrcDeeds (bapCases.map (·.1))

/-! ## IP addresses of the IAB node -/

def iabAdds := "iab-IP-AddressToAddModList"
/-- Kind for `reconfHas`: an IP address configuration, by its iab-IP-AddressIndex. -/
def iabAddress := "IAB-IP-AddressConfiguration"
def iabOwnCases : List (Act × SiCase) :=
  [(releasing iabAddress, fun x => (x.message.all "iab-IP-AddressToReleaseList").contains (reconfItem x)),
   (carriesOut "modification of the IP address configuration by its IAB-IP-AddressConfiguration", fun x => (x.message.all iabAdds).contains (reconfItem x) && reconfOwns x iabAddress)]
/-- The IAB-MT releases the IP address configuration of each iab-IP-AddressIndex of iab-IP-AddressToReleaseList, and of no other one; it modifies by the message the configuration of each index of iab-IP-AddressToAddModList that it already has, and no other one. -/
abbrev iabReleasesAndModifies : Rule (RrcDeed (iabOwnCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.12a.1.1"⟩, ⟨"38.331", "5.3.5.12a.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ x.is iabMt ∧ (!siDue x iabOwnCases && x.didEarlier (actsAs "5.3.5.10")) = false ∧ rcfJudged x iabOwnCases []
  demands x := x.done = siDue x iabOwnCases
  respected := reconfAt [("iab-IP-AddressConfigurationList", present), (iabAdds, "3")] (reconfOn (carriesOut "modification of the IP address configuration by its IAB-IP-AddressConfiguration") "3") [iabMt, reconfHas iabAddress "3"]
  broken := reconfAt [("iab-IP-AddressConfigurationList", present), ("iab-IP-AddressToReleaseList", "3")] (reconfOn (releasing iabAddress) "3") [iabMt, reconfHas iabAddress "3"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabReleasesAndModifies.watch : Watch iabReleasesAndModifies where read := rrcDeeds (iabOwnCases.map (·.1))

/-- The kinds of address, the first that an entry has being the one that counts; the traffic that each iab-IP-Usage is for. -/
def iabKinds : List String := ["iPv4-Address", "iPv6-Address", "iPv6-Prefix"]
def iabTraffic (usage : Option String) : String := ((usage.bind fun u => [("f1-C", "F1-C traffic"), ("f1-U", "F1-U traffic"), ("non-F1", "non-F1 traffic")].lookup u)).getD "all traffic"
/-- What the UE adds or stores for this entry of the message: the address, and when it stores it the traffic and the BAP address of the IAB-donor-DU. -/
def iabEntry (m : RrcMessage) (id : String) (stored : Bool) : RrcMessage :=
  let k := (iabKinds.find? fun k => m.has (resumeEntryOf k id)).getD ""
  { name := id, fields := (k, (m.get (resumeEntryOf k id)).getD "") :: if stored then [("traffic", iabTraffic (m.get (resumeEntryOf "iab-IP-Usage" id))), ("iab-donor-DU-BAP-Address", (m.get (resumeEntryOf "iab-donor-DU-BAP-Address" id)).getD "")] else [] }
def iabAdding := "addition of the IP address of an entry"
def iabStoring := "storing of the IP address of an entry, for its traffic, with the BAP address of the IAB-donor-DU"
/-- For each iab-IP-AddressIndex of iab-IP-AddressToAddModList that it does not have yet, the IAB-MT adds the IP address of the entry, and stores it, IPv4 address, IPv6 address or IPv6 prefix, together with the BAP address of the IAB-donor-DU of the entry, for the traffic that iab-IP-Usage says: F1-C, F1-U or non-F1, or all traffic when the field is absent. It adds and stores nothing else, neither another address or usage, nor one for an index that it has or that the list does not have. -/
abbrev iabAddsAddresses : Rule (RrcDeed [rcfKind iabAdding, rcfKind iabStoring]) where
  sources := [⟨"38.331", "5.3.5.12a.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ x.is iabMt
  demands x := x.done = ((x.message.all iabAdds).contains (rcfEntry x).name && x.isNot (reconfHas iabAddress (rcfEntry x).name) && rcfEntry x == iabEntry x.message (rcfEntry x).name (x.deed.name == iabStoring))
  respected := reconfAt [("iab-IP-AddressConfigurationList", present), (iabAdds, "3"), ("iPv6-Prefix of 3", "p"), ("iab-IP-Usage of 3", "f1-U"), ("iab-donor-DU-BAP-Address of 3", "d")] (rcfAct iabStoring "3" [("iPv6-Prefix", "p"), ("traffic", "F1-U traffic"), ("iab-donor-DU-BAP-Address", "d")]) [iabMt]
  broken := reconfAt [("iab-IP-AddressConfigurationList", present), (iabAdds, "3"), ("iPv4-Address of 3", "a"), ("iab-donor-DU-BAP-Address of 3", "d")] (rcfAct iabStoring "3" [("iPv4-Address", "a"), ("traffic", "F1-C traffic"), ("iab-donor-DU-BAP-Address", "d")]) [iabMt]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabAddsAddresses.watch : Watch iabAddsAddresses where read := rrcDeeds [rcfKind iabAdding, rcfKind iabStoring]

/-! ## Activation and deactivation of the SCG

`reconfScgDeactivated` says that the SCG was deactivated before the message. -/

/-- Facts: the UE has an SCG once the message is applied; it had stopped radio link monitoring on the SCG, or beam failure detection on the PSCell. -/
def scgAfter := fact "with an SCG configured once the message is applied"
def scgNoRlm := fact "with radio link monitoring on the SCG stopped"
def scgNoBfd := fact "with beam failure detection on the PSCell stopped"
def scgByMessage : SiCase := fun x => x.didEarlier (actsAs "5.3.5.13a")
def scgWithoutSn : SiCase := fun x => x.didEarlier (actsAs "5.3.5.13b1")
/-- The SCG goes from deactivated to activated. -/
def scgWakes : SiCase := fun x => x.is reconfScgDeactivated && ((scgByMessage x && x.is scgAfter) || scgWithoutSn x)
def scgWakeCases : List (Act × SiCase) :=
  [(considering "the SCG" "activated", siAlways), (FiveG.Nas.tellsLower "the SCG is activated", siAlways), (resuming "radio link monitoring on the SCG", siAll [scgNoRlm]), (FiveG.Nas.tellsLower "resume beam failure detection on the PSCell", siAll [scgNoBfd]),
   (initiates "Random Access on the PSCell, for an activation of the SCG without SN message", fun x => scgWithoutSn x && (x.isNot reconfBfdAndRlm || x.is reconfNeedsAccess))].map fun (d, c) => (d, fun x => scgWakes x && c x)
/-- When the UE performs the SCG activation, or the one without SN message, and the SCG was deactivated before the message, it takes the SCG as activated, tells lower layers so, resumes radio link monitoring on the SCG and tells lower layers to resume beam failure detection on the PSCell, each if it had been stopped. For the first of the two, it does so only if it still has an SCG once the message is applied.
    In the activation without SN message, and not in the other, it then initiates the Random Access on the PSCell, if bfd-and-RLM was not configured to true before the message or if lower layers say that a Random Access is needed. Of an SCG that was not deactivated it does none of this. -/
abbrev scgActivates : Rule (RrcDeed (scgWakeCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13a"⟩, ⟨"38.331", "5.3.5.13b1 SCG activation without SN message"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (scgByMessage (x.retag []) = true ∨ scgWithoutSn (x.retag []) = true) ∧ siInCases x scgWakeCases
  demands x := x.done = siDue x scgWakeCases
  respected := reconfAt [] (initiates "Random Access on the PSCell, for an activation of the SCG without SN message") [generalNrScg, reconfScgDeactivated] (earlier := [actsAs "5.3.5.13b1"])
  broken := reconfAt [] (considering "the SCG" "activated") [generalNrScg] (earlier := [actsAs "5.3.5.13a"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgActivates.watch : Watch scgActivates where read := rrcDeeds (scgWakeCases.map (·.1))

def scgSleeps : SiCase := fun x => x.didEarlier (actsAs "5.3.5.13b")
/-- bfd-and-RLM is configured to true: by this message, or as before when it does not change it. -/
def scgWatched : SiCase := fun x => if x.message.has "bfd-and-RLM" then x.message.says "bfd-and-RLM" "true" else x.is reconfBfdAndRlm && !x.message.says "deactivatedSCG-Config" releaseValue
/-- Fact: the message that contains this one has a RadioBearerConfig that releases SRB3. -/
def scgSrb3GoesOutside := fact "told by a RadioBearerConfig of the message containing the RRCReconfiguration to release SRB3"
/-- SRB3 stays, and the UE was in RRC_CONNECTED with an activated SCG. -/
def scgSrb3Stays : SiCase := fun x => x.is inConnected && x.isNot reconfScgDeactivated && x.is (established "SRB3") && !x.message.says reconfSrbRelease "3" && x.isNot scgSrb3GoesOutside
def scgSleepCases : List (Act × SiCase) :=
  [(considering "the SCG" "deactivated", siAlways), (FiveG.Nas.tellsLower "the SCG is deactivated", siAlways), (carriesOut "radio link monitoring on the SCG", scgWatched), (FiveG.Nas.tellsLower "perform beam failure detection on the PSCell", scgWatched),
   (carriesOut "stop of radio link monitoring on the SCG", fun x => !scgWatched x), (FiveG.Nas.tellsLower "stop beam failure detection on the PSCell", fun x => !scgWatched x),
   (carriesOut "reset of the counters N310 and N311 of the deactivated SCG", fun x => !scgWatched x), (stops t310, fun x => !scgWatched x && reconfScgTimer t310 x), (stops t312, fun x => !scgWatched x && reconfScgTimer t312 x),
   (carriesOut "trigger of SDU discard in the PDCP entity of SRB3, as 38.323, for the SCG deactivation", scgSrb3Stays), (reestablishing "RLC entity of SRB3, as 38.322, for the SCG deactivation", scgSrb3Stays)]
/-- A reconfiguration with sync, or another cell group, may have its own reason to stop these timers. -/
def scgStopsElsewhere {l : List Act} (x : RrcDeed l) : Bool := [stops t310, stops t312].contains (FiveG.NrIdle.kind x.deed) && (x.message.has generalWithSync || reconfItem x != "SCG")
/-- When the UE performs the SCG deactivation, it takes the SCG as deactivated and tells lower layers so. If bfd-and-RLM is configured to true, it performs radio link monitoring on the SCG and tells lower layers to perform beam failure detection on the PSCell; if not, it stops the first, tells lower layers to stop the second, stops T310 and T312 of the SCG if they run, and resets the counters N310 and N311.
    If it was in RRC_CONNECTED with an activated SCG before the message, had SRB3, and no RadioBearerConfig of the message releases SRB3, it triggers the PDCP entity of SRB3 to discard SDUs and re-establishes its RLC entity. Each of these only in its case. -/
abbrev scgDeactivates : Rule (RrcDeed (scgSleepCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13b"⟩]
  strength := .must
  actors := ["UE"]
  applies x := scgSleeps (x.retag []) = true ∧ siInCases x scgSleepCases ∧ (siDue x scgSleepCases = true ∨ scgStopsElsewhere x = false)
  demands x := x.done = siDue x scgSleepCases
  respected := reconfAt [("scg-State", "deactivated")] (reconfOn (stops t310) "SCG") [generalNrScg, reconfOn (timerRuns t310) "SCG"] (earlier := [actsAs "5.3.5.13b"])
  broken := reconfAt [("scg-State", "deactivated")] (reestablishing "RLC entity of SRB3, as 38.322, for the SCG deactivation") [generalNrScg, inConnected, established "SRB3", reconfScgDeactivated] (earlier := [actsAs "5.3.5.13b"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scgDeactivates.watch : Watch scgDeactivates where read := rrcDeeds (scgSleepCases.map (·.1))

/-! ## The subjects -/

/-- An IAB-MT gets a BAP configuration and three entries of IP addresses, of which one is known; another loses its BAP configuration. -/
def bapConfigScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("bap-Config", setupValue), ("bap-Address", "7"), (iabAdds, "1"), (iabAdds, "2"), ("iPv4-Address of 2", "a"), ("iab-IP-Usage of 2", "f1-C"), ("iab-donor-DU-BAP-Address of 2", "d"), ("iab-IP-AddressToReleaseList", "4")])) [asSecurityOn, iabMt, reconfHas iabAddress "1", reconfHas iabAddress "4"]
     [bapCases, iabOwnCases] ["7", "1", "2", "4"] ++ [(.deed, rcfAct iabAdding "2" [("iPv4-Address", "a")]), (.deed, rcfAct iabStoring "2" [("iPv4-Address", "a"), ("traffic", "F1-C traffic"), ("iab-donor-DU-BAP-Address", "d")])],
   reconfTurn (receivesRrc (reconfMsg [("bap-Config", releaseValue)])) [asSecurityOn, iabMt, mrdcBapEntity] [bapCases]]
def bapConfigSubject : Subject where
  title := "BAP and IP addresses of an IAB node"
  members := [⟨bapConfigures.watch⟩, ⟨iabReleasesAndModifies.watch⟩, ⟨iabAddsAddresses.watch⟩]
  scenario := bapConfigScenario
  together := Or.inr (by decide +kernel)

/-- A deactivated SCG is activated without SN message, then deactivated again with SRB3; another UE activates its SCG by a message of the SN. -/
def scgStateScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [])) [asSecurityOn, generalNrScg, reconfScgDeactivated, scgNoRlm, scgNoBfd] [scgWakeCases] [] [] [actsAs "5.3.5.13b1"],
   reconfTurn (receivesRrc (reconfMsg [("scg-State", "deactivated")])) [asSecurityOn, generalNrScg, inConnected, established "SRB3", reconfOn (timerRuns t312) "SCG"] [scgSleepCases] ["SCG"] [] [actsAs "5.3.5.13b"],
   reconfTurn (receivesRrc (reconfMsg [("secondaryCellGroup", present)]) reconfScgOnSrb1) [asSecurityOn, generalNrScg, reconfScgDeactivated, scgAfter, scgNoBfd] [scgWakeCases] [] [] [actsAs "5.3.5.13a"]]
def scgStateSubject : Subject where
  title := "Activation and deactivation of the SCG"
  members := [⟨scgActivates.watch⟩, ⟨scgDeactivates.watch⟩]
  scenario := scgStateScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
