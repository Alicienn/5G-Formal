import FiveG.NetworkSelection.Candidates

/-! The definitions of 23.122 that say how a phone, or the network, has to take something (23.122 1.2, 4.4.3.0). -/
namespace FiveG.NetworkSelection
open FiveG.NrRlc (Octets)
open FiveG.Nas FiveG.NrIdle

/-- If the EHPLMN list is present and not empty, its PLMNs replace the HPLMN derived from the IMSI: they are the home PLMNs, and the HPLMN is one only if it is in the list. If it is not present or is empty, the HPLMN is the only one. Any other PLMN is a visited PLMN. -/
abbrev homeOrVisited : Rule Standing where
  sources := [⟨"23.122", "1.2"⟩, ⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := [homeStanding, visitedStanding].contains x.standing = true
  demands x := x.taken = (x.view.sim.homes.contains x.combination.network == (x.standing == homeStanding))
  respected := { view := { sim := { hplmn := homeNet, ehplmns := some [netA] } }, standing := homeStanding, combination := ⟨netA, .ngran⟩, taken := true }
  broken := { view := { sim := { hplmn := homeNet, ehplmns := some [netA] } }, standing := homeStanding, combination := ⟨homeNet, .ngran⟩, taken := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeOrVisited.watch : Watch homeOrVisited where read := standingsSeen

/-- A PLMN is allowable if it is not in the "forbidden PLMNs" of the phone and, for a phone in MS operation mode C or one that supports neither A/Gb nor Iu mode, not in the "forbidden PLMNs for GPRS service" either. -/
abbrev allowablePlmns : Rule Standing where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.standing = allowableStanding
  demands x := x.taken = x.view.allowablePlmn x.combination.network
  respected := { view := { sim := exampleSim, me := { listed := [(forbiddenForGprs, netA)] }, facts := [supportsAGbOrIu] }, standing := allowableStanding, combination := ⟨netA, .gsm⟩, taken := true }
  broken := { view := { sim := exampleSim, me := { listed := [(forbiddenForGprs, netA)] }, facts := [supportsAGbOrIu] }, standing := allowableStanding, combination := ⟨netA, .gsm⟩, taken := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowablePlmns.watch : Watch allowablePlmns where read := standingsSeen

/-- A PLMN/access technology combination is allowable if the PLMN is allowable; for a phone in MS operation mode A or B and an access technology that only supports GPRS services, such as E-UTRAN and NG-RAN, terrestrial or by satellite, the PLMN must also not be in the "forbidden PLMNs for GPRS service". -/
abbrev allowableCombinations : Rule Standing where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.standing = allowableCombination
  demands x := x.taken = x.view.allowable x.combination
  respected := { view := { sim := exampleSim, me := { listed := [(forbiddenForGprs, netA)] }, facts := [supportsAGbOrIu] }, standing := allowableCombination, combination := ⟨netA, .eutran⟩, taken := false }
  broken := { view := { sim := exampleSim, me := { listed := [(forbiddenForGprs, netA)] }, facts := [supportsAGbOrIu] }, standing := allowableCombination, combination := ⟨netA, .eutran⟩, taken := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowableCombinations.watch : Watch allowableCombinations where read := standingsSeen

/-- Two PLMNs that the phone takes to be of the same country (`taken`) or not.
From: 23.122 1.2 -/
structure CountryPair where
  first : Octets
  second : Octets
  taken : Bool
deriving DecidableEq
/-- An MCC that the phone takes to be shared (`taken`) or not. `assigned`: the shared MCCs of ITU-T E.212.
From: 23.122 1.2 -/
structure MccReading where
  mcc : Nat
  assigned : List Nat := [901]
  taken : Bool
deriving DecidableEq
/-- An access technology that the phone gives to a carrier. `ntn`: its cell broadcasts cellBarred-NTN in E-UTRAN, cellBarredNTN in NR.
From: 23.122 1.2 -/
structure CarrierReading where
  ntn : Bool
  technology : Technology
deriving DecidableEq
def countryPairsSeen (es : List Event) : List (Nat × CountryPair) := seek (fun s => if s.act.verb == "takes as PLMNs of the same country" then (match (FiveG.Gtpu.unpack s.act.about : List Octets) with | [a, b] => [⟨a, b, s.done⟩] | _ => []) else []) es [] []
def mccsSeen (es : List Event) : List (Nat × MccReading) := seek (fun s => if s.act.verb == "takes as a shared MCC" then [⟨FiveG.Gtpu.unpack s.act.about, s.view.me.sharedCountries, s.done⟩] else []) es [] []
def carriersSeen (es : List Event) : List (Nat × CarrierReading) := seek (fun s => if s.done && s.act.verb == "takes the carrier as" then [⟨s.act.value == "with cellBarredNTN", FiveG.Gtpu.unpack s.act.about⟩] else []) es [] []

/-- A country is identified by a single MCC value, except that the ranges 310 to 316 (USA), 404 to 406 (India), 440 to 441 (Japan), 460 to 461 (China) and 234 to 235 (United Kingdom) each identify a single country. So it is told whether a PLMN is of the same country as the VPLMN on which a phone roams. -/
abbrev countriesByMcc : Rule CountryPair where
  sources := [⟨"23.122", "1.2"⟩, ⟨"23.122", "B"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.taken = sameCountry x.first x.second
  respected := { first := [0x13, 0x00, 0x14], second := [0x13, 0x01, 0x62], taken := true }
  broken := { first := [0x13, 0x00, 0x14], second := [0x13, 0x01, 0x62], taken := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countriesByMcc.watch : Watch countriesByMcc where read := countryPairsSeen

/-- A shared MCC is one that ITU-T assigns as such; for the selection of a PLMN, 999 is not one. -/
abbrev sharedMccs : Rule MccReading where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.taken = isSharedMcc x.assigned x.mcc
  respected := { mcc := 999, assigned := [901, 999], taken := false }
  broken := { mcc := 999, assigned := [901, 999], taken := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedMccs.watch : Watch sharedMccs where read := mccsSeen

/-- A radio carrier of E-UTRAN that broadcasts "cellBarred-NTN", or of NR that broadcasts "cellBarredNTN", is of the satellite E-UTRAN or satellite NG-RAN access technology; another one is of E-UTRAN or NG-RAN. -/
abbrev satelliteCarriers : Rule CarrierReading where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (anySatellite ++ eutranOnly ++ [Technology.ngran]).contains x.technology = true
  demands x := anySatellite.contains x.technology = x.ntn
  respected := { ntn := true, technology := .satelliteNgran }
  broken := { ntn := true, technology := .ngran }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def satelliteCarriers.watch : Watch satelliteCarriers where read := carriersSeen

/-- A CAG-ID of an "Allowed CAG list" is authorized if it has no time validity information, or if at least one time period of it matches the current time of the UE. -/
abbrev cagIsAuthorized : Rule CagValidity where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.taken = (match x.periods with | none => true | some l => l.any fun p => decide (p.1 ≤ x.now) && decide (x.now ≤ p.2))
  respected := { periods := some [(10, 20)], now := 30, taken := false }
  broken := { periods := some [(10, 20)], now := 30, taken := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagIsAuthorized.watch : Watch cagIsAuthorized where read := carried "takes the CAG-ID of the allowed list as authorized"

/-- When multiple PLMN identities are received, the phone considers a cell to be part of a shared network; for E-UTRA connected to 5GCN and for NR, when multiple PLMN identities, multiple SNPN identities, or one or more of each are received. -/
abbrev sharedCells : Rule SharedCell where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.taken = decide (2 ≤ x.plmns + if x.with5gc then x.snpns else 0)
  respected := { with5gc := true, plmns := 1, snpns := 1, taken := true }
  broken := { with5gc := true, plmns := 1, snpns := 1, taken := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedCells.watch : Watch sharedCells where read := carried "takes the cell as part of a shared network"

/-- The lists that make an SNPN not allowable, by the use for which it is a candidate. -/
def forbiddenSnpnLists : List (String × List String) := [("ordinary", [permanentSnpns, temporarySnpns]), ("localized", [permanentLocalized, temporaryLocalized]), ("onboarding", [permanentOnboarding, temporaryOnboarding])]

/-- An SNPN is allowable if it is in neither the list of permanently nor the list of temporarily forbidden SNPNs: those for access for localized services in SNPN if it is a candidate selected for these; those for onboarding services in SNPN, for these services; the ordinary ones otherwise. The first four are those associated with the selected PLMN subscription or the selected entry of the "list of subscriber data"; for the ordinary ones, if the phone supports access using credentials from a credentials holder, equivalent SNPNs or both. -/
abbrev allowableSnpns : Rule SnpnStanding where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (forbiddenSnpnLists.lookup x.use).isSome = true
  demands x := x.taken = !((forbiddenSnpnLists.lookup x.use).getD []).any x.lists.contains
  respected := { use := "onboarding", lists := [permanentSnpns], taken := true }
  broken := { use := "onboarding", lists := [temporaryOnboarding], taken := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowableSnpns.watch : Watch allowableSnpns where read := carried "takes the SNPN as allowable"

/-- A list, an SOR-CMCI, an SOR-SNPN-SI or an SOR-SNPN-SI-LS is there. -/
def SteeringContent.plain (x : SteeringContent) : Bool := x.plmnList || x.cmci || x.snpns || x.localized

/-- The SOR-AF provides the UDM with one of these: one or more of the list of preferred PLMN/access technology combinations, the SOR-CMCI (with the "Store SOR-CMCI in ME" indicator if applicable), the SOR-SNPN-SI and the SOR-SNPN-SI-LS; or a secured packet; or neither of them. -/
abbrev sorAfProvides : Rule SteeringContent where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["SOR-AF"]
  applies x := x.toUdm = true
  demands x := ¬ (x.plain = true ∧ x.packet.isSome = true) ∧ (x.storeCmci = true → x.cmci = true)
  respected := { plmnList := true, toUdm := true }
  broken := { plmnList := true, packet := some [sorCmci], toUdm := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAfProvides.watch : Watch sorAfProvides where read := carried "provides steering of roaming information"

/-- Steering of roaming information contains one of these: one or more of the list of preferred PLMN/access technology combinations, the SOR-CMCI, the SOR-SNPN-SI and the SOR-SNPN-SI-LS; a secured packet; the indication that no change of the stored "Operator Controlled PLMN Selector with Access Technology" is needed; the indication that no change of the stored SOR-SNPN-SI is needed. The request to store the SOR-CMCI in the ME comes with an SOR-CMCI in plain text. -/
abbrev steeringInformationHolds : Rule SteeringContent where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["HPLMN", "subscribed SNPN"]
  applies x := x.toUdm = false
  demands x := ([x.plain, x.packet.isSome, x.noPlmnChange, x.noSnpnChange].filter id).length = 1 ∧ (x.storeCmci = true → x.cmci = true)
  respected := { cmci := true, storeCmci := true }
  broken := { noPlmnChange := true, storeCmci := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringInformationHolds.watch : Watch steeringInformationHolds where read := carried "provides steering of roaming information"

/-- A secured packet contains one or more of the list of preferred PLMN/access technology combinations, the SOR-CMCI and the SOR-SENSE. -/
abbrev securedPacketHolds : Rule SteeringContent where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["HPLMN", "SOR-AF"]
  applies x := x.packet.isSome = true
  demands x := (x.packet.any fun l => !l.isEmpty && l.all [preferredList, sorCmci, sorSense].contains) = true
  respected := { packet := some [sorSense] }
  broken := { packet := some [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def securedPacketHolds.watch : Watch securedPacketHolds where read := carried "provides steering of roaming information"

/-- SOR-SNPN-SI and SOR-SNPN-SI-LS consist of a prioritized list of preferred SNPNs, one of GINs, or both. In those for localized services in SNPN, each entry contains time validity information; location validity information and location assistance information are optional. -/
abbrev steeringSnpnsHold : Rule SteeringSnpns where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["HPLMN", "subscribed SNPN"]
  applies _ := True
  demands x := (x.snpns.isSome = true ∨ x.gins.isSome = true) ∧ (x.localized = true → x.withoutTime = 0)
  respected := { gins := some 2 }
  broken := { snpns := some 2, localized := true, withoutTime := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringSnpnsHold.watch : Watch steeringSnpnsHold where read := carried "provides SNPN selection information"

def termsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, simHolds { hplmn := homeNet, ehplmns := some [netA] }), (.fact, meHolds { listed := [(forbiddenPlmns, netB)] }), (.deed, takesPlmnAs homeStanding ⟨netA, .ngran⟩), (.deed, takesPlmnAs visitedStanding ⟨homeNet, .ngran⟩),
    (.omission, takesPlmnAs allowableStanding ⟨netB, .ngran⟩), (.deed, takesPlmnAs allowableCombination ⟨netC, .ngran⟩), (.omission, takesSameCountry homeNet netAbroad), (.deed, takesAsShared 901), (.deed, takesCarrierAs true .satelliteNgran),
    (.deed, takesCagAs { taken := true }), (.deed, takesCellAsShared { plmns := 2, taken := true }), (.deed, takesSnpnAs { use := "ordinary", taken := true })] ++
  story 21 "udm 1" [(.deed, givesSteering { packet := some [preferredList] }), (.deed, givesSteeringSnpns { snpns := some 1 })] ++ story 31 "sor-af 1" [(.deed, givesSteering { plmnList := true, toUdm := true })]

def termsSubject : Subject where
  title := "23.122: definitions"
  members := [⟨homeOrVisited.watch⟩, ⟨allowablePlmns.watch⟩, ⟨allowableCombinations.watch⟩, ⟨countriesByMcc.watch⟩,
    ⟨sharedMccs.watch⟩, ⟨satelliteCarriers.watch⟩, ⟨cagIsAuthorized.watch⟩, ⟨sharedCells.watch⟩,
    ⟨allowableSnpns.watch⟩, ⟨sorAfProvides.watch⟩, ⟨steeringInformationHolds.watch⟩, ⟨securedPacketHolds.watch⟩,
    ⟨steeringSnpnsHold.watch⟩]
  scenario := termsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
