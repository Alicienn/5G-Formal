import FiveG.NrIdle.Reading

/-! The search for networks and what the AS reports of it to NAS (38.304 5.1, 5.2.3.1, 5.4). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas

/-- A report of one network found in a cell. `broadcast`: what the cell broadcasts for this network. `measured`: the RSRP value of the cell. `others`: the reports, in the same search, of the other PLMNs found in this cell, those for a manual selection of a CAG apart.
From: 38.304 5.1.1.2, 38.304 5.1.2.2 -/
structure ReportedNetwork where
  report : NetworkReport
  rat : Rat := .nr
  broadcast : CellNetwork
  measured : Int
  others : List NetworkReport := []
deriving DecidableEq
/-- The high-quality criterion: at least -110 dBm. -/
def highQualityLevel : Int := -11000
/-- The same CAG-IDs, in any order.
Differs: FiveG.Ngap.sameFlows, that one compares QoS flows and belongs to the requests of NGAP -/
def sameNetworks (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

def reportedNetworks (es : List Event) : List (Nat × ReportedNetwork) := observe (fun s => if !s.deed? "reports to NAS the network" then [] else
  let r : NetworkReport := Gtpu.unpack s.act.about
  match s.before.cell r.cell, s.before.level r.cell with
  | some c, some l => (c.networks.filter (·.network == r.network)).map fun n => ⟨r, c.rat, n, l.rsrp, s.before.reported.filter fun o => o.cell == r.cell && o.network != r.network && !isSnpn o.network && !o.onDemand⟩
  | _, _ => []) es

/-- A PLMN found in an NR cell whose RSRP value is at least -110 dBm is reported as a high quality PLMN, without the RSRP value. Any other found PLMN is reported with its RSRP value. -/
abbrev qualityIsReported : Rule ReportedNetwork where
  sources := [⟨"38.304", "5.1.1.2"⟩]
  strength := .must
  actors := ["AS"]
  applies x := x.rat = .nr ∧ ¬ isSnpn x.report.network ∧ x.report.onDemand = false
  demands x := if x.measured ≥ highQualityLevel then x.report.highQuality = true ∧ x.report.rsrp = none else x.report.highQuality = false ∧ x.report.rsrp = some x.measured
  respected := { report := { cell := 1, network := [0, 0xf1, 0x10], highQuality := true }, broadcast := { network := [0, 0xf1, 0x10] }, measured := -11000 }
  broken := { report := { cell := 1, network := [0, 0xf1, 0x10], highQuality := true }, broadcast := { network := [0, 0xf1, 0x10] }, measured := -11001 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qualityIsReported.watch : Watch qualityIsReported where read := reportedNetworks

/-- The quality measure that the UE reports to NAS is the same for each PLMN found in one cell. -/
abbrev sameQualityInACell : Rule ReportedNetwork where
  sources := [⟨"38.304", "5.1.1.2"⟩]
  strength := .must
  actors := ["AS"]
  applies x := ¬ isSnpn x.report.network ∧ x.report.onDemand = false ∧ x.others ≠ []
  demands x := ∀ o ∈ x.others, o.highQuality = x.report.highQuality ∧ o.rsrp = x.report.rsrp
  respected := { report := { cell := 1, network := [0, 0xf1, 0x10], highQuality := true }, broadcast := { network := [0, 0xf1, 0x10] }, measured := -9000, others := [{ cell := 1, network := [0, 0xf1, 0x20], highQuality := true }] }
  broken := { report := { cell := 1, network := [0, 0xf1, 0x10], highQuality := true }, broadcast := { network := [0, 0xf1, 0x10] }, measured := -9000, others := [{ cell := 1, network := [0, 0xf1, 0x20], rsrp := some (-9000) }] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameQualityInACell.watch : Watch sameQualityInACell where read := reportedNetworks

/-- A PLMN is reported with any CAG-ID that the cell broadcasts for it. -/
abbrev cagsAreReported : Rule ReportedNetwork where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1"⟩, ⟨"38.304", "4.1"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["AS"]
  applies x := ¬ isSnpn x.report.network
  demands x := sameNetworks x.report.cags x.broadcast.cags
  respected := { report := { cell := 1, network := [0, 0xf1, 0x10], highQuality := true, cags := [7] }, broadcast := { network := [0, 0xf1, 0x10], cags := [7] }, measured := -9000 }
  broken := { report := { cell := 1, network := [0, 0xf1, 0x10], highQuality := true }, broadcast := { network := [0, 0xf1, 0x10], cags := [7] }, measured := -9000 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagsAreReported.watch : Watch cagsAreReported where read := reportedNetworks

/-- For a manual selection, on request by NAS, the available CAG-IDs are reported with their HRNN and their manual CAG selection allowed indicator, and the available SNPNs with their HRNN, each if it is broadcast. -/
abbrev manualSelectionReport : Rule ReportedNetwork where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩, ⟨"38.304", "4.1"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["AS"]
  applies x := x.report.onDemand = true
  demands x := sameNetworks x.report.hrnns x.broadcast.hrnns ∧ (isSnpn x.report.network ∨ sameNetworks x.report.manual x.broadcast.manual)
  respected := { report := { cell := 1, network := [0, 0xf1, 0x10], cags := [7, 8], hrnns := [7], manual := [8], onDemand := true }, broadcast := { network := [0, 0xf1, 0x10], cags := [7, 8], hrnns := [7], manual := [8] }, measured := -9000 }
  broken := { report := { cell := 1, network := [0, 0xf1, 0x10, 0, 0, 0, 0, 0, 1], onDemand := true }, broadcast := { network := [0, 0xf1, 0x10, 0, 0, 0, 0, 0, 1], hrnns := [0] }, measured := -9000 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def manualSelectionReport.watch : Watch manualSelectionReport where read := reportedNetworks

/-- A network that the UE could read in a search that is over. `strongest`: in the strongest cell of its carrier; otherwise in another of the strongest cells, with shared spectrum channel access.
From: 38.304 5.1.1.2, 38.304 5.1.2.2 -/
structure FoundNetwork where
  network : Octets
  strongest : Bool := true
  reported : Bool := true
deriving DecidableEq
def foundNetworks (es : List Event) : List (Nat × FoundNetwork) := observe (fun s => if s.saying != .settled || !s.before.searching then [] else
  s.before.found.flatMap fun (c, strongest) => (((s.before.cell c).map (·.networks)).getD []).filterMap fun n =>
    if isSnpn n.network == s.before.is snpnMode then some ⟨n.network, strongest, s.before.reported.any fun r => r.cell == c && r.network == n.network⟩ else none) es

/-- Each PLMN that the UE finds in the strongest cell of a carrier, or in one of the multiple strongest cells with shared spectrum channel access, is reported to NAS; in SNPN access mode, each SNPN found in the strongest cell is. -/
abbrev foundNetworksReported : Rule FoundNetwork where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩, ⟨"38.304", "5.1"⟩, ⟨"38.304", "4.1"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["AS"]
  applies x := x.strongest = true ∨ ¬ isSnpn x.network
  demands x := x.reported = true
  respected := { network := [0, 0xf1, 0x10] }
  broken := { network := [0, 0xf1, 0x10], reported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foundNetworksReported.watch : Watch foundNetworksReported where read := foundNetworks

/-- The ends of searches. A search counts as stopped only if NAS asked for it: the request is the last cause before the end. -/
def searchEnds (es : List Event) : List (Nat × SearchEnd) := observe (fun s => if s.deed? "ends a search" then
  let x : SearchEnd := Gtpu.unpack s.act.about
  [{ x with stopped := x.stopped && s.before.causes.contains stopRequested }] else []) es

/-- To find available PLMNs, CAGs or SNPNs, and in an initial cell selection until it finds a suitable cell, the UE scans all RF channels in the NR bands according to its capabilities. Only a request of NAS to stop a search for networks, or stored information that shortens it, lets it leave channels out. -/
abbrev scansAllChannels : Rule SearchEnd where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩, ⟨"38.304", "5.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := if x.forCell then x.found = false else x.stopped = false ∧ x.stored = false
  demands x := ∀ c ∈ x.channels, c ∈ x.scanned
  respected := { channels := [1, 2], scanned := [2, 1] }
  broken := { channels := [1, 2], scanned := [1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scansAllChannels.watch : Watch scansAllChannels where read := searchEnds

def carrierSearches (es : List Event) : List (Nat × CarrierSearch) := observe (fun s => if s.deed? "searches a carrier" then [Gtpu.unpack s.act.about] else []) es

/-- On each carrier, the UE that looks for available networks searches for the strongest cell and reads its system information. -/
abbrev readsStrongestCell : Rule CarrierSearch where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.forCell = false ∧ x.ranked ≠ []
  demands x := ∃ c ∈ x.ranked.head?, c ∈ x.read
  respected := { ranked := [5, 6], read := [5] }
  broken := { ranked := [5, 6], read := [6] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsStrongestCell.watch : Watch readsStrongestCell where read := carrierSearches

/-- With shared spectrum channel access, the UE may also read the system information of several of the strongest cells of a carrier, and in an initial cell selection search for the next strongest cells. -/
abbrev mayReadMoreCells : Rule CarrierSearch where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩, ⟨"38.304", "5.2.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.shared = true ∧ x.ranked.length > 1
  demands x := x.read.length > 1
  respected := { ranked := [5, 6], read := [5, 6], shared := true }
  broken := { ranked := [5, 6], read := [5], shared := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReadMoreCells.watch : Watch mayReadMoreCells where read := carrierSearches

/-- In an initial cell selection, the UE need only search for the strongest cell on each frequency, without shared spectrum channel access. -/
abbrev mayReadOnlyStrongest : Rule CarrierSearch where
  sources := [⟨"38.304", "5.2.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.forCell = true ∧ x.shared = false ∧ x.ranked.length > 1
  demands x := x.read = x.ranked.take 1
  respected := { ranked := [5, 6], read := [5], forCell := true }
  broken := { ranked := [5, 6], read := [5, 6], forCell := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReadOnlyStrongest.watch : Watch mayReadOnlyStrongest where read := carrierSearches

/-- The tracking area information that AS gives to NAS. `suitableFor`: the networks that make the cell suitable, `read`: all those that the UE read in it, both of the kind of its access mode.
From: 38.304 5.4 -/
structure ReportedArea where
  read : List Octets
  suitableFor : List Octets
  reported : List Octets
deriving DecidableEq
def reportedAreas (es : List Event) : List (Nat × ReportedArea) := observe (fun s => if !s.deed? "reports to NAS the tracking area information" then [] else
  let a : AreaReport := Gtpu.unpack s.act.about
  match (s.before.cell a.cell).bind s.before.inLists with
  | some x => [⟨(x.networks.filter fun n => isSnpn n.network == s.before.is snpnMode).map (·.network), (x.fitting (s.before.is snpnMode)).map (·.network), a.networks⟩]
  | none => []) es

/-- If the UE reads more than one PLMN identity in the current cell, or in SNPN access mode more than one SNPN identity, it reports in the tracking area information those that make the cell suitable, and no other. -/
abbrev areaReportNamesNetworks : Rule ReportedArea where
  sources := [⟨"38.304", "5.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.read.length > 1
  demands x := (∀ n ∈ x.suitableFor, n ∈ x.reported) ∧ ∀ n ∈ x.reported, n ∈ x.suitableFor
  respected := { read := [[0, 0xf1, 0x10], [0, 0xf1, 0x20]], suitableFor := [[0, 0xf1, 0x10]], reported := [[0, 0xf1, 0x10]] }
  broken := { read := [[0, 0xf1, 0x10], [0, 0xf1, 0x20]], suitableFor := [[0, 0xf1, 0x10]], reported := [[0, 0xf1, 0x10], [0, 0xf1, 0x20]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaReportNamesNetworks.watch : Watch areaReportNamesNetworks where read := reportedAreas

/-- A search for networks on two carriers: a strong cell with two PLMNs, one with a CAG, and a weak cell; then an initial cell selection with shared spectrum channel access, and the report of a tracking area. -/
def reportsScenario : List Event :=
  let a := [0, 0xf1, 0x10]; let b := [0, 0xf1, 0x20]
  story 1 "ue" [(.fact, isUe),
    (.fact, cellIs { id := 1, frequency := 10, networks := [{ network := a, tac := some [0, 0, 1] }, { network := b, tac := some [0, 0, 1], cags := [7, 8], hrnns := [7], manual := [8] }], parameters := [("q-RxLevMin", -14000)] }),
    (.fact, cellIs { id := 2, frequency := 20, networks := [{ network := a, tac := some [0, 0, 2] }], parameters := [("q-RxLevMin", -14000)] }),
    (.cause, nasGives { selected := some a }), (.cause, measures { cell := 1, rsrp := -9000, rsrq := -1000 }), (.cause, measures { cell := 2, rsrp := -12000, rsrq := -1500 }),
    (.cause, networksRequested), (.deed, startsNetworkSearch), (.deed, searchesCarrier { ranked := [1, 3], read := [1] }), (.deed, searchesCarrier { ranked := [2], read := [2] }),
    (.deed, reports { cell := 1, network := a, highQuality := true }), (.deed, reports { cell := 1, network := b, highQuality := true, cags := [7, 8] }), (.deed, reports { cell := 1, network := b, highQuality := true, cags := [7, 8], hrnns := [7], manual := [8], onDemand := true }),
    (.deed, reports { cell := 2, network := a, rsrp := some (-12000) }), (.deed, endsSearch { channels := [10, 20], scanned := [10, 20] })] ++ [settles 24 24 "ue"] ++
  story 25 "ue" [(.deed, searchesCarrier { ranked := [1, 3], read := [1, 3], shared := true, forCell := true }), (.deed, searchesCarrier { ranked := [4, 5], read := [4], forCell := true }), (.deed, reportsArea { cell := 1, networks := [a] })]

def reportsSubject : Subject where
  title := "38.304: scan for networks and reports to NAS"
  members := [⟨qualityIsReported.watch⟩, ⟨sameQualityInACell.watch⟩, ⟨cagsAreReported.watch⟩, ⟨manualSelectionReport.watch⟩, ⟨foundNetworksReported.watch⟩, ⟨scansAllChannels.watch⟩, ⟨readsStrongestCell.watch⟩,
    ⟨mayReadMoreCells.watch⟩, ⟨mayReadOnlyStrongest.watch⟩, ⟨areaReportNamesNetworks.watch⟩]
  scenario := reportsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
