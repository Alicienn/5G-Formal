import FiveG.Mac.CeHandling

/-! The MAC CEs of IAB nodes and of network-controlled repeaters (38.321 5.18.18, 5.18.19, 5.18.26 to 5.18.32).

The node is the MAC entity of the IAB-MT, or of the NCR-MT. A MAC CE that applies to time slots carries first its Resource Configuration ID. `configured iabResource slots id` says which slots the IAB-ResourceConfig with this iab-ResourceConfigID indicates. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Configurations to apply -/

def timingDelta := "Timing Delta"
def case7Offset := "Case-7 Timing advance offset"
/-- The value that each of the two MAC CEs carries. -/
def timingValue (ce : String) : String := if ce == timingDelta then "Tdelta" else "Toffset,2"
def readTimingOffset := look (answering "ceTimingOffset" (ceIn [timingDelta, case7Offset]))

/-- An IAB node that receives a Timing Delta MAC CE applies its Tdelta, and with a Case-7 Timing advance offset MAC CE its Toffset,2, as 38.213 specifies. -/
abbrev iabTimingOffset : Rule (Answer "ceTimingOffset") where
  sources := [⟨"38.321", "5.18.18"⟩]
  strength := .must
  actors := ["IAB-node"]
  applies x := x.act.numbers ≠ []
  demands x := (!x.skips (applies (timingValue x.act.name) x.act.numbers "38.213") && x.did.all fun a => !(a.verb == "applies" && a.name == timingValue x.act.name) || a.numbers == x.act.numbers) = true
  respected := answer "ceTimingOffset" (receivesCe case7Offset [12]) [applies "Toffset,2" [12] "38.213"]
  broken := answer "ceTimingOffset" (receivesCe case7Offset [12]) [applies "Toffset,2" [13] "38.213"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabTimingOffset.watch : Watch iabTimingOffset where read := readTimingOffset

def restrictedBeams := "Child IAB-DU Restricted Beam Indication"
def dlTxPower := "DL TX Power Adjustment"
def timingCase := "Timing Case Indication"
def iabResource := "IAB-ResourceConfig"
def readIabSlots := look (answering "ceIabSlots" (ceIn [restrictedBeams, dlTxPower, timingCase]))
/-- The slots that the MAC CE is for: `applies ce slots id` is the deed that applies it to them. -/
def slotsFor (m : Memory) (a : Act) : Option (List Int) := (a.at 0).bind fun id => (m.config iabResource (toString id)).map (·.numbers)

/-- The configuration of a Child IAB-DU Restricted Beam Indication, DL TX Power Adjustment or Timing Case Indication MAC CE is applied by the IAB-node to the time slots of the IAB-ResourceConfig whose iab-ResourceConfigID equals its Resource Configuration ID, and to no others. -/
abbrev iabSlots : Rule (Answer "ceIabSlots") where
  sources := [⟨"38.321", "5.18.26"⟩, ⟨"38.321", "5.18.27"⟩, ⟨"38.321", "5.18.29"⟩]
  strength := .must
  actors := ["IAB-node"]
  applies x := x.act.numbers ≠ []
  demands x := (((slotsFor x.m x.act).all fun l => !x.skips (applies x.act.name l)) && x.did.all fun a => !(a.verb == "applies" && a.name == x.act.name) || some a.numbers == slotsFor x.m x.act) = true
  respected := answer "ceIabSlots" (receivesCe timingCase [4, 6]) [applies timingCase [2, 3]] { facts := [configured iabResource [2, 3] "4", configured iabResource [8] "5"] }
  broken := answer "ceIabSlots" (receivesCe timingCase [4, 6]) [applies timingCase [8]] { facts := [configured iabResource [2, 3] "4", configured iabResource [8] "5"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabSlots.watch : Watch iabSlots where read := readIabSlots

def ncrDownlinkBeam := "NCR Downlink Backhaul Link Beam Indication"
def ncrUplinkBeam := "NCR Uplink Backhaul Link Beam Indication"
def ncrAccessBeam := "NCR Access Link Beam Indication"
def ncrFwd := "NCR-Fwd"
def forwardingLists := "forwarding resource lists indicated by RRC"
def readNcr := look (answering "ceNcr" (ceIn [ncrDownlinkBeam, ncrUplinkBeam]))
def readNcrAccess := look (answering "ceNcrAccess" (ceIn [ncrAccessBeam]))

/-- The configuration of an NCR Downlink, or Uplink, Backhaul Link Beam Indication MAC CE that the NCR-MT receives is given to the NCR-Fwd, for it to apply. -/
abbrev ncrBackhaulBeam : Rule (Answer "ceNcr") where
  sources := [⟨"38.321", "5.18.31"⟩]
  strength := .must
  actors := ["NCR-node"]
  applies x := x.act.name = ncrDownlinkBeam ∨ x.act.name = ncrUplinkBeam
  demands x := x.does (indicates ncrFwd x.act.name "" x.act.numbers) = true
  respected := answer "ceNcr" (receivesCe ncrUplinkBeam [3]) [indicates ncrFwd ncrUplinkBeam "" [3]]
  broken := answer "ceNcr" (receivesCe ncrUplinkBeam [3]) [indicates ncrFwd ncrDownlinkBeam "" [3]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ncrBackhaulBeam.watch : Watch ncrBackhaulBeam where read := readNcr

/-- The configuration of an NCR Access Link Beam Indication MAC CE that the NCR-MT receives is applied to the forwarding resource lists of RRC, and operates the NCR-Fwd. -/
abbrev ncrAccessLinkBeam : Rule (Answer "ceNcrAccess") where
  sources := [⟨"38.321", "5.18.32"⟩]
  strength := .must
  actors := ["NCR-node"]
  applies x := x.act.name = ncrAccessBeam
  demands x := x.meets [applies ncrAccessBeam x.act.numbers forwardingLists, applies ncrAccessBeam x.act.numbers ncrFwd] = true
  respected := answer "ceNcrAccess" (receivesCe ncrAccessBeam [9]) [applies ncrAccessBeam [9] forwardingLists, applies ncrAccessBeam [9] ncrFwd]
  broken := answer "ceNcrAccess" (receivesCe ncrAccessBeam [9]) [] {} [applies ncrAccessBeam [9] forwardingLists]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ncrAccessLinkBeam.watch : Watch ncrAccessLinkBeam where read := readNcrAccess

/-! ## Guard symbols -/

def providedGuard := "Provided Guard Symbols"
/-- The switching scenario of each field, by its number: fields 1 to 8 for the Case-1 timing mode, 9 to 16 for Case-6 and Case-7. -/
def guardScenarios : List String := ["MT Rx to DU Tx", "MT Rx to DU Rx", "MT Tx to DU Tx", "MT Tx to DU Rx", "DU Rx to MT Tx", "DU Rx to MT Rx", "DU Tx to MT Tx", "DU Tx to MT Rx",
  "MT Tx (Case-6) to DU Tx (Case-1)", "MT Tx (Case-6) to DU Rx (Case-1)", "MT Tx (Case-7) to DU Tx (Case-1)", "MT Tx (Case-7) to DU Rx (Case-1)",
  "DU Tx (Case-1) to MT Tx (Case-6)", "DU Rx (Case-1) to MT Tx (Case-6)", "DU Tx (Case-1) to MT Tx (Case-7)", "DU Rx (Case-1) to MT Tx (Case-7)"]
def scenarioOf (field : Int) : String := if field < 1 then "" else (guardScenarios[field.toNat - 1]?).getD ""
/-- The MAC CE is `receivesCe providedGuard (scs :: field :: number :: ...) cell`. Lower layers get, for each scenario, `indicatesGuard scenario cell number scs`. -/
def indicatesGuard (scenario c : String) (n scs : Int) : Act := indicates lower ("guard symbols for " ++ scenario) c [n, scs]
def readGuard := look (answering "ceGuard" (ceIn [providedGuard]))

/-- The numbers of a Provided Guard Symbols MAC CE, each for the switching scenario of its field in Table 5.18.19-1 (Case-1 timing) or Table 5.18.19-2 (Case-6 and Case-7 timing), are told to lower layers with the SCS configuration, for the Serving Cell that it indicates. -/
abbrev guardSymbolsToLower : Rule (Answer "ceGuard") where
  sources := [⟨"38.321", "5.18.19"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.numbers ≠ []
  demands x := ((pairsOf (x.act.numbers.drop 1)).all fun (f, n) => scenarioOf f == "" || x.does (indicatesGuard (scenarioOf f) x.act.about n (x.act.numbers.headD 0))) = true
  respected := answer "ceGuard" (receivesCe providedGuard [1, 3, 2] "PCell") [indicatesGuard "MT Tx to DU Tx" "PCell" 2 1]
  broken := answer "ceGuard" (receivesCe providedGuard [1, 3, 2] "PCell") [indicatesGuard "MT Tx to DU Rx" "PCell" 2 1]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guardSymbolsToLower.watch : Watch guardSymbolsToLower where read := readGuard

/-! ## Queries of the IAB-MT -/

/-- The five queries, each with its MAC CE as `ceOrder` names it; each is about a Serving Cell. -/
def iabQueries : List (String × String) := [("Desired Guard Symbol query", "MAC CE for the number of Desired Guard Symbols"), ("IAB-MT Recommended Beam Indication query", "MAC CE for IAB-MT Recommended Beam Indication"),
  ("Desired DL TX Power Adjustment query", "MAC CE for Desired DL Tx Power Adjustment"), ("Desired IAB-MT PSD range query", "MAC CE for Desired IAB-MT PSD range"), ("Case-6 Timing Request query", "MAC CE for Case-6 Timing Request")]
def isIabTrigger (s : Step) : Bool := s.saying == .deed && s.act.verb == "triggers" && (iabQueries.map (·.1)).contains s.act.name
def readIabTrigger := look (answering "ceIabTrigger" isIabTrigger)

/-- The entity may trigger a query of each of the five kinds (guard symbols, recommended beam, DL TX power, PSD range, Case-6 timing) for a Serving Cell when none of this kind is triggered for it. -/
abbrev iabQueryMay : Rule (Answer "ceIabTrigger") where
  sources := [⟨"38.321", "5.18.19"⟩, ⟨"38.321", "5.18.26"⟩, ⟨"38.321", "5.18.27"⟩, ⟨"38.321", "5.18.28"⟩, ⟨"38.321", "5.18.30"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := x.act.verb = "triggers"
  demands x := isPending x.m x.act.name x.act.about = false
  respected := { m := {}, act := triggersReport "Case-6 Timing Request query" "PCell", cause := { verb := "" } }
  broken := { m := { facts := [pendingFact "Case-6 Timing Request query" "PCell"] }, act := triggersReport "Case-6 Timing Request query" "PCell", cause := { verb := "" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabQueryMay.watch : Watch iabQueryMay where read := readIabTrigger

/-- A query of one of the five kinds is not triggered for a Serving Cell for which one of this kind is already triggered and not cancelled. -/
abbrev iabQueryNotTwice : Rule (Answer "ceIabTrigger") where
  sources := [⟨"38.321", "5.18.19"⟩, ⟨"38.321", "5.18.26"⟩, ⟨"38.321", "5.18.27"⟩, ⟨"38.321", "5.18.28"⟩, ⟨"38.321", "5.18.30"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb = "triggers"
  demands x := isPending x.m x.act.name x.act.about = false
  respected := { m := {}, act := triggersReport "Case-6 Timing Request query" "PCell", cause := { verb := "" } }
  broken := { m := { facts := [pendingFact "Case-6 Timing Request query" "PCell"] }, act := triggersReport "Case-6 Timing Request query" "PCell", cause := { verb := "" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabQueryNotTwice.watch : Watch iabQueryNotTwice where read := readIabTrigger

def readIabTx := look (answering "ceIabTx" isTx)
/-- The pending queries: kind, MAC CE and cell. -/
def iabPending (m : Memory) : List (String × String × String) := iabQueries.flatMap fun (q, i) => (pendingKeys m q).map fun c => (q, i, c)
/-- At a new transmission, for each of these queries that is pending, when the resources can take its MAC CE with the subheader, the MAC CE is put in the MAC PDU and the query is cancelled; when they cannot, neither is done; and there is no such MAC CE without a pending query of its kind for its cell. -/
abbrev iabQuerySent : Rule (Answer "ceIabTx") where
  sources := [⟨"38.321", "5.18.19"⟩, ⟨"38.321", "5.18.26"⟩, ⟨"38.321", "5.18.27"⟩, ⟨"38.321", "5.18.28"⟩, ⟨"38.321", "5.18.30"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := iabPending x.m ≠ [] ∨ (iabQueries.any fun (_, i) => itemsOf x i != []) = true
  demands x := ((iabPending x.m).all fun (q, i, c) => (x.does (includesFor i c) == x.m.is (fitsFor i c)) && x.exactly (cancelsReport q c) (x.m.is (fitsFor i c))) = true ∧ (iabQueries.all fun (q, i) => (itemsOf x i).all fun a => isPending x.m q a.about) = true
  respected := answer "ceIabTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [includesFor "MAC CE for Case-6 Timing Request" "PCell", cancelsReport "Case-6 Timing Request query" "PCell"] { facts := [pendingFact "Case-6 Timing Request query" "PCell", fitsFor "MAC CE for Case-6 Timing Request" "PCell"] }
  broken := answer "ceIabTx" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [includesFor "MAC CE for Case-6 Timing Request" "PCell"] { facts := [pendingFact "Case-6 Timing Request query" "PCell", fitsFor "MAC CE for Case-6 Timing Request" "PCell"] } [cancelsReport "Case-6 Timing Request query" "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabQuerySent.watch : Watch iabQuerySent where read := readIabTx

end FiveG.Mac
