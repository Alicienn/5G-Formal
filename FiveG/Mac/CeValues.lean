import FiveG.Mac.CeFields

/-! What the values of the MAC CEs must respect beyond the meaning of each field (38.321 6.1.3): the fields that are reserved in some configurations, the values that are not used, how many things can be told and in which order, the buffer sizes and bit rates by their tables, the power headroom reports, the beam failure reports, the delay status and the L1 measurement reports, and the fields that a receiver ignores.
Each family is a table of demands: for the MAC CEs `ces`, when `given` holds then `holds` does. -/
namespace FiveG.Mac

/-! ## Levels and rates -/

/-- The largest amount of data, in bytes, of each Buffer Size of 5 bits from 0 to 30; 31 is for more than the last one (Table 6.1.3.1-1). -/
def bufferLevels : List Nat := [
  0, 10, 14, 20, 28, 38, 53, 74, 102, 142, 198, 276, 384, 535, 745, 1038, 1446, 2014, 2806, 3909, 5446, 7587, 10570, 14726, 20516, 28581, 39818, 55474,
  77284, 107669, 150000]

/-- The largest amount of data of each Buffer Size of 8 bits from 0 to 253; 254 is for more than the last one and 255 is reserved (Table 6.1.3.1-2). -/
def longBufferLevels : List Nat := [
  0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 30, 32, 34, 36, 38, 40, 43, 46, 49, 52, 55, 59, 62, 66, 71, 75, 80, 85, 91, 97, 103,
  110, 117, 124, 132, 141, 150, 160, 170, 181, 193, 205, 218, 233, 248, 264, 281, 299, 318, 339, 361, 384, 409, 436, 464, 494, 526, 560, 597, 635, 677,
  720, 767, 817, 870, 926, 987, 1051, 1119, 1191, 1269, 1351, 1439, 1532, 1631, 1737, 1850, 1970, 2098, 2234, 2379, 2533, 2698, 2873, 3059, 3258, 3469,
  3694, 3934, 4189, 4461, 4751, 5059, 5387, 5737, 6109, 6506, 6928, 7378, 7857, 8367, 8910, 9488, 10104, 10760, 11458, 12202, 12994, 13838, 14736, 15692,
  16711, 17795, 18951, 20181, 21491, 22885, 24371, 25953, 27638, 29431, 31342, 33376, 35543, 37850, 40307, 42923, 45709, 48676, 51836, 55200, 58784, 62599,
  66663, 70990, 75598, 80505, 85730, 91295, 97221, 103532, 110252, 117409, 125030, 133146, 141789, 150992, 160793, 171231, 182345, 194182, 206786, 220209,
  234503, 249725, 265935, 283197, 301579, 321155, 342002, 364202, 387842, 413018, 439827, 468377, 498780, 531156, 565634, 602350, 641449, 683087, 727427,
  774645, 824928, 878475, 935498, 996222, 1060888, 1129752, 1203085, 1281179, 1364342, 1452903, 1547213, 1647644, 1754595, 1868488, 1989774, 2118933, 2256475,
  2402946, 2558924, 2725027, 2901912, 3090279, 3290873, 3504487, 3731968, 3974215, 4232186, 4506902, 4799451, 5110989, 5442750, 5796046, 6172275, 6572925,
  6999582, 7453933, 7937777, 8453028, 9001725, 9586039, 10208280, 10870913, 11576557, 12328006, 13128233, 13980403, 14887889, 15854280, 16883401, 17979324,
  19146385, 20389201, 21712690, 23122088, 24622972, 26221280, 27923336, 29735875, 31666069, 33721553, 35910462, 38241455, 40723756, 43367187, 46182206,
  49179951, 52372284, 55771835, 59392055, 63247269, 67352729, 71724679, 76380419, 81338368]

/-- The largest amount of data of each refined Buffer Size of 8 bits, from 0 to 255; the first level starts above 4751 bytes (Table 6.1.3.1-3). -/
def refinedBufferLevels : List Nat := [
  5000, 5099, 5200, 5303, 5408, 5516, 5625, 5737, 5851, 5967, 6085, 6206, 6329, 6455, 6583, 6713, 6847, 6983, 7121, 7262, 7407, 7554, 7703, 7856, 8012,
  8171, 8333, 8499, 8667, 8839, 9015, 9194, 9376, 9562, 9752, 9946, 10143, 10344, 10549, 10759, 10972, 11190, 11412, 11639, 11870, 12105, 12345, 12590,
  12840, 13095, 13355, 13620, 13890, 14166, 14447, 14734, 15026, 15324, 15628, 15938, 16255, 16577, 16906, 17242, 17584, 17933, 18289, 18652, 19022, 19399,
  19784, 20177, 20577, 20985, 21402, 21827, 22260, 22702, 23152, 23611, 24080, 24558, 25045, 25542, 26049, 26566, 27093, 27631, 28179, 28738, 29309, 29890,
  30483, 31088, 31705, 32334, 32976, 33630, 34298, 34978, 35672, 36380, 37102, 37839, 38589, 39355, 40136, 40933, 41745, 42573, 43418, 44280, 45158, 46055,
  46968, 47900, 48851, 49820, 50809, 51817, 52846, 53894, 54964, 56054, 57167, 58301, 59458, 60638, 61841, 63069, 64320, 65596, 66898, 68226, 69580, 70960,
  72368, 73804, 75269, 76763, 78286, 79839, 81424, 83040, 84687, 86368, 88082, 89830, 91612, 93430, 95284, 97175, 99103, 101070, 103076, 105121, 107207,
  109335, 111504, 113717, 115973, 118275, 120622, 123016, 125457, 127946, 130485, 133074, 135715, 138408, 141155, 143956, 146813, 149726, 152697, 155727,
  158817, 161969, 165183, 168461, 171804, 175213, 178690, 182236, 185852, 189540, 193302, 197137, 201049, 205039, 209108, 213257, 217489, 221805, 226207,
  230695, 235273, 239942, 244703, 249559, 254511, 259562, 264713, 269966, 275323, 280786, 286358, 292041, 297836, 303746, 309774, 315921, 322190, 328583,
  335104, 341754, 348535, 355452, 362505, 369699, 377035, 384517, 392147, 399929, 407865, 415959, 424213, 432631, 441216, 449971, 458900, 468007, 477294,
  486765, 496425, 506276, 516322, 526568, 537017, 547674, 558542, 569625, 580929, 592457, 604213, 616203, 628431, 640902, 653620, 666590, 679818, 693308,
  707066, 721097, 735406, 750000]

/-- The bit rates in kbit/s of the indices 1 and on of a recommended bit rate; index 0 says that there is no new recommendation, and the indices after the last one are reserved (Table 6.1.3.20-1). -/
def bitRates : List Nat := [
  0, 9, 11, 13, 17, 21, 25, 29, 32, 36, 40, 48, 56, 72, 88, 104, 120, 140, 160, 180, 200, 220, 240, 260, 280, 300, 350, 400, 450, 500, 600, 700, 800, 900,
  1000, 1100, 1200, 1300, 1400, 1500, 1750, 2000, 2250, 2500, 2750, 3000, 3500, 4000, 4500, 5000, 5500, 6000, 6500, 7000, 7500, 8000]

/-- The largest bit rate in kbit/s of each index of the UL Rate Control from 0 on; the indices after the last one are reserved (Table 6.1.3.86-1). -/
def ulBitRates : List Nat := [
  0, 100, 102, 105, 107, 110, 113, 116, 118, 121, 124, 127, 130, 133, 137, 140, 143, 147, 151, 154, 158, 162, 166, 170, 174, 178, 182, 187, 191, 196, 201,
  206, 211, 216, 221, 227, 232, 238, 244, 250, 256, 262, 268, 275, 281, 288, 295, 302, 310, 317, 325, 333, 341, 349, 358, 367, 376, 385, 394, 404, 414,
  424, 434, 445, 455, 466, 478, 489, 501, 514, 526, 539, 552, 565, 579, 593, 608, 623, 638, 653, 669, 685, 702, 719, 737, 755, 773, 792, 811, 831, 851,
  872, 893, 915, 937, 960, 983, 1007, 1032, 1057, 1083, 1109, 1136, 1164, 1192, 1221, 1251, 1281, 1313, 1345, 1377, 1411, 1445, 1480, 1517, 1553, 1591,
  1630, 1670, 1710, 1752, 1795, 1838, 1883, 1929, 1976, 2024, 2074, 2124, 2176, 2229, 2283, 2339, 2396, 2454, 2514, 2575, 2638, 2702, 2768, 2835, 2904,
  2975, 3047, 3121, 3197, 3275, 3355, 3437, 3521, 3606, 3694, 3784, 3876, 3971, 4067, 4166, 4268, 4372, 4478, 4587, 4699, 4813, 4931, 5051, 5174, 5300,
  5429, 5561, 5696, 5835, 5977, 6123, 6272, 6425, 6581, 6742, 6906, 7074, 7246, 7423, 7603, 7789, 7978, 8173, 8372, 8575, 8784, 8998, 9217, 9442, 9672,
  9907, 10149, 10396, 10649, 10908, 11174, 11446, 11725, 12010, 12303, 12603, 12909, 13224, 13546, 13876, 14214, 14560, 14914, 15278, 15650, 16031, 16421,
  16821, 17231, 17651, 18080, 18521, 18972, 19434, 19907, 20392, 20889, 21397, 21918, 22452, 22999, 23559, 24133, 24721, 25323, 25939, 26571, 27218, 27881,
  28560, 29256, 29968, 30698, 31446, 32211, 32996, 33799, 34623, 35466, 36330, 37214, 38121, 39049, 40000]

/-- The code of an amount: how many levels are below it. -/
def levelOf (levels : List Nat) (v : Int) : Nat := (levels.takeWhile fun (b : Nat) => (b : Int) < v).length
/-- The amount is within Table 6.1.3.1-3, which starts above 4751 bytes and ends at 750000. -/
def inRefinedTable (v : Int) : Bool := 4751 < v && v ≤ 750000
def additionalTable (m : Memory) (lcg : String) : Bool := m.has "additionalBS-TableAllowed" lcg
/-- The refined table is used for this amount of this LCG. -/
def refinedUsed (m : Memory) (lcg : String) (v : Int) : Bool := additionalTable m lcg && inRefinedTable v

/-- A demand on some MAC CEs: when `given` holds, `holds` does.
From: 38.321 6.1.3
Differs: FiveG.Nas.SmValueRow, the same for the NAS elements, made of tests on one figure at a time -/
structure CeDemand where
  ces : List String
  given : CeSeen → Bool := fun _ => true
  holds : CeSeen → Bool
def asked (rows : List CeDemand) (x : CeSeen) : List CeDemand := rows.filter fun r => r.ces.contains x.name && !x.g.isEmpty && r.given x

/-! ## Fields reserved in some configurations, and values not used -/

def isZero (x : CeSeen) (f : String) : Bool := (x.vals f).all (· == 0)
/-- The value known of this quantity, if any, respects `p`. -/
def CeSeen.ifKnown (x : CeSeen) (what about : String) (p : Int → Bool) : Bool := (x.m.knows what about).all p
/-- The pairs of the enhanced unified TCI states: of each TCI state ID there, whether its place is an uplink one. -/
def uplinkPlaces (x : CeSeen) : List (Bool × Nat) := ((x.ones "FS").map fun i => decide (i % 4 ≥ 2)).zip (x.vals "TCI state ID")
def ulTciList := "ul-TCI-StateList"
def inactiveUe := "a MAC entity whose MAC CE is for a UE in RRC_INACTIVE"
def inactiveAggregation := "configured with the combination of linked sets by SRS-PosRRC-InactiveAggBW-ConfigList"
def ulFlows := "number of QoS flows configured for UL rate control in the direction of the MAC CE"
def jointUplinkBeam := "configured with dl-OrJointTCI-StateList and unifiedTCI-StateType joint"
def eutraCell := "an E-UTRA Serving Cell"
/-- The cells of the bits E of a PHR with assumed PUSCH: the PCell, then those of the bits C at 1. -/
def assumedCells (x : CeSeen) : List String := "PCell" :: x.setBits "C"

def reservedRows : List CeDemand := [
  -- 6.1.3.4a, 6.1.3.4b, 6.2.3, 6.2.3a: without two TAGs, TI is a reserved bit
  { ces := ["Absolute Timing Advance Command", "LTM Candidate Timing Advance Command", "MAC RAR", "fallbackRAR"], given := fun x => !twoTags x, holds := fun x => isZero x "TI" },
  -- 6.2.3a: without shared spectrum channel access for the feedback, no ChannelAccess-CPext
  { ces := ["successRAR"], given := fun x => !sharedFeedback x, holds := fun x => isZero x "ChannelAccess-CPext" },
  -- 6.1.3.1: no buffer size table for an LCG that is not reported
  { ces := ["Refined Long BSR"], holds := fun x => (x.ones "BT").all (x.bit "LCG" ·) },
  -- 6.1.3.16: L only with ltm-CSI-ReportConfigToAddModList
  { ces := ["SP CSI reporting on PUCCH Activation/Deactivation"], given := fun x => !ltmReports x, holds := fun x => isZero x "L" },
  -- 6.1.3.26, 6.1.3.29: the first bit of the 8 is 0 for an SSB or an SRS resource
  { ces := ["Enhanced SP/AP SRS Spatial Relation Indication", "Serving Cell Set based SRS Spatial Relation Indication"], holds := fun x => ((x.vals "F").zip (x.vals "Resource ID")).all fun (f, r) => f == 1 || r < 128 },
  -- 6.1.3.28: T only with two SRS resource sets
  { ces := ["PUSCH Pathloss Reference RS Update"], given := fun x => !twoSrsSets x, holds := fun x => isZero x "T" },
  -- 6.1.3.36: no cell and BWP of a resource in a deactivation
  { ces := ["SP Positioning SRS Activation/Deactivation"], given := fun x => x.val "A/D" == 0, holds := fun x => isZero x "C" },
  -- 6.1.3.83: nor for a UE in RRC_INACTIVE
  { ces := ["Aggregated SP Positioning SRS Activation/Deactivation"], given := fun x => x.isOn inactiveAggregation, holds := fun x => isZero x "C" },
  -- 6.1.3.47: the CORESET pool only when the BWP has two; the UL BWP only for separate TCI states
  { ces := ["Unified TCI States Activation/Deactivation"], given := fun x => !twoPools x, holds := fun x => isZero x "CORESET Pool ID" },
  { ces := ["Unified TCI States Activation/Deactivation"], given := jointTci, holds := fun x => isZero x "UL BWP ID" },
  -- 6.1.3.59, 6.1.3.60: the first bit of the TCI state is reserved for an uplink one
  { ces := ["SP/AP SRS TCI State Indication", "Serving Cell Set based SRS TCI State Indication"], given := fun x => x.isOn "using separate downlink and uplink TCI states for the SRS", holds := fun x => (x.vals "TCI State ID").all (· < 64) },
  -- 6.1.3.85: the same
  { ces := ["Pathloss Offset Update"], given := separateTci, holds := fun x => (x.vals "TCI state ID").all (· < 64) },
  -- 6.1.3.71: the same for the uplink places
  { ces := ["Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States"], holds := fun x => (uplinkPlaces x).all fun (up, v) => !up || v < 64 },
  -- 6.1.3.67: an uplink TCI state or an SRS resource leaves the first bit at 0
  { ces := ["NCR Uplink Backhaul Link Beam Indication"], given := fun x => !x.isOn jointUplinkBeam, holds := fun x => x.val "Uplink TCI state ID or SRS Resource ID" < 64 },
  -- 6.1.3.61: an SSB index leaves the two first bits at 0
  { ces := ["Child IAB-DU Restricted Beam Indication"], holds := fun x => (x.groups "IAB-DU restricted beams type ID").all fun g => valueIn g "IAB-DU restricted beams type ID" != some 0 || ((valueIn g "Child IAB-DU Resource set ID").getD 0) < 64 },
  -- 6.1.3.68: beam indexes only in an activation
  { ces := ["NCR Access Link Beam Indication"], given := fun x => x.val "A/D" == 0, holds := fun x => isZero x "C" },
  -- 6.1.3.75a: without contention-free resources their bits are reserved
  { ces := ["Enhanced LTM Cell Switch Command"], given := fun x => x.val "C" == 0, holds := fun x => isZero x "RO" && isZero x "S/U" && isZero x "Repetition number" },
  -- 6.1.3.86: no bit for a QoS flow that is not there
  { ces := ["UL Rate Control recommendation", "UL Rate Control query"], holds := fun x => x.ifKnown ulFlows "" fun n => (x.ones "F").all fun i => (i : Int) < n },
  -- 6.1.3.79: no P_CMAX of an assumed PUSCH for an E-UTRA cell
  { ces := ["Multiple Entry PHR with assumed PUSCH (one octet Ci)", "Multiple Entry PHR with assumed PUSCH (four octets Ci)"], holds := fun x => ((assumedCells x).zipIdx).all fun (c, k) => !x.isOn eutraCell c || !x.bit "E" k },
  -- 6.1.3.43: a bit S of no Serving Cell is 0, and ID is 0 when the cell has no two sets (no set is told for a cell of one)
  { ces := ["Enhanced BFR (one octet Ci)", "Enhanced BFR (four octets Ci)", "Truncated Enhanced BFR (one octet Ci)", "Truncated Enhanced BFR (four octets Ci)"], holds := fun x => (x.ones "S").all (· < (twoSetCells x).length) }]

/-- The MAC CEs whose Buffer Size fields all use Table 6.1.3.1-2. -/
def longTableCes : List String := ["Long BSR", "Long Truncated BSR", "Pre-emptive BSR", "Extended Short BSR", "Extended Short Truncated BSR", "Extended Long BSR", "Extended Long Truncated BSR", "Extended Pre-emptive BSR", "SL-BSR", "Truncated SL-BSR"]

def unusedRows : List CeDemand := [
  -- 6.1.3.1, 6.1.3.33, 6.1.3.72: 255 is reserved in Table 6.1.3.1-2
  { ces := longTableCes, holds := fun x => !(x.vals "Buffer Size").contains 255 },
  { ces := ["Refined Long BSR"], holds := fun x => ((x.ones "LCG").zip (x.vals "Buffer Size")).all fun (i, v) => x.bit "BT" i || v != 255 },
  { ces := ["Single Entry DSR", "Multiple Entry DSR"], holds := fun x => ((x.vals "BT").zip (x.vals "Buffer Size")).all fun (t, v) => t == 1 || v != 255 },
  -- 6.1.3.20, 6.1.3.86: the bit rates after the last one of the table
  { ces := ["Recommended bit rate", "Recommended bit rate query"], holds := fun x => x.val "Bit Rate" ≤ bitRates.length },
  { ces := ["UL Rate Control recommendation", "UL Rate Control query"], holds := fun x => (x.vals "Bit Rate").all (· < ulBitRates.length) },
  -- 6.1.3.22: 4 guard symbols at most
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], holds := fun x => x.g.all fun f => !["NmbGS1", "NmbGS2", "NmbGS3", "NmbGS4", "NmbGS5", "NmbGS6", "NmbGS7", "NmbGS8"].contains f.name || f.value ≤ 4 },
  -- 6.1.3.56: for an air-to-ground UE in FR1, 1 to 56 symbols
  { ces := ["Timing Advance Report"], given := atgFr1, holds := fun x => 1 ≤ x.val "Timing Advance" && x.val "Timing Advance" ≤ 56 },
  -- 6.1.3.61: no beam type 10
  { ces := ["Child IAB-DU Restricted Beam Indication"], holds := fun x => !(x.vals "IAB-DU restricted beams type ID").contains 2 },
  -- 6.1.3.63: no adjustment 11111, no SRS for a downlink beam, no resource configuration 11
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment"], holds := fun x => x.val "DL Tx Power adjustment" != 31 && !(x.vals "IAB-MT beam type ID").contains 3 && !(x.vals "DU resource configuration").contains 3 },
  -- 6.1.3.64: an offset to 10 dB and a maximum to 50 dBm
  { ces := ["Desired IAB-MT PSD range"], holds := fun x => x.val "Offset" ≤ 10 && x.val "Pmax" ≤ 110 && !(x.vals "DU resource configuration").contains 3 },
  -- 6.1.3.65: no timing mode 11 for a slot of the list
  { ces := ["Timing Case Indication"], holds := fun x => x.ifKnown "size of slotList" "" fun n => ((x.vals "Timing mode ID").take n.toNat).all (· != 3) },
  -- 6.1.3.85: an offset to 60 dB
  { ces := ["Pathloss Offset Update"], holds := fun x => (x.vals "Pathloss Offset").all (· ≤ 18) },
  -- 7.4: the PRACH mask indexes from 11 on are reserved
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], holds := fun x => x.val "PRACH Mask index" ≤ 10 },
  -- 6.1.3.38: T_offset,2 from -3072 to 1023
  { ces := ["Case-7 Timing advance offset"], holds := fun x => x.ifKnown "T_offset,2" "" fun v => -3072 ≤ v && v ≤ 1023 }]

def avoidedRows : List CeDemand := [
  -- 6.1.3.36: in RRC_INACTIVE no spatial relation by an NZP CSI-RS
  { ces := ["SP Positioning SRS Activation/Deactivation"], given := fun x => x.isOn inactiveUe && x.val "A/D" == 1, holds := fun x => !(x.vals "F0").contains 0 },
  -- 6.1.3.75, 6.1.3.75a: not the preamble 0
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], holds := fun x => !(x.vals "Random Access Preamble index").contains 0 }]

/-! ## How many, which and in which order -/

def distinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: l => !l.contains a && distinct l
def pciOfState := "PCI of the TCI state, other than that of the Serving Cell"
def pucchGroup := "PUCCH resource group of the PUCCH resource"
def resourcesOfSet := "number of resources in the resource set"
def beamsOfList := "number of beam indications in the list of forwarding resources"
def pdschStates := "TCI states configured for PDSCH, in order"
def coresetStates := "TCI states configured for the CORESET"
def slPriorityOf := "highest priority of a sidelink logical channel with data, of the destination and LCG"
def updateListOne := "simultaneousSpatial-UpdatedList1"
def updateListTwo := "simultaneousSpatial-UpdatedList2"
/-- The entries are in order: none has a larger number than a later one, among those whose number is known. -/
def inOrder (l : List (Option Int)) : Bool := let k := l.filterMap id; (k.zip (k.drop 1)).all fun (a, b) => decide (a ≤ b)

/-- The TCI states of the codepoints, by the bits P and the kinds D/U: one of each kind for a codepoint with P at 1, one of any kind with P at 0. A codepoint after the last TCI state has P at 0. -/
def codepointsFit : List Bool → List Nat → Bool
  | p :: ps, l => match p, l with
    | true, a :: b :: r => a != b && codepointsFit ps r
    | true, _ => false
    | false, _ :: r => codepointsFit ps r
    | false, [] => codepointsFit ps []
  | [], l => l.isEmpty

def countRows : List CeDemand := [
  -- 6.1.3.13, 6.1.3.14, 6.1.3.24, 6.1.3.47, 6.1.3.70, 6.1.3.71, 6.1.3.76: the most trigger states and TCI states
  { ces := ["Aperiodic CSI Trigger State Subselection"], holds := fun x => (x.ones "T").length ≤ 63 },
  { ces := ["TCI States Activation/Deactivation for UE-specific PDSCH"], holds := fun x => (x.ones "T").length ≤ 8 },
  { ces := ["Enhanced TCI States Activation/Deactivation for UE-specific PDSCH"], holds := fun x => (x.vals "C").length ≤ 8 },
  { ces := ["Unified TCI States Activation/Deactivation", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States", "Candidate Cell TCI States Activation/Deactivation"], holds := fun x => (x.vals "TCI state ID").length ≤ 16 },
  { ces := ["Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States"], holds := fun x => (x.vals "TCI state ID").length ≤ 32 },
  -- 6.1.3.47, 6.1.3.76: a codepoint with two TCI states has a downlink and an uplink one, the others have one
  { ces := ["Unified TCI States Activation/Deactivation", "Candidate Cell TCI States Activation/Deactivation"], holds := fun x => codepointsFit ((bitsOf x.g "P").map (·.2)) (x.vals "D/U") },
  -- 6.1.3.14: one PCI at most besides that of the Serving Cell
  { ces := ["TCI States Activation/Deactivation for UE-specific PDSCH"], holds := fun x => let p := (x.setBits "T").filterMap fun i => x.m.knows pciOfState i; p.all fun a => p.all (· == a) },
  -- 6.1.3.15, 6.1.3.44, 6.1.3.77: the TCI state is one of the first 64 of the PDSCH for the CORESET 0, one of the CORESET for another
  { ces := ["TCI State Indication for UE-specific PDCCH", "Enhanced TCI States Indication for UE-specific PDCCH", "Cross-RRH TCI State Indication for UE-specific PDCCH"],
    holds := fun x => let l := if x.val "CORESET ID" == 0 then (listParam x.m pdschStates "").map (·.take 64) else listParam x.m coresetStates (toString (x.val "CORESET ID")); l.all fun l => (x.vals "TCI State ID").all fun (i : Nat) => l.contains (i : Int) },
  -- 6.1.3.18: one spatial relation active at a time
  { ces := ["PUCCH spatial relation Activation/Deactivation"], holds := fun x => (x.ones "S").length ≤ 1 },
  -- 6.1.3.25, 6.1.3.45, 6.1.3.46: one PUCCH resource of each group
  { ces := ["Enhanced PUCCH Spatial Relation Activation/Deactivation", "PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition", "PUCCH Power Control Set Update for multiple TRP PUCCH repetition"],
    holds := fun x => distinct ((x.vals "PUCCH Resource ID").filterMap fun r => x.m.knows pucchGroup (toString r)) },
  -- 6.1.3.12, 6.1.3.12a, 6.1.3.87: a TCI state for each resource of the set
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation", "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell", "SP CLI Measurement Resource Set Activation/Deactivation", "SP/AP SRS TCI State Indication"],
    given := fun x => x.val "A/D" == 1 || x.isOn cwAperiodic, holds := fun x => x.ifKnown resourcesOfSet "" (· == ((x.vals "TCI State ID").length : Int)) },
  -- 6.1.3.17, 6.1.3.26, 6.1.3.36: a spatial relation for each resource of the set
  { ces := ["SP SRS Activation/Deactivation", "Enhanced SP/AP SRS Spatial Relation Indication"], given := fun x => x.val "A/D" == 1 || x.isOn cwAperiodic, holds := fun x => x.ifKnown resourcesOfSet "" (· == ((x.vals "Resource ID").length : Int)) },
  { ces := ["SP Positioning SRS Activation/Deactivation"], given := fun x => x.val "A/D" == 1 && x.val "S" == 1, holds := fun x => x.ifKnown resourcesOfSet "" (· == ((x.vals "F0").length : Int)) },
  -- 6.1.3.36: in RRC_INACTIVE only positioning SRS resources
  { ces := ["SP Positioning SRS Activation/Deactivation"], given := fun x => x.isOn inactiveUe && x.val "A/D" == 1, holds := fun x => (x.vals "F1").all (· == 1) },
  -- 6.1.3.83: 16 spatial relations at most
  { ces := ["Aggregated SP Positioning SRS Activation/Deactivation"], holds := fun x => (x.vals "F0").length ≤ 16 },
  -- 6.1.3.29, 6.1.3.60: the cell belongs to a list of simultaneous update
  { ces := ["Serving Cell Set based SRS Spatial Relation Indication", "Serving Cell Set based SRS TCI State Indication"], given := fun x => x.m.has updateListOne || x.m.has updateListTwo,
    holds := fun x => [updateListOne, updateListTwo].any fun l => ((listParam x.m l "").getD []).contains (x.val "SRS Resource's Cell ID" : Int) },
  -- 6.1.3.4: the TAG of the SpCell is the TAG 0
  { ces := ["Timing Advance Command"], holds := fun x => (!x.isOn "speaking of the TAG of the SpCell" || x.val "TAG ID" == 0) && (!x.isOn "speaking of a TAG without the SpCell" || x.val "TAG ID" != 0) },
  -- 6.1.3.33: the sizes by decreasing priority, whatever the destination (priority 1 is the highest)
  { ces := ["SL-BSR", "Truncated SL-BSR"], holds := fun x => inOrder (((x.vals "Destination Index").zip (x.vals "LCG ID")).map fun (d, l) => x.m.knows slPriorityOf (toString d ++ "," ++ toString l)) },
  -- 6.1.3.61, 6.1.3.63, 6.1.3.64: a flag for beams announces one at least
  { ces := ["Child IAB-DU Restricted Beam Indication"], holds := fun x => (x.vals "Number of associated IAB-MT beams ID").all (· != 0) },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], holds := fun x => (x.vals "Number of IAB-MT DL beams" ++ x.vals "Number of IAB-MT UL beams").all (· != 0) },
  -- 6.1.3.65: a timing mode for each slot of the list, in full octets
  { ces := ["Timing Case Indication"], holds := fun x => x.ifKnown "size of slotList" "" (fun n => ((x.vals "Timing mode ID").length : Int) == (n + 3) / 4 * 4) },
  -- 6.1.3.68: a beam index for each beam indication of the list
  { ces := ["NCR Access Link Beam Indication"], given := fun x => x.val "C" == 1, holds := fun x => x.ifKnown beamsOfList "" (· == ((x.vals "Beam index ID").length : Int)) }]

/-! ## Buffer sizes, bit rates and delay status -/

def amountOf := "amount of data of the LCG in bytes"
def expectedOf := "amount of data in bytes expected at the IAB-MT for the LCG, without the data there now"
def lcgIncluded := "counting this LCG among those whose Buffer Size is in the truncated report"
def refinedCes : List String := ["Refined Long BSR"]
/-- The Buffer Size fields of a BSR with the LCG of each: the LCG of its field LCG ID, or those of the bits at 1 in increasing order; for a truncated report, those of them that it includes. -/
def sizesByLcg (x : CeSeen) : List (Nat × Nat) :=
  (if x.has "LCG ID" then x.vals "LCG ID" else if ["Long Truncated BSR", "Extended Long Truncated BSR"].contains x.name then (x.ones "LCG").filter fun i => x.isOn lcgIncluded (toString i) else x.ones "LCG").zip (x.vals "Buffer Size")
def fiveBitCes : List String := ["Short BSR", "Short Truncated BSR"]
def preemptiveCes : List String := ["Pre-emptive BSR", "Extended Pre-emptive BSR"]
def sizeHolds (x : CeSeen) (lcg size : Nat) : Bool :=
  x.ifKnown (if preemptiveCes.contains x.name then expectedOf else amountOf) (toString lcg) fun v =>
    size == (if fiveBitCes.contains x.name then levelOf bufferLevels v else if x.name == "Refined Long BSR" && refinedUsed x.m (toString lcg) v then levelOf refinedBufferLevels v else levelOf longBufferLevels v)

def slAmountOf := "amount of sidelink data in bytes of the destination and LCG"
def dsrAmountOf := "amount of delay-critical data in bytes of the LCG and threshold"
def dsrTimeOf := "shortest remaining time in ms, rounded down, of the LCG and threshold"
def dsrThresholdOf := "reporting threshold of the LCG and entry"
def pendingDsrs := "LCGs with a pending DSR when the MAC PDU is built"
def onlyControlOrRetx := "with only control PDUs and SDUs to retransmit for the first threshold of the LCG"
/-- The entries of a delay status report, each with its LCG and its place in the LCG from 1: an entry with EXT at 1 is followed by another one of the same LCG. -/
def dsrEntries : List Nat → List (List CeGot) → Nat → List (String × List CeGot)
  | g :: gs, e :: es, j => (toString g ++ "," ++ toString j, e) :: (if valueIn e "EXT" == some 1 then dsrEntries (g :: gs) es (j + 1) else dsrEntries gs es 1)
  | _, _, _ => []
def dsrOf (x : CeSeen) : List (String × List CeGot) := dsrEntries (x.ones "LCG") (x.groups "BT") 1
def beforeComma (s : String) : String := String.ofList (s.toList.takeWhile (· != ','))
def afterComma (s : String) : String := String.ofList ((s.toList.dropWhile (· != ',')).drop 1)
def lcgOfEntry (k : String) : String := beforeComma k

def askedRate := "bit rate to tell, in kbit/s"
/-- The bit rate that an index and the field X give. -/
def rateGiven (x : CeSeen) (index mult : Nat) : Int := (((if index == 0 then none else bitRates[index - 1]?).getD 0 : Nat) : Int) * (if mult == 1 then (x.m.param "bitRateMultiplier" (toString (x.val "LCID"))).getD 1 else 1)
def rateOfFlow := "bit rate in kbit/s for the QoS flow of this rank"

def sizeRows : List CeDemand := [
  -- 6.1.3.1: each size by its table
  { ces := ["Short BSR", "Short Truncated BSR", "Long BSR", "Long Truncated BSR", "Pre-emptive BSR", "Extended Short BSR", "Extended Short Truncated BSR", "Extended Long BSR", "Extended Long Truncated BSR", "Extended Pre-emptive BSR", "Refined Long BSR"],
    holds := fun x => (sizesByLcg x).all fun (g, s) => sizeHolds x g s },
  -- 6.1.3.1: BT tells the refined table, used for an LCG that may use it and whose data are within it
  { ces := ["Refined Long BSR"], holds := fun x => (x.ones "LCG").all fun g => x.ifKnown amountOf (toString g) fun v => x.bit "BT" g == refinedUsed x.m (toString g) v },
  -- 6.1.3.33
  { ces := ["SL-BSR", "Truncated SL-BSR"], holds := fun x => (((x.vals "Destination Index").zip (x.vals "LCG ID")).zip (x.vals "Buffer Size")).all fun ((d, l), s) => x.ifKnown slAmountOf (toString d ++ "," ++ toString l) fun v => s == levelOf longBufferLevels v },
  -- 6.1.3.72: the same tables, BT and the remaining time at 0 for an empty buffer, BT at 0 without the additional table
  { ces := ["Single Entry DSR", "Multiple Entry DSR"],
    holds := fun x => (dsrOf x).all fun (k, e) => let t := (valueIn e "BT").getD 0; let s := (valueIn e "Buffer Size").getD 0; let r := (valueIn e "Remaining Time").getD 0; let empty := t == 0 && s == 0
      (x.ifKnown dsrAmountOf k fun v => if refinedUsed x.m (lcgOfEntry k) v then t == 1 && s == levelOf refinedBufferLevels v else t == 0 && s == levelOf longBufferLevels v)
      && (additionalTable x.m (lcgOfEntry k) || t == 0) && (if empty then r == 0 else if x.name == "Multiple Entry DSR" && x.isOn onlyControlOrRetx k then r == 0 else x.ifKnown dsrTimeOf k (· == (r : Int))) },
  -- 6.1.3.72: all the LCGs with a pending DSR are there
  { ces := ["Single Entry DSR", "Multiple Entry DSR"], holds := fun x => ((listParam x.m pendingDsrs "").getD []).all fun g => x.bit "LCG" g.toNat },
  -- 6.1.3.20: the rate by its table, with the multiplier when X is 1; index 0 for no new recommendation
  { ces := ["Recommended bit rate", "Recommended bit rate query"], holds := fun x => x.ifKnown askedRate "" fun v =>
      let may := if x.m.has "bitRateMultiplier" (toString (x.val "LCID")) then [0, 1] else [0]
      rateGiven x (x.val "Bit Rate") (if may.contains 1 then x.val "X" else 0) == v && x.val "Bit Rate" != 0 || !((List.range (bitRates.length + 1)).any fun i => may.any fun t => i != 0 && rateGiven x i t == v) },
  { ces := ["Recommended bit rate"], given := fun x => x.isOn "giving no new recommendation on bit rate", holds := fun x => x.val "Bit Rate" == 0 },
  -- 6.1.3.86: the level of the rate, for the flows in order
  { ces := ["UL Rate Control recommendation", "UL Rate Control query"], holds := fun x => ((x.setBits "F").zip (x.vals "Bit Rate")).all fun (i, r) => x.ifKnown rateOfFlow i fun v => decide (v > (ulBitRates.getLastD 0 : Nat)) || r == levelOf ulBitRates v }]

def dsrOrderRows : List CeDemand := [
  { ces := ["Multiple Entry DSR"], holds := fun x => (x.setBits "LCG").all fun g => inOrder (((dsrOf x).filter fun e => lcgOfEntry e.1 == g).map fun e => x.m.knows dsrThresholdOf e.1) }]

/-! ## Power headroom reports -/

def otherSpCell := "SpCell of the other MAC entity"
def octetsOmitted := "left out as a Serving Cell of the other MAC entity"
/-- The Serving Cells of the entries of a PHR in order: the SpCell of the other MAC entity when its Type 2 PH is configured, the PCell, then the cells of the bits C at 1, without those that a UE without dynamic power sharing leaves out. -/
def phrEntryCells (x : CeSeen) : List String :=
  (if x.has "C" && x.isOn cwType2 then [otherSpCell] else []) ++ ["PCell"] ++ (x.setBits "C").filter fun c => !(x.isOn omitsOther && x.isOn octetsOmitted c)
def phrEntriesOf (x : CeSeen) : List (String × List CeGot) := (phrEntryCells x).zip (x.groups "P")
def phLevel := "level of the power headroom, of the first one when there are two"
def secondPhLevel := "level of the second power headroom"
def pcmaxLevel := "level of P_CMAX, of the first one when there are two"
def secondPcmaxLevel := "level of the second P_CMAX"
def assumedPcmaxLevel := "level of P_CMAX for an assumed PUSCH"
def phBasis := "basis of the power headroom, of the first one when there are two"
def secondPhBasis := "basis of the second power headroom"
def assumedReported := "P_CMAX for an assumed PUSCH"
def appliedPmpr := "applied P-MPR for MPE"
def backoffOf := "power backoff by power management"
def pmprIndex := "index of the applied P-MPR in Table 6.1.3.8-3"
def dpcIndex := "index of the delta power class in Table 6.1.3.8-4"
def dpcCriteria := "criteria to report DPC"
def combinationClass := "delta power class of the band combination"
def beamEntry := "place of the candidate beam in mpe-ResourcePoolToAddModList"
def mpeFr2 := "mpe-Reporting-FR2"
def mpeFr2Beams := "mpe-Reporting-FR2-r17"
def dpcFr1 := "dpc-Reporting-FR1"
def isFr2 (x : CeSeen) (c : String) : Bool := x.m.is (onFr2 c)
def isFr1 (x : CeSeen) (c : String) : Bool := x.m.is (onFr1 c)

def numberHolds (x : CeSeen) (e : List CeGot) (field what about : String) : Bool := (valueIn e field).all fun v => x.ifKnown what about (· == (v : Int))
def wordHolds (x : CeSeen) (what about : String) (v : Option Nat) (words : List (String × Nat)) : Bool := v.all fun v => words.all fun (w, c) => !x.m.is (fact what w about) || c == v
/-- P: with mpe-Reporting-FR2 on FR2, 0 for an applied P-MPR below P-MPR_00 and 1 otherwise; without it or on FR1, 1 when power management applies a power backoff or changes P_CMAX, 0 when there is none. -/
def pHolds (x : CeSeen) (mpe about cell : String) (v : Option Nat) : Bool :=
  if x.m.has mpe && isFr2 x cell then wordHolds x appliedPmpr about v [("below P-MPR_00", 0), ("P-MPR_00 or more", 1)]
  else if !x.m.has mpe || isFr1 x cell then wordHolds x backoffOf about v [("applied", 1), ("changing P_CMAX", 1), ("none", 0)] else true
/-- The two bits before P_CMAX: with mpe-Reporting-FR2 on FR2 and P at 1, the index of the P-MPR. In a field that DPC may take, with dpc-Reporting-FR1 on FR1, the index of the delta power class, 0 when the criteria are not met. In every other case they are reserved. -/
def mpeHolds (x : CeSeen) (mpe about cell : String) (p : Nat) (dpc : Bool) (v : Option Nat) : Bool :=
  let mpeMay := x.m.has mpe && !isFr1 x cell && p == 1
  let dpcMay := dpc && x.m.has dpcFr1 && !isFr2 x cell
  v.all fun v =>
    (!(mpeMay && isFr2 x cell) || x.ifKnown pmprIndex about (· == (v : Int)))
    && (!(dpcMay && isFr1 x cell) || (x.ifKnown dpcIndex about (· == (v : Int)) && (!x.m.is (fact dpcCriteria "not met" cell) || v == 0)))
    && (mpeMay || dpcMay || v == 0)

def phrCes : List String := ["Single Entry PHR", "Multiple Entry PHR (one octet Ci)", "Multiple Entry PHR (four octets Ci)", "Enhanced Single Entry PHR", "Enhanced Multiple Entry PHR (one octet Ci)", "Enhanced Multiple Entry PHR (four octets Ci)",
  "Enhanced Single Entry PHR for multiple TRP", "Enhanced Multiple Entry PHR for multiple TRP (one octet Ci)", "Enhanced Multiple Entry PHR for multiple TRP (four octets Ci)", "Single Entry PHR with assumed PUSCH",
  "Multiple Entry PHR with assumed PUSCH (one octet Ci)", "Multiple Entry PHR with assumed PUSCH (four octets Ci)", "Enhanced Single Entry PHR for multiple TRP STx2P", "Enhanced Multiple Entry PHR for multiple TRP STx2P (one octet Ci)", "Enhanced Multiple Entry PHR for multiple TRP STx2P (four octets Ci)"]
def twoBases : List (String × Nat) := [("real transmission", 0), ("reference format", 1)]
def second (c : String) : String := c ++ ", second"

def headroomRows : List CeDemand := [
  -- the levels, of the cells in order
  { ces := phrCes, holds := fun x => (phrEntriesOf x).all fun (c, e) =>
      numberHolds x e "PH" phLevel c && numberHolds x e "PH (Type 2)" phLevel c && numberHolds x e "PH 1" phLevel c && numberHolds x e "PH 2" secondPhLevel c
      && numberHolds x e "PCMAX" pcmaxLevel c && numberHolds x e "PCMAX2" secondPcmaxLevel c && numberHolds x e "PCMAX for assumed PUSCH" assumedPcmaxLevel c },
  -- V: a real transmission or a reference format
  { ces := phrCes, holds := fun x => (phrEntriesOf x).all fun (c, e) => wordHolds x phBasis c (valueIn e "V") twoBases && wordHolds x secondPhBasis c (valueIn e "V2") twoBases },
  -- P and the bits of MPE or DPC
  { ces := phrCes, holds := fun x => (phrEntriesOf x).all fun (c, e) => pHolds x mpeFr2 c c (valueIn e "P") && pHolds x mpeFr2 (second c) c (valueIn e "P2")
      && mpeHolds x mpeFr2 c c ((valueIn e "P").getD 0) false (valueIn e "MPE") && mpeHolds x mpeFr2 (second c) c ((valueIn e "P2").getD 0) false (valueIn e "MPE2")
      && mpeHolds x mpeFr2 c c ((valueIn e "P").getD 0) true (valueIn e "MPE or DPC") },
  -- 6.1.3.9: DPC of the band combination, reserved without a DPC field that is not 0
  { ces := ["Multiple Entry PHR (one octet Ci)", "Multiple Entry PHR (four octets Ci)"], holds := fun x =>
      if x.m.has dpcFr1 && (phrEntriesOf x).any fun (c, e) => !isFr2 x c && (valueIn e "MPE or DPC").any (· != 0) then wordHolds x combinationClass "" (some (x.val "DPCBC")) [("0 dB", 0), ("3 dB or more", 1)] else x.val "DPCBC" == 0 },
  -- 6.1.3.48, 6.1.3.49: for each candidate beam its P, its MPE and its resource
  { ces := ["Enhanced Single Entry PHR", "Enhanced Multiple Entry PHR (one octet Ci)", "Enhanced Multiple Entry PHR (four octets Ci)"], holds := fun x => (phrEntriesOf x).all fun (c, e) => (valueIn e "Pi").all fun p =>
      let bit (v i : Nat) := v / 2 ^ (3 - i) % 2; let there := (List.range 4).filter fun i => bit ((valueIn e "B").getD 0) i == 1
      (((e.filter fun f => ["MPE1", "MPE2", "MPE3", "MPE4"].contains f.name).map (·.value)).zipIdx).all (fun (v, i) =>
        let k := c ++ ", beam " ++ toString (i + 1)
        (!(x.m.has mpeFr2Beams && isFr2 x c) || wordHolds x appliedPmpr k (some (bit p i)) [("below P-MPR_00", 0), ("P-MPR_00 or more", 1)]) && mpeHolds x mpeFr2Beams k c (bit p i) false (some v)
        && wordHolds x "candidate beam in the report" k (some (bit ((valueIn e "B").getD 0) i)) [("present", 1), ("absent", 0)])
      && (there.zip ((e.filter (·.name == "Resource")).map (·.value))).all fun (i, r) => x.ifKnown beamEntry (c ++ ", beam " ++ toString (i + 1)) (· == (r : Int)) },
  -- 6.1.3.79: the bit E of each cell, the PCell first
  { ces := ["Multiple Entry PHR with assumed PUSCH (one octet Ci)", "Multiple Entry PHR with assumed PUSCH (four octets Ci)"], holds := fun x => ((assumedCells x).zipIdx).all fun (c, k) => wordHolds x assumedReported c (some (if x.bit "E" k then 1 else 0)) [("reported", 1), ("not reported", 0)] }]

/-! ## Beam failure reports -/

def candidatesAbove := "places in the candidate beam list of the RS above rsrp-ThresholdBFR"
def setFailed := "beam failure of this BFD-RS set, with its candidate beams evaluated"
def enhancedBfrCes : List String := ["Enhanced BFR (one octet Ci)", "Enhanced BFR (four octets Ci)", "Truncated Enhanced BFR (one octet Ci)", "Truncated Enhanced BFR (four octets Ci)"]
def truncatedBfrCes : List String := ["Truncated BFR (one octet Ci)", "Truncated BFR (four octets Ci)", "Truncated Enhanced BFR (one octet Ci)", "Truncated Enhanced BFR (four octets Ci)"]
def bfrCes : List String := ["BFR (one octet Ci)", "BFR (four octets Ci)", "Truncated BFR (one octet Ci)", "Truncated BFR (four octets Ci)"] ++ enhancedBfrCes
/-- The Serving Cell of each octet with AC, in order: the SpCell with two BFD-RS sets first, in one octet or two, then the SCells by ServCellIndex, each with its two octets together; in a truncated report, the first octet of every SCell before the second ones. -/
def bfrCellsOf (x : CeSeen) : List String :=
  if !enhancedBfrCes.contains x.name then x.setBits "C" else
    let both := ((twoSetCells x).zipIdx).filterMap fun (c, k) => if x.bit "S" k then some c else none
    let sp := (twoSetCells x).filter (· == bfrSpCell)
    let octets (c : String) := if both.contains c then [c, c] else [c]
    sp.flatMap octets ++ (if truncatedBfrCes.contains x.name then x.setBits "C" ++ (x.setBits "C").filter both.contains else (x.setBits "C").flatMap octets)
def bfrOctets (x : CeSeen) : List (String × List CeGot) := (bfrCellsOf x).zip (x.groups "AC")
/-- The cell, with the set that the field ID names when it has two. -/
def cellAndSet (x : CeSeen) (c : String) (id : Nat) : String := if x.isOn withTwoSets c then c ++ ", set " ++ toString (id + 1) else c

def beamFailureRows : List CeDemand := [
  -- AC tells whether a candidate is above the threshold, and the candidate told is one of them
  { ces := bfrCes, holds := fun x => (bfrOctets x).all fun (c, e) => (listParam x.m candidatesAbove (cellAndSet x c ((valueIn e "ID").getD 0))).all fun l =>
      (valueIn e "AC" == some (if l.isEmpty then 0 else 1)) && (valueIn e "Candidate RS ID").all fun r => l.contains (r : Int) },
  -- 6.1.3.43: ID is 0 for a cell without two sets; the two octets of a cell are for its two sets; a set that has not failed is not told
  { ces := enhancedBfrCes, holds := fun x => let l := (bfrOctets x).map fun (c, e) => (c, (valueIn e "ID").getD 0)
      distinct l && l.all fun (c, i) => if x.isOn withTwoSets c then !x.m.is (fact setFailed "no" (cellAndSet x c i)) else i == 0 }]

/-! ## The number of octets of the bitmap -/

def highestUplink := "highest ServCellIndex of a Serving Cell with configured uplink"
def highestFailed := "highest ServCellIndex of an SCell with beam failure detected and its candidate beams evaluated"
def highestLbt := "highest ServCellIndex of a Serving Cell with consistent LBT failure"
def spCellWithoutRoom := "to tell the SpCell in a truncated report that has no room with four octets"
def noneFailed := "without an SCell that has failed and been evaluated"
/-- One octet for the indices below 8; four otherwise. -/
def formFits (x : CeSeen) (what one four : String) : Bool := x.ifKnown what "" fun n => x.name == (if n < 8 then one else four)
def formRows : List CeDemand :=
  (["Multiple Entry PHR", "Enhanced Multiple Entry PHR", "Enhanced Multiple Entry PHR for multiple TRP", "Multiple Entry PHR with assumed PUSCH", "Enhanced Multiple Entry PHR for multiple TRP STx2P"].map fun n =>
    { ces := [n ++ " (one octet Ci)", n ++ " (four octets Ci)"], holds := fun x => formFits x highestUplink (n ++ " (one octet Ci)") (n ++ " (four octets Ci)") })
  ++ (["BFR", "Enhanced BFR"].map fun n => { ces := [n ++ " (one octet Ci)", n ++ " (four octets Ci)"], holds := fun x => formFits x highestFailed (n ++ " (one octet Ci)") (n ++ " (four octets Ci)") })
  ++ (["Truncated BFR", "Truncated Enhanced BFR"].map fun n => { ces := [n ++ " (one octet Ci)", n ++ " (four octets Ci)"], holds := fun x => if x.isOn spCellWithoutRoom then x.name == n ++ " (one octet Ci)" else formFits x highestFailed (n ++ " (one octet Ci)") (n ++ " (four octets Ci)") })
  ++ [{ ces := ["LBT failure (one octet)", "LBT failure (four octets)"], holds := fun x => formFits x highestLbt "LBT failure (one octet)" "LBT failure (four octets)" }]

/-! ## L1 measurement reports -/

def typeOfRs := "type of this RS for the report, from 0 to 3"
def resultOfRs := "measured result of this RS"
def currentBeamRs := "the current RS of the serving cell"
def mostBeams := "maxNumberOfReportedBeams"
def l1Ces : List String := ["Event Triggered L1 Measurement Report", "Truncated Event Triggered L1 Measurement Report"]
def truncatedL1 := "Truncated Event Triggered L1 Measurement Report"
/-- The RS that the writer could report: of each, its index, its type and its result. -/
def rsToReport (x : CeSeen) : List (String × Int × Int) := (x.m.facts.filter fun f => f.verb == "knows" && f.name == typeOfRs).filterMap fun f => (f.numbers.head?).bind fun t => (x.m.knows resultOfRs f.about).map fun r => (f.about, t, r)

def l1Rows : List CeDemand := [
  -- as many beams as configured at most, the current RS of the serving cell counted
  { ces := l1Ces, holds := fun x => (x.m.param mostBeams).all fun n => ((reportedRs x).length : Int) ≤ n - (if x.has "RSRPserving" then 1 else 0) },
  -- the first RS has the best result, and the types written are the known ones
  { ces := l1Ces, holds := fun x => let l := (reportedRs x).map fun (r : Nat) => x.m.knows resultOfRs (toString r)
      match l with | some b :: o => o.all fun v => v.all (· ≤ b) | _ => true },
  { ces := l1Ces, holds := fun x => ((reportedRs x).zip (x.vals "Type")).all fun ((r : Nat), (t : Nat)) => x.ifKnown typeOfRs (toString r) (· == (t : Int)) },
  -- among RS of the same type, those left out are not better; in a truncated report a type left out is not before one that is there; a type 3 only when it is allowed
  { ces := l1Ces, holds := fun x => let all := rsToReport x; let there := all.filter fun a => ((reportedRs x).map fun (r : Nat) => toString r).contains a.1
      all.all fun a => there.any (·.1 == a.1) || there.all fun b => (a.2.1 != b.2.1 || a.2.2 ≤ b.2.2) && (x.name != truncatedL1 || a.2.1 ≥ b.2.1) },
  { ces := l1Ces, given := fun x => (x.vals "Type").contains 3, holds := fun x => x.m.has "allowReportAnyBeam" }]

def l1Should : List CeDemand := [
  -- at least one RS that triggered the report, and the current RS of the serving cell when reportCurrentBeam is configured; the trigger of LTM2 is that current RS itself
  { ces := [truncatedL1], holds := fun x => (x.isOn "reporting for the event LTM2" || (x.vals "Type").any (· ≤ 1)) && (!x.m.has "reportCurrentBeam" || x.has "RSRPserving") }]

/-! ## What the receiver ignores, maps and applies -/

/-- A field that its receiver ignores: nothing is taken from it about the things for which `when` holds.
From: 38.321 6.1.3 -/
structure CeIgnored where
  ces : List String
  what : String
  when : CeSeen → String → Bool

/-- The list configured under this name lacks the number. -/
def lacks (x : CeSeen) (parameter about : String) : Bool := (listParam x.m parameter "").any fun l => !(l.map toString).contains about
/-- The list has this many things or fewer: the one of rank `about` is not there. -/
def beyond (x : CeSeen) (parameter about : String) : Bool := (listParam x.m parameter "").any fun l => !((List.range l.length).map toString).contains about
def scellsConfigured := "SCellIndex of the SCells configured"
def triggerStates := "aperiodicTriggerStateList"
def spatialRelations := "PUCCH-SpatialRelationInfoIds configured"
def slGrantsConfigured := "indices of the sidelink configured grants type 2"
def updatedTogether := "ServCellIndex of the cells updated together with the cell"
/-- The cells of the list of simultaneous update with the cell of the MAC CE, itself included. -/
def togetherWith (x : CeSeen) (cell : Nat) : List Int := (listParam x.m updatedTogether (toString cell)).getD []
def numericOf (s : String) : Nat := s.toList.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

def ignoredRows : List CeIgnored := [
  -- 6.1.3.10, 6.1.3.55, 6.1.3.88: the bit of an SCell that is not configured
  ⟨["SCell Activation/Deactivation (one octet)", "SCell Activation/Deactivation (four octets)", "Enhanced SCell Activation/Deactivation (one octet Ci)", "Enhanced SCell Activation/Deactivation (four octets Ci)"], "order for the SCell with this SCellIndex", fun x i => lacks x scellsConfigured i⟩,
  ⟨["On-demand SSB Activation/Deactivation (one octet Ci)", "On-demand SSB Activation/Deactivation (four octets Ci)"], "order for the on-demand SSB of the SCell with this SCellIndex", fun x i => lacks x scellsConfigured i⟩,
  -- 6.1.3.13: the bit of no trigger state
  ⟨["Aperiodic CSI Trigger State Subselection"], "choice of the trigger state at this place of aperiodicTriggerStateList, from 0", fun x i => beyond x triggerStates i⟩,
  -- 6.1.3.14: the bit of no TCI state; the BWP for a set of cells; the CORESET pool without coresetPoolIndex or for a list of several cells
  ⟨["TCI States Activation/Deactivation for UE-specific PDSCH"], "order for the TCI state with this TCI-StateId", fun x i => lacks x pdschStates i⟩,
  ⟨["TCI States Activation/Deactivation for UE-specific PDSCH"], "DCI bandwidth part indicator codepoint of the DL BWP concerned", fun x _ => (togetherWith x (x.val "Serving Cell ID")).length > 1⟩,
  ⟨["TCI States Activation/Deactivation for UE-specific PDSCH"], "coresetPoolIndex that the MAC CE is for", fun x _ => x.isOn "without coresetPoolIndex for any CORESET" || (togetherWith x (x.val "Serving Cell ID")).length > 1⟩,
  -- 6.1.3.16, 6.1.3.80: the bit of no report configuration, or of no sub-configuration
  ⟨["SP CSI reporting on PUCCH Activation/Deactivation", "Enhanced SP CSI reporting on PUCCH Activation/Deactivation"], "order for the SP CSI report configuration", fun _ i => i == ""⟩,
  ⟨["Enhanced SP CSI reporting on PUCCH Activation/Deactivation"], subReportOrder, fun x i => (x.m.knows "number of sub-configurations of the report configuration" (beforeComma i)).any fun n => n ≤ (numericOf (afterComma i) : Int)⟩,
  -- 6.1.3.18: the bit of no spatial relation
  ⟨["PUCCH spatial relation Activation/Deactivation"], "order for the spatial relation with this PUCCH-SpatialRelationInfoId", fun x i => lacks x spatialRelations i⟩,
  -- 6.1.3.26, 6.1.3.59: A/D for an aperiodic set
  ⟨["Enhanced SP/AP SRS Spatial Relation Indication", "SP/AP SRS TCI State Indication"], "order for the indicated resource set", fun x _ => x.isOn cwAperiodic⟩,
  -- 6.1.3.26, 6.1.3.29, 6.1.3.59, 6.1.3.60: with C at 0, the cell and the BWP of each resource or TCI state
  ⟨["Enhanced SP/AP SRS Spatial Relation Indication", "Serving Cell Set based SRS Spatial Relation Indication"], "ServCellIndex of the cell of the relation resource, by rank", fun x _ => x.val "C" == 0⟩,
  ⟨["Enhanced SP/AP SRS Spatial Relation Indication", "Serving Cell Set based SRS Spatial Relation Indication"], "bandwidth part indicator codepoint of the relation resource, by rank", fun x _ => x.val "C" == 0⟩,
  ⟨["SP/AP SRS TCI State Indication"], "ServCellIndex of the cell of the TCI state, by rank", fun x _ => x.val "C" == 0⟩,
  ⟨["SP/AP SRS TCI State Indication"], "bandwidth part indicator codepoint of the TCI state, by rank", fun x _ => x.val "C" == 0⟩,
  ⟨["Serving Cell Set based SRS TCI State Indication"], "ServCellIndex of the cell of the TCI state, by rank", fun x i => ((x.vals "C")[numericOf i]?) == some 0⟩,
  ⟨["Serving Cell Set based SRS TCI State Indication"], "bandwidth part indicator codepoint of the TCI state, by rank", fun x i => ((x.vals "C")[numericOf i]?) == some 0⟩,
  -- 6.1.3.34: the bit of no configured grant
  ⟨["Sidelink Configured Grant Confirmation"], "confirmation for the sidelink configured grant with this index", fun x i => lacks x slGrantsConfigured i⟩,
  -- 6.1.3.54: RT when sl-DetermineResourceType is uea
  ⟨["Sidelink Inter-UE Coordination Request", "Enhanced Sidelink Inter-UE Coordination Request"], "codepoint of the SCI format 2-C field Resource set type, by rank", fun x _ => x.isOn "sl-DetermineResourceType set to uea"⟩,
  -- 6.1.3.64, 6.1.3.65: the places after the last beam or slot
  ⟨["Desired IAB-MT PSD range"], "identity of the IAB-MT beam, by rank", fun x i => numericOf i ≥ x.val "Number of IAB-MT UL beams"⟩,
  ⟨["Timing Case Indication"], "timing mode of the slot of this rank in slotList", fun x i => (x.m.knows "size of slotList" "").any fun n => n ≤ (numericOf i : Int)⟩,
  -- 6.1.3.75, 6.1.3.75a: the PRACH mask with a repetition number
  ⟨["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], "PRACH mask index of the contention-free Random Access resources", fun x _ => x.val "Repetition number" != 0⟩]

def reservedBit := "a reserved bit"
/-- The deed takes what this MAC CE wants ignored. -/
def takesIgnored {k : String} (x : Answer k) (d : Act) : Bool := ignoredRows.any fun r => r.ces.contains x.act.name && r.what == d.name && r.when x.ce d.about

def mapsToCodepoint (state : String) (codepoint : Int) : Act := { verb := "maps to the codepoint of the DCI field", name := state, numbers := [codepoint] }
/-- What is mapped to which codepoint of the DCI field: the things at 1 in order, from the codepoint 1 for the trigger states, from 0 for the TCI states. In the MAC CEs with one or two TCI states to a codepoint, the codepoints in order of their first TCI state; a TCI state is named by its rank among the fields. -/
def codepointsOf (x : CeSeen) : List (String × Int) :=
  if x.name == "Aperiodic CSI Trigger State Subselection" then ((x.setBits "T").zipIdx).map fun (i, k) => (i, (k : Int) + 1)
  else if x.name == "TCI States Activation/Deactivation for UE-specific PDSCH" then ((x.setBits "T").zipIdx).map fun (i, k) => (i, (k : Int))
  else if x.name == "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH" then
    ((((x.groups "C").map fun g => (g.filter (·.name == "TCI state ID")).length).zipIdx).flatMap fun (n, k) => List.replicate n (k : Int)).zipIdx.map fun (k, i) => (toString i, k)
  else if x.has "P" && x.has "D/U" then (((bitsOf x.g "P").flatMap fun (i, two) => List.replicate (if two then 2 else 1) (i : Int)).take (x.vals "TCI state ID").length).zipIdx.map fun (k, i) => (toString i, k)
  else []
def codepointCes : List String := ["Aperiodic CSI Trigger State Subselection", "TCI States Activation/Deactivation for UE-specific PDSCH", "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH", "Unified TCI States Activation/Deactivation", "Candidate Cell TCI States Activation/Deactivation"]

def appliesCeTo (cell : Int) : Act := { verb := "applies the MAC CE to the Serving Cell", numbers := [cell] }
/-- The MAC CEs that are for all the cells of a list of simultaneous update when their cell is in one. -/
def togetherCes : List String := ["TCI States Activation/Deactivation for UE-specific PDSCH", "TCI State Indication for UE-specific PDCCH", "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH", "Serving Cell Set based SRS Spatial Relation Indication", "Enhanced TCI States Indication for UE-specific PDCCH",
  "Unified TCI States Activation/Deactivation", "Serving Cell Set based SRS TCI State Indication", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States", "Cross-RRH TCI State Indication for UE-specific PDCCH"]
def cellOfCe (x : CeSeen) : Nat := if x.has "SRS Resource's Cell ID" then x.val "SRS Resource's Cell ID" else x.val "Serving Cell ID"

/-- The MAC CEs for which each PUCCH resource stands for its whole group. -/
def groupCes : List String := ["Enhanced PUCCH Spatial Relation Activation/Deactivation", "PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition", "PUCCH Power Control Set Update for multiple TRP PUCCH repetition"]
def groupMembers := "PUCCH resources of the group of the PUCCH resource"
def appliesToPucch (resource : Int) : Act := { verb := "applies the MAC CE to the PUCCH resource", numbers := [resource] }

/-! ## Rules -/

/-- A field that is reserved in the configuration at hand is set to 0: TI without two TAGs, the channel access of the MSGB feedback without shared spectrum, BT of an LCG that is not reported, L without LTM report configurations, T of a PUSCH pathloss update without two SRS resource sets, the CORESET pool without two pools, the UL BWP of joint TCI states,
the first bit of an uplink TCI state and of an SSB or SRS index, C of a positioning activation that gives no cell, C of an NCR deactivation, the bits of contention-free resources that are not given, a bit F of no QoS flow, E of an E-UTRA cell, and S of no Serving Cell. -/
abbrev ceReservedFieldsZero : Rule (Answer "ceReservedFieldsZero") where
  sources := [⟨"38.321", "6.1.3.1"⟩, ⟨"38.321", "6.1.3.4a"⟩, ⟨"38.321", "6.1.3.4b"⟩, ⟨"38.321", "6.1.3.16"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.28"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.43"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.59"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.61"⟩, ⟨"38.321", "6.1.3.67"⟩, ⟨"38.321", "6.1.3.68"⟩, ⟨"38.321", "6.1.3.71"⟩, ⟨"38.321", "6.1.3.75a"⟩, ⟨"38.321", "6.1.3.79"⟩, ⟨"38.321", "6.1.3.83"⟩, ⟨"38.321", "6.1.3.85"⟩, ⟨"38.321", "6.1.3.86"⟩, ⟨"38.321", "6.2.3"⟩, ⟨"38.321", "6.2.3a"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (asked reservedRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked reservedRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "Absolute Timing Advance Command" [0x00, 0x20]) []
  broken := answer _ (writesCe "Absolute Timing Advance Command" [0x10, 0x20]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceReservedFieldsZero.watch : Watch ceReservedFieldsZero where read := look (answeringAll "ceReservedFieldsZero" (isCeWritten))

/-- A node writes no value that is reserved or without meaning: Buffer Size 255 of the 8-bit table that is not refined, a bit rate index after the last rate, more than 4 guard symbols in Case-1, a power adjustment 11111, an offset above 10 dB or a maximum above 50 dBm of a PSD range, a pathloss offset above 60 dB, a PRACH mask index from 11 on,
a beam type, a timing mode or a resource configuration that the text does not define; for an air-to-ground UE in FR1 the Timing Advance is from 1 to 56 symbols, and T_offset,2 is from -3072 to 1023. -/
abbrev ceUnusedValuesLeft : Rule (Answer "ceUnusedValuesLeft") where
  sources := [⟨"38.321", "6.1.3.1"⟩, ⟨"38.321", "6.1.3.20"⟩, ⟨"38.321", "6.1.3.22"⟩, ⟨"38.321", "6.1.3.33"⟩, ⟨"38.321", "6.1.3.38"⟩, ⟨"38.321", "6.1.3.56"⟩, ⟨"38.321", "6.1.3.61"⟩, ⟨"38.321", "6.1.3.63"⟩, ⟨"38.321", "6.1.3.64"⟩, ⟨"38.321", "6.1.3.65"⟩, ⟨"38.321", "6.1.3.72"⟩, ⟨"38.321", "6.1.3.85"⟩, ⟨"38.321", "6.1.3.86"⟩, ⟨"38.321", "7.4"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (asked unusedRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked unusedRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "Long BSR" [1, 254]) []
  broken := answer _ (writesCe "Long BSR" [1, 255]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceUnusedValuesLeft.watch : Watch ceUnusedValuesLeft where read := look (answeringAll "ceUnusedValuesLeft" (isCeWritten))

/-- The activation of a semi-persistent positioning SRS for a UE in RRC_INACTIVE should give no spatial relation by an NZP CSI-RS resource (F0 = 00), and a cell switch command should not give the Random Access preamble 0 as the contention-free one. -/
abbrev ceValuesAvoided : Rule (Answer "ceValuesAvoided") where
  sources := [⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.75"⟩, ⟨"38.321", "6.1.3.75a"⟩]
  strength := .should
  actors := ["gNB"]
  applies x := (asked avoidedRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked avoidedRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "LTM Cell Switch Command" [0x80, 0x00, 0x05, 0x04, 0x10, 0x00]) []
  broken := answer _ (writesCe "LTM Cell Switch Command" [0x80, 0x00, 0x05, 0x00, 0x10, 0x00]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceValuesAvoided.watch : Watch ceValuesAvoided where read := look (answeringAll "ceValuesAvoided" (isCeWritten))

/-- A MAC CE names as many things as its clause allows, the right ones and in the right order: 63 trigger states at most; 8 TCI states or codepoints for the PDSCH, 16 unified, joint or candidate ones, 32 separate ones, of one PCI at most besides that of the Serving Cell; a codepoint with P at 1 has a downlink and an uplink TCI state;
the TCI state of the CORESET 0 is among the first 64 of the PDSCH, that of another CORESET among its own; one PUCCH spatial relation active at a time, and one PUCCH resource of each group; a TCI state, a spatial relation, a timing mode or a beam index for each resource, slot or beam of the list concerned; 16 spatial relations at most in an aggregated activation, and only positioning SRS resources for RRC_INACTIVE;
the cell of a set-based indication belongs to a list of simultaneous update; the TAG 0 is the one with the SpCell; a flag that announces beams has one at least; and the sidelink buffer sizes come by decreasing priority of the highest sidelink logical channel with data, whatever the destination. -/
abbrev ceCountsAndOrder : Rule (Answer "ceCountsAndOrder") where
  sources := [⟨"38.321", "6.1.3.4"⟩, ⟨"38.321", "6.1.3.12"⟩, ⟨"38.321", "6.1.3.12a"⟩, ⟨"38.321", "6.1.3.13"⟩, ⟨"38.321", "6.1.3.14"⟩, ⟨"38.321", "6.1.3.15"⟩, ⟨"38.321", "6.1.3.17"⟩, ⟨"38.321", "6.1.3.18"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.25"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.33"⟩, ⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.44"⟩, ⟨"38.321", "6.1.3.45"⟩, ⟨"38.321", "6.1.3.46"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.59"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.61"⟩, ⟨"38.321", "6.1.3.63"⟩, ⟨"38.321", "6.1.3.64"⟩, ⟨"38.321", "6.1.3.65"⟩, ⟨"38.321", "6.1.3.68"⟩, ⟨"38.321", "6.1.3.70"⟩, ⟨"38.321", "6.1.3.71"⟩, ⟨"38.321", "6.1.3.76"⟩, ⟨"38.321", "6.1.3.77"⟩, ⟨"38.321", "6.1.3.83"⟩, ⟨"38.321", "6.1.3.87"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (asked countRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked countRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "PUCCH spatial relation Activation/Deactivation" [0x04, 0x01, 0x04]) []
  broken := answer _ (writesCe "PUCCH spatial relation Activation/Deactivation" [0x04, 0x01, 0x05]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceCountsAndOrder.watch : Watch ceCountsAndOrder where read := look (answeringAll "ceCountsAndOrder" (isCeWritten))

/-- A Buffer Size is the level of the amount of data of its LCG, after the MAC PDU is built, in the table of its format: Table 6.1.3.1-1 for 5 bits; Table 6.1.3.1-2 for 8 bits; in a Refined Long BSR and in a delay status report, Table 6.1.3.1-3 for an LCG with additionalBS-TableAllowed whose amount is above 4751 bytes and not above 750000, and then BT is 1, otherwise 0.
The sizes of a report with a bitmap come in increasing order of LCG, and a pre-emptive report counts the data expected, not those already there. A delay status report has every LCG with a pending DSR; its remaining time is in whole ms, rounded down, 0 for an empty buffer and 0 in the Multiple Entry DSR when the first threshold has only control PDUs and retransmissions.
A recommended or desired bit rate has the index of its table, with X at 1 when the multiplier is counted, and index 0 when nothing new is recommended; a bit rate of the UL Rate Control has the level of its own table, the flows in increasing order. -/
abbrev ceSizesAndRates : Rule (Answer "ceSizesAndRates") where
  sources := [⟨"38.321", "6.1.3.1"⟩, ⟨"38.321", "6.1.3.20"⟩, ⟨"38.321", "6.1.3.33"⟩, ⟨"38.321", "6.1.3.72"⟩, ⟨"38.321", "6.1.3.86"⟩]
  strength := .must
  actors := ["UE", "IAB-MT", "gNB"]
  applies x := (asked sizeRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked sizeRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "Refined Long BSR" [0x03, 0x02, 0x01, 0x00]) [] { facts := [configured "additionalBS-TableAllowed" [] "1", known amountOf 7 "0", known amountOf 4800 "1"] }
  broken := answer _ (writesCe "Refined Long BSR" [0x03, 0x00, 0x01, 0x60]) [] { facts := [configured "additionalBS-TableAllowed" [] "1", known amountOf 7 "0", known amountOf 4800 "1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceSizesAndRates.watch : Watch ceSizesAndRates where read := look (answeringAll "ceSizesAndRates" (isCeWritten))

/-- In a Multiple Entry DSR, the entries of one LCG should follow each other by increasing value of their reporting thresholds. -/
abbrev dsrThresholdsInOrder : Rule (Answer "dsrThresholdsInOrder") where
  sources := [⟨"38.321", "6.1.3.72"⟩]
  strength := .should
  actors := ["UE"]
  applies x := (asked dsrOrderRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked dsrOrderRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "Multiple Entry DSR" [0x01, 0x43, 0x01, 0x05, 0x01]) [] { facts := [known dsrThresholdOf 10 "0,1", known dsrThresholdOf 20 "0,2"] }
  broken := answer _ (writesCe "Multiple Entry DSR" [0x01, 0x43, 0x01, 0x05, 0x01]) [] { facts := [known dsrThresholdOf 20 "0,1", known dsrThresholdOf 10 "0,2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dsrThresholdsInOrder.watch : Watch dsrThresholdsInOrder where read := look (answeringAll "dsrThresholdsInOrder" (isCeWritten))

/-- The Refined Long BSR is chosen for the data that Table 6.1.3.1-3 covers, and the table starts above 4751 bytes and ends at 750000: a Regular, Periodic or Padding BSR with this format has an LCG configured with additionalBS-TableAllowed whose amount of data is between these two bounds.
An amount of 4751 bytes or less, or above 750000, is no reason for this format. The rules regularBsrFormat and paddingBsrFormat leave what is within the table to a fact; this one gives the bounds. -/
abbrev refinedBsrWithinTable : Rule (Answer "refinedBsrWithinTable") where
  sources := [⟨"38.321", "5.4.5"⟩, ⟨"38.321", "6.1.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = "Refined Long BSR" ∧ (x.ce.ones "LCG").all (fun g => (x.m.knows amountOf (toString g)).isSome) = true
  demands x := (x.ce.ones "LCG").any (fun g => (x.m.knows amountOf (toString g)).any (refinedUsed x.m (toString g))) = true
  respected := answer _ (writesCe "Refined Long BSR" [0x01, 0x01, 0x00]) [] { facts := [configured "additionalBS-TableAllowed" [] "0", known amountOf 5000 "0"] }
  broken := answer _ (writesCe "Refined Long BSR" [0x01, 0x01, 0x00]) [] { facts := [configured "additionalBS-TableAllowed" [] "0", known amountOf 4000 "0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refinedBsrWithinTable.watch : Watch refinedBsrWithinTable where read := look (answeringAll "refinedBsrWithinTable" (isCeWritten))

/-- In a power headroom report the entries are, in order, of the SpCell of the other MAC entity when its Type 2 PH is configured, of the PCell, then of the cells whose bit C is 1 by ServCellIndex. Each has the levels of its power headroom and P_CMAX, the first before the second when there are two, and V at 0 for a real transmission, at 1 for a reference format.
P is, with mpe-Reporting-FR2 on FR2, 0 for an applied P-MPR below P-MPR_00 and 1 otherwise; else it tells a power backoff by power management, 1 when P_CMAX would be another without it. The two bits before P_CMAX are the index of the P-MPR with mpe-Reporting-FR2 on FR2 and P at 1; in the two first formats, the index of the delta power class with dpc-Reporting-FR1 on FR1, 0 when its criteria are not met; else they are 0.
The bit of the band combination is 0 unless dpc-Reporting-FR1 is configured and a DPC is not 0; the P, MPE and resource of each candidate beam follow mpe-Reporting-FR2-r17 in the same way; and E tells for each cell, the PCell first, whether a P_CMAX for an assumed PUSCH follows. -/
abbrev phrFieldsAsKnown : Rule (Answer "phrFieldsAsKnown") where
  sources := [⟨"38.321", "6.1.3.8"⟩, ⟨"38.321", "6.1.3.9"⟩, ⟨"38.321", "6.1.3.48"⟩, ⟨"38.321", "6.1.3.49"⟩, ⟨"38.321", "6.1.3.50"⟩, ⟨"38.321", "6.1.3.51"⟩, ⟨"38.321", "6.1.3.78"⟩, ⟨"38.321", "6.1.3.79"⟩, ⟨"38.321", "6.1.3.81"⟩, ⟨"38.321", "6.1.3.82"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (asked headroomRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked headroomRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "Single Entry PHR" [0xa0, 0x94]) [] { facts := [configured mpeFr2, onFr2 "PCell", fact appliedPmpr "P-MPR_00 or more" "PCell", known pmprIndex 2 "PCell", known phLevel 32 "PCell"] }
  broken := answer _ (writesCe "Single Entry PHR" [0x20, 0x94]) [] { facts := [configured mpeFr2, onFr2 "PCell", fact appliedPmpr "P-MPR_00 or more" "PCell", known pmprIndex 2 "PCell", known phLevel 32 "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def phrFieldsAsKnown.watch : Watch phrFieldsAsKnown where read := look (answeringAll "phrFieldsAsKnown" (isCeWritten))

/-- In a beam failure report the octets with AC are of the cells in order: the SpCell with two BFD-RS sets first, then the SCells by ServCellIndex; in a truncated enhanced report, one octet of every SCell before any second one. AC is 1 when a candidate beam of the cell or of the set is above rsrp-ThresholdBFR and 0 when none is, and the Candidate RS ID is the place of one of those candidates in the list.
ID names the failed BFD-RS set, 0 for the first and 1 for the second; it is 0 for a cell without two sets, and the two octets of one cell are for its two sets. -/
abbrev bfrOctetsAsKnown : Rule (Answer "bfrOctetsAsKnown") where
  sources := [⟨"38.321", "6.1.3.23"⟩, ⟨"38.321", "6.1.3.43"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (asked beamFailureRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked beamFailureRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "BFR (one octet Ci)" [0x04, 0x83]) [] { facts := [configured candidatesAbove [3, 5] "2"] }
  broken := answer _ (writesCe "BFR (one octet Ci)" [0x04, 0x84]) [] { facts := [configured candidatesAbove [3, 5] "2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bfrOctetsAsKnown.watch : Watch bfrOctetsAsKnown where read := look (answeringAll "bfrOctetsAsKnown" (isCeWritten))

/-- A report with a bitmap of Serving Cells uses the form of one octet when the highest ServCellIndex that counts is below 8, and the form of four octets otherwise. What counts is a Serving Cell with configured uplink for a power headroom report, an SCell with beam failure detected and its candidates evaluated for a beam failure report, and a Serving Cell with consistent LBT failure for an LBT failure report.
A truncated beam failure report also uses one octet when it is to tell the SpCell and the form of four octets does not fit in the resources with its subheader. -/
abbrev ceBitmapLength : Rule (Answer "ceBitmapLength") where
  sources := [⟨"38.321", "6.1.3.9"⟩, ⟨"38.321", "6.1.3.23"⟩, ⟨"38.321", "6.1.3.30"⟩, ⟨"38.321", "6.1.3.43"⟩, ⟨"38.321", "6.1.3.51"⟩, ⟨"38.321", "6.1.3.79"⟩, ⟨"38.321", "6.1.3.82"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (asked formRows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked formRows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "LBT failure (one octet)" [0x20]) [] { facts := [known highestLbt 5] }
  broken := answer _ (writesCe "LBT failure (four octets)" [0x20, 0, 0, 0]) [] { facts := [known highestLbt 5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceBitmapLength.watch : Watch ceBitmapLength where read := look (answeringAll "ceBitmapLength" (isCeWritten))

/-- An event triggered L1 measurement report, truncated or not, has maxNumberOfReportedBeams beams at most, one less when it also has the current RS of the serving cell; its first RS has the best measured result of those it lists, each has its type, and the type of an RS in none of the three lists is there only with allowReportAnyBeam.
When it cannot take every RS of a type, it takes those with the best results; a truncated report takes the types in the order entering, leaving, reported before, none. -/
abbrev l1ReportContents : Rule (Answer "l1ReportContents") where
  sources := [⟨"38.321", "6.1.3.84"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (asked l1Rows x.ce).isEmpty = false
  demands x := ∀ r ∈ asked l1Rows x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "Event Triggered L1 Measurement Report" [0x04, 0x01, 0x10, 0x00, 0x40]) [] { facts := [configured mostBeams [2], known resultOfRs 50 "2", known resultOfRs 40 "4"] }
  broken := answer _ (writesCe "Event Triggered L1 Measurement Report" [0x04, 0x01, 0x10, 0x00, 0x40]) [] { facts := [configured mostBeams [2], known resultOfRs 50 "2", known resultOfRs 60 "4"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1ReportContents.watch : Watch l1ReportContents where read := look (answeringAll "l1ReportContents" (isCeWritten))

/-- A truncated event triggered L1 measurement report should have its report ID, at least one RS that triggered it with its measured quantity, and, when reportCurrentBeam is configured, the current RS of the serving cell with its measured quantity. -/
abbrev l1TruncatedLeast : Rule (Answer "l1TruncatedLeast") where
  sources := [⟨"38.321", "6.1.3.84"⟩]
  strength := .should
  actors := ["UE"]
  applies x := (asked l1Should x.ce).isEmpty = false
  demands x := ∀ r ∈ asked l1Should x.ce, r.holds x.ce = true
  respected := answer _ (writesCe "Truncated Event Triggered L1 Measurement Report" [0x04, 0x01, 0x10]) []
  broken := answer _ (writesCe "Truncated Event Triggered L1 Measurement Report" [0x06, 0x01, 0x10]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def l1TruncatedLeast.watch : Watch l1TruncatedLeast where read := look (answeringAll "l1TruncatedLeast" (isCeWritten))

/-- A receiver takes nothing from a field that it is told to ignore: the bit of an SCell, trigger state, TCI state, report configuration, spatial relation or configured grant that is not configured; the order to activate an aperiodic SRS set; the cell and BWP of each resource when C is 0; for a list of cells updated together, the BWP and the CORESET pool, the latter also without coresetPoolIndex;
the resource set type when the UE that receives the request chooses it; the beam or the timing mode of a place after the last one; and the PRACH mask when a repetition number is given. -/
abbrev ceFieldsIgnored : Rule (Answer "ceFieldsIgnored") where
  sources := [⟨"38.321", "6.1.3.10"⟩, ⟨"38.321", "6.1.3.13"⟩, ⟨"38.321", "6.1.3.14"⟩, ⟨"38.321", "6.1.3.16"⟩, ⟨"38.321", "6.1.3.18"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.34"⟩, ⟨"38.321", "6.1.3.54"⟩, ⟨"38.321", "6.1.3.55"⟩, ⟨"38.321", "6.1.3.59"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.64"⟩, ⟨"38.321", "6.1.3.65"⟩, ⟨"38.321", "6.1.3.75"⟩, ⟨"38.321", "6.1.3.75a"⟩, ⟨"38.321", "6.1.3.80"⟩, ⟨"38.321", "6.1.3.88"⟩]
  strength := .must
  actors := ["UE", "gNB", "IAB-MT"]
  applies x := x.did.any (takesIgnored x) = true ∨ x.omitted.any (takesIgnored x) = true
  demands x := x.did.any (takesIgnored x) = false
  respected := answer _ (readsCe "SCell Activation/Deactivation (one octet)" [0x22]) [takesWord "order for the SCell with this SCellIndex" "activate" "1"] { facts := [configured scellsConfigured [1]] } [takesWord "order for the SCell with this SCellIndex" "activate" "5"]
  broken := answer _ (readsCe "SCell Activation/Deactivation (one octet)" [0x22]) [takesWord "order for the SCell with this SCellIndex" "activate" "5"] { facts := [configured scellsConfigured [1]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceFieldsIgnored.watch : Watch ceFieldsIgnored where read := look (answeringAll "ceFieldsIgnored" (isCeRead))

/-- A UE should ignore the BWP of the positioning SRS resource set when the command is for RRC_INACTIVE with the SRS configured outside the initial BWP, or when the SRS is configured for Tx frequency hopping. -/
abbrev positioningBwpIgnored : Rule (Answer "positioningBwpIgnored") where
  sources := [⟨"38.321", "6.1.3.36"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.act.name = "SP Positioning SRS Activation/Deactivation" ∧ ((x.m.is (fact inactiveUe) && x.m.is (fact "with the positioning SRS outside the initial BWP")) || x.m.is (fact "with the positioning SRS configured for Tx frequency hopping")) = true
  demands x := x.did.any (fun d => d.verb == "takes from the MAC CE" && d.name == "DCI bandwidth part indicator codepoint of the UL BWP concerned") = false
  respected := answer _ (readsCe "SP Positioning SRS Activation/Deactivation" [0x05, 0x02]) [takesNumber "SRS-PosResourceSetId of the set" 2] { facts := [fact "with the positioning SRS configured for Tx frequency hopping"] }
  broken := answer _ (readsCe "SP Positioning SRS Activation/Deactivation" [0x05, 0x02]) [takesNumber "DCI bandwidth part indicator codepoint of the UL BWP concerned" 1] { facts := [fact "with the positioning SRS configured for Tx frequency hopping"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def positioningBwpIgnored.watch : Watch positioningBwpIgnored where read := look (answeringAll "positioningBwpIgnored" (isCeRead))

/-- A MAC entity takes nothing from the reserved bits of a downlink MAC PDU, whatever their value. -/
abbrev reservedBitsIgnored : Rule (Answer "reservedBitsIgnored") where
  sources := [⟨"38.321", "6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.act.name ≠ ""
  demands x := x.did.any (fun d => d.verb == "takes from the MAC CE" && d.name == reservedBit) = false
  respected := answer _ (readsCe "Absolute Timing Advance Command" [0x80, 0x10]) [takesNumber "index T_A of the timing adjustment to apply" 16]
  broken := answer _ (readsCe "Absolute Timing Advance Command" [0x80, 0x10]) [takesNumber reservedBit 1]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reservedBitsIgnored.watch : Watch reservedBitsIgnored where read := look (answeringAll "reservedBitsIgnored" (isCeRead))

/-- A selected trigger state or an activated TCI state is mapped to the codepoint of the DCI field that its place gives among those selected: the trigger states from the codepoint 1, the TCI states from the codepoint 0. Where a codepoint may have two TCI states, both have the codepoint of their pair. A state whose bit is 0 is mapped to none. -/
abbrev codepointsByOrder : Rule (Answer "codepointsByOrder") where
  sources := [⟨"38.321", "6.1.3.13"⟩, ⟨"38.321", "6.1.3.14"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.76"⟩]
  strength := .must
  actors := ["UE"]
  applies x := codepointCes.contains x.act.name = true ∧ (x.did ++ x.omitted).any (·.verb == "maps to the codepoint of the DCI field") = true
  demands x := (∀ p ∈ codepointsOf x.ce, x.fulfils (mapsToCodepoint p.1 p.2) = true) ∧ ∀ d ∈ x.did, d.verb = "maps to the codepoint of the DCI field" → (codepointsOf x.ce).any (fun p => p.1 == d.name && d.numbers == [p.2]) = true
  respected := answer _ (readsCe "Aperiodic CSI Trigger State Subselection" [0x04, 0x0a]) [mapsToCodepoint "1" 1, mapsToCodepoint "3" 2]
  broken := answer _ (readsCe "Aperiodic CSI Trigger State Subselection" [0x04, 0x0a]) [mapsToCodepoint "1" 0, mapsToCodepoint "3" 1]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def codepointsByOrder.watch : Watch codepointsByOrder where read := look (answeringAll "codepointsByOrder" (isCeRead))

/-- The codepoint numbers of the enhanced unified TCI states, by rank of the TCI state: each bit at 1 has one, two bits to a codepoint for joint TCI states, four for separate ones. -/
def codepointPairs (x : CeSeen) : List (String × Nat) := let c : List Nat := (x.ones "FJ").map (· / 2) ++ (x.ones "FS").map (· / 4); ((List.range c.length).map toString).zip c
/-- Two TCI states have the same codepoint when their pairs are the same, and a greater one when the pair is a later one. -/
def samePairs (pairs : List (String × Nat)) (did : List Act) : Bool :=
  let l := did.filterMap fun d => if d.verb == "maps to the codepoint of the DCI field" then (pairs.find? (·.1 == d.name)).bind fun p => d.num.map fun n => (p.2, n) else none
  l.all fun a => l.all fun b => (a.1 != b.1 || a.2 == b.2) && (!decide (a.1 < b.1) || decide (a.2 < b.2))
/-- The TCI states that an enhanced unified activation gives for one codepoint are mapped to one and the same codepoint of the DCI field, and those of a later codepoint to a later one. Whether the first codepoint number of the figure is the value 0 or the value 1 is not said, and nothing is demanded about it. -/
abbrev codepointsOfPairs : Rule (Answer "codepointsOfPairs") where
  sources := [⟨"38.321", "6.1.3.70"⟩, ⟨"38.321", "6.1.3.71"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.ce.has "FJ" || x.ce.has "FS") = true ∧ x.did.any (·.verb == "maps to the codepoint of the DCI field") = true
  demands x := samePairs (codepointPairs x.ce) x.did = true
  respected := answer _ (readsCe "Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States" [0x08, 0xe0, 0, 1, 2, 3]) [mapsToCodepoint "0" 0, mapsToCodepoint "1" 0, mapsToCodepoint "2" 1]
  broken := answer _ (readsCe "Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States" [0x08, 0xe0, 0, 1, 2, 3]) [mapsToCodepoint "0" 0, mapsToCodepoint "1" 1, mapsToCodepoint "2" 2]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def codepointsOfPairs.watch : Watch codepointsOfPairs where read := look (answeringAll "codepointsOfPairs" (isCeRead))

/-- A MAC CE about TCI states or spatial relations whose Serving Cell is in a list of cells updated together is applied to every cell of this list, and to no other; when the cell is in no such list, to this cell only. -/
abbrev ceForCellsTogether : Rule (Answer "ceForCellsTogether") where
  sources := [⟨"38.321", "6.1.3.14"⟩, ⟨"38.321", "6.1.3.15"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.44"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.70"⟩, ⟨"38.321", "6.1.3.71"⟩, ⟨"38.321", "6.1.3.77"⟩]
  strength := .must
  actors := ["UE"]
  applies x := togetherCes.contains x.act.name = true ∧ (x.did ++ x.omitted).any (·.verb == "applies the MAC CE to the Serving Cell") = true
  demands x := let cells := ((cellOfCe x.ce : Nat) : Int) :: togetherWith x.ce (cellOfCe x.ce); (∀ c ∈ cells, x.fulfils (appliesCeTo c) = true) ∧ ∀ d ∈ x.did, d.verb = "applies the MAC CE to the Serving Cell" → cells.any (fun c => d.numbers == [c]) = true
  respected := answer _ (readsCe "TCI State Indication for UE-specific PDCCH" [0x10, 0x85]) [appliesCeTo 2, appliesCeTo 3] { facts := [configured updatedTogether [2, 3] "2"] }
  broken := answer _ (readsCe "TCI State Indication for UE-specific PDCCH" [0x10, 0x85]) [appliesCeTo 2] { facts := [configured updatedTogether [2, 3] "2"] } [appliesCeTo 3]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceForCellsTogether.watch : Watch ceForCellsTogether where read := look (answeringAll "ceForCellsTogether" (isCeRead))

/-- A MAC CE that gives a spatial relation or a power control set to a PUCCH resource of a PUCCH resource group is applied to every PUCCH resource of this group. -/
abbrev ceForPucchGroup : Rule (Answer "ceForPucchGroup") where
  sources := [⟨"38.321", "6.1.3.25"⟩, ⟨"38.321", "6.1.3.45"⟩, ⟨"38.321", "6.1.3.46"⟩]
  strength := .must
  actors := ["UE"]
  applies x := groupCes.contains x.act.name = true ∧ (x.did ++ x.omitted).any (·.verb == "applies the MAC CE to the PUCCH resource") = true
  demands x := ∀ r ∈ x.ce.vals "PUCCH Resource ID", ∀ c ∈ (r : Int) :: (listParam x.m groupMembers (toString r)).getD [], x.fulfils (appliesToPucch c) = true
  respected := answer _ (readsCe "Enhanced PUCCH Spatial Relation Activation/Deactivation" [0x04, 0x01, 0x02]) [appliesToPucch 1, appliesToPucch 6] { facts := [configured groupMembers [1, 6] "1"] }
  broken := answer _ (readsCe "Enhanced PUCCH Spatial Relation Activation/Deactivation" [0x04, 0x01, 0x02]) [appliesToPucch 1] { facts := [configured groupMembers [1, 6] "1"] } [appliesToPucch 6]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceForPucchGroup.watch : Watch ceForPucchGroup where read := look (answeringAll "ceForPucchGroup" (isCeRead))

def ceValuesSubject : Subject where
  title := "MAC control elements: reserved values, counts, sizes, reports and what the receiver does with the fields"
  members := [⟨ceReservedFieldsZero.watch⟩, ⟨ceUnusedValuesLeft.watch⟩, ⟨ceValuesAvoided.watch⟩, ⟨ceCountsAndOrder.watch⟩, ⟨ceSizesAndRates.watch⟩, ⟨dsrThresholdsInOrder.watch⟩, ⟨refinedBsrWithinTable.watch⟩, ⟨phrFieldsAsKnown.watch⟩, ⟨bfrOctetsAsKnown.watch⟩, ⟨ceBitmapLength.watch⟩, ⟨l1ReportContents.watch⟩, ⟨l1TruncatedLeast.watch⟩, ⟨ceFieldsIgnored.watch⟩, ⟨positioningBwpIgnored.watch⟩, ⟨reservedBitsIgnored.watch⟩, ⟨codepointsByOrder.watch⟩, ⟨codepointsOfPairs.watch⟩, ⟨ceForCellsTogether.watch⟩, ⟨ceForPucchGroup.watch⟩]
  scenario := exhibit 1 ceReservedFieldsZero.respected .deed ++ exhibit 2 ceUnusedValuesLeft.respected .deed ++ exhibit 3 ceValuesAvoided.respected .deed ++ exhibit 4 ceCountsAndOrder.respected .deed ++ exhibit 5 ceSizesAndRates.respected .deed ++ exhibit 6 dsrThresholdsInOrder.respected .deed ++ exhibit 7 refinedBsrWithinTable.respected .deed ++ exhibit 8 phrFieldsAsKnown.respected .deed ++ exhibit 9 bfrOctetsAsKnown.respected .deed ++ exhibit 10 ceBitmapLength.respected .deed ++ exhibit 11 l1ReportContents.respected .deed ++ exhibit 12 l1TruncatedLeast.respected .deed ++ exhibit 13 ceFieldsIgnored.respected ++ exhibit 14 positioningBwpIgnored.respected ++ exhibit 15 reservedBitsIgnored.respected ++ exhibit 16 codepointsByOrder.respected ++ exhibit 17 codepointsOfPairs.respected ++ exhibit 18 ceForCellsTogether.respected ++ exhibit 19 ceForPucchGroup.respected
  together := Or.inr (by decide +kernel)

end FiveG.Mac
