import FiveG.Mac.CeValues

/-! The MAC PDUs and their subheaders (38.321 6.1.1, 6.1.2, 6.1.4, 6.1.5, 6.1.5a, 6.1.6, 6.2.1, 6.2.2, 6.2.2a, 6.2.4): a reader that cuts the octets of a MAC PDU into its subPDUs, and the rules on what it finds.

A node builds a MAC PDU: `buildsPdu channel octets block`, the channel being one of `"DL-SCH"`, `"MBS"` (a MAC PDU with the identities of the multicast MCCH and of the MBS broadcast), `"UL-SCH"`, `"SL-SCH"`, `"Random Access Response"`, `"MSGB"`, and the transparent ones `"PCH"`, `"BCH"`, `"DL-SCH with BCCH"`, `"SL-BCH"`. All the octets are there, padding included, so their number is the size of the transport block.
It writes the subheader of one thing: `writesSubheader channel kind what octets`, which tells what the thing is, as the octets of a subheader alone do not. -/
namespace FiveG.Mac

/-! ## Identities -/

/-- A code of an uplink CCCH: the bit LX, the LCID, the size of the SDU in bits, the kind of UE, and the repetitions that it asks for.
From: 38.321 6.2.1 -/
structure CcchCode where
  lx : Nat
  lcid : Nat
  bits : Nat
  ue : String
  pucch : Bool
  pdsch : Bool
deriving DecidableEq

/-- The MAC CEs with their identities: the channel, the MAC CE, its LCID, and its one-octet eLCID when the LCID is 34. -/
def ceIdentities : List (String × String × Nat × Option Nat) := [
  ("DL-SCH", "Recommended bit rate", 47, none),
  ("DL-SCH", "SP ZP CSI-RS Resource Set Activation/Deactivation", 48, none),
  ("DL-SCH", "PUCCH spatial relation Activation/Deactivation", 49, none),
  ("DL-SCH", "SP SRS Activation/Deactivation", 50, none),
  ("DL-SCH", "SP CSI reporting on PUCCH Activation/Deactivation", 51, none),
  ("DL-SCH", "TCI State Indication for UE-specific PDCCH", 52, none),
  ("DL-SCH", "TCI States Activation/Deactivation for UE-specific PDSCH", 53, none),
  ("DL-SCH", "Aperiodic CSI Trigger State Subselection", 54, none),
  ("DL-SCH", "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation", 55, none),
  ("DL-SCH", "Duplication Activation/Deactivation", 56, none),
  ("DL-SCH", "SCell Activation/Deactivation (four octets)", 57, none),
  ("DL-SCH", "SCell Activation/Deactivation (one octet)", 58, none),
  ("DL-SCH", "Long DRX Command", 59, none),
  ("DL-SCH", "DRX Command", 60, none),
  ("DL-SCH", "Timing Advance Command", 61, none),
  ("DL-SCH", "UE Contention Resolution Identity", 62, none),
  ("DL-SCH", "On-demand SSB Activation/Deactivation (one octet Ci)", 34, some 208),
  ("DL-SCH", "On-demand SSB Activation/Deactivation (four octets Ci)", 34, some 209),
  ("DL-SCH", "SP CLI Measurement Resource Set Activation/Deactivation", 34, some 210),
  ("DL-SCH", "UL Rate Control recommendation", 34, some 211),
  ("DL-SCH", "Pathloss Offset Update", 34, some 212),
  ("DL-SCH", "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell", 34, some 213),
  ("DL-SCH", "Enhanced LTM Cell Switch Command", 34, some 214),
  ("DL-SCH", "LTM Candidate Timing Advance Command", 34, some 215),
  ("DL-SCH", "Aggregated SP Positioning SRS Activation/Deactivation", 34, some 216),
  ("DL-SCH", "Enhanced SP CSI reporting on PUCCH Activation/Deactivation", 34, some 217),
  ("DL-SCH", "Cross-RRH TCI State Indication for UE-specific PDCCH", 34, some 218),
  ("DL-SCH", "LTM Cell Switch Command", 34, some 219),
  ("DL-SCH", "Candidate Cell TCI States Activation/Deactivation", 34, some 220),
  ("DL-SCH", "PSI-Based SDU Discard Activation/Deactivation", 34, some 221),
  ("DL-SCH", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States", 34, some 222),
  ("DL-SCH", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States", 34, some 223),
  ("DL-SCH", "NCR Access Link Beam Indication", 34, some 224),
  ("DL-SCH", "NCR Downlink Backhaul Link Beam Indication", 34, some 225),
  ("DL-SCH", "NCR Uplink Backhaul Link Beam Indication", 34, some 226),
  ("DL-SCH", "Serving Cell Set based SRS TCI State Indication", 34, some 227),
  ("DL-SCH", "SP/AP SRS TCI State Indication", 34, some 228),
  ("DL-SCH", "BFD-RS Indication", 34, some 229),
  ("DL-SCH", "Differential Koffset", 34, some 230),
  ("DL-SCH", "Enhanced SCell Activation/Deactivation (one octet Ci)", 34, some 231),
  ("DL-SCH", "Enhanced SCell Activation/Deactivation (four octets Ci)", 34, some 232),
  ("DL-SCH", "Unified TCI States Activation/Deactivation", 34, some 233),
  ("DL-SCH", "PUCCH Power Control Set Update for multiple TRP PUCCH repetition", 34, some 234),
  ("DL-SCH", "PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition", 34, some 235),
  ("DL-SCH", "Enhanced TCI States Indication for UE-specific PDCCH", 34, some 236),
  ("DL-SCH", "Positioning Measurement Gap Activation/Deactivation Command", 34, some 237),
  ("DL-SCH", "PPW Activation/Deactivation Command", 34, some 238),
  ("DL-SCH", "DL TX Power Adjustment", 34, some 239),
  ("DL-SCH", "Timing Case Indication", 34, some 240),
  ("DL-SCH", "Child IAB-DU Restricted Beam Indication", 34, some 241),
  ("DL-SCH", "Case-7 Timing advance offset", 34, some 242),
  ("DL-SCH", "Provided Guard Symbols for Case-6 timing", 34, some 243),
  ("DL-SCH", "Provided Guard Symbols for Case-7 timing", 34, some 244),
  ("DL-SCH", "Serving Cell Set based SRS Spatial Relation Indication", 34, some 245),
  ("DL-SCH", "PUSCH Pathloss Reference RS Update", 34, some 246),
  ("DL-SCH", "SRS Pathloss Reference RS Update", 34, some 247),
  ("DL-SCH", "Enhanced SP/AP SRS Spatial Relation Indication", 34, some 248),
  ("DL-SCH", "Enhanced PUCCH Spatial Relation Activation/Deactivation", 34, some 249),
  ("DL-SCH", "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH", 34, some 250),
  ("DL-SCH", "Duplication RLC Activation/Deactivation", 34, some 251),
  ("DL-SCH", "Absolute Timing Advance Command", 34, some 252),
  ("DL-SCH", "SP Positioning SRS Activation/Deactivation", 34, some 253),
  ("DL-SCH", "Provided Guard Symbols", 34, some 254),
  ("DL-SCH", "Timing Delta", 34, some 255),
  ("UL-SCH", "Truncated Enhanced BFR (one octet Ci)", 43, none),
  ("UL-SCH", "Timing Advance Report", 44, none),
  ("UL-SCH", "Truncated SL-BSR", 45, none),
  ("UL-SCH", "SL-BSR", 46, none),
  ("UL-SCH", "LBT failure (four octets)", 48, none),
  ("UL-SCH", "LBT failure (one octet)", 49, none),
  ("UL-SCH", "BFR (one octet Ci)", 50, none),
  ("UL-SCH", "Truncated BFR (one octet Ci)", 51, none),
  ("UL-SCH", "Recommended bit rate query", 53, none),
  ("UL-SCH", "Multiple Entry PHR (four octets Ci)", 54, none),
  ("UL-SCH", "Configured Grant Confirmation", 55, none),
  ("UL-SCH", "Multiple Entry PHR (one octet Ci)", 56, none),
  ("UL-SCH", "Single Entry PHR", 57, none),
  ("UL-SCH", "C-RNTI", 58, none),
  ("UL-SCH", "Short Truncated BSR", 59, none),
  ("UL-SCH", "Long Truncated BSR", 60, none),
  ("UL-SCH", "Short BSR", 61, none),
  ("UL-SCH", "Long BSR", 62, none),
  ("UL-SCH", "Multiple Entry DSR", 34, some 215),
  ("UL-SCH", "UL Rate Control query", 34, some 216),
  ("UL-SCH", "Event Triggered L1 Measurement Report", 34, some 217),
  ("UL-SCH", "Truncated Event Triggered L1 Measurement Report", 34, some 218),
  ("UL-SCH", "Enhanced Multiple Entry PHR for multiple TRP STx2P (four octets Ci)", 34, some 219),
  ("UL-SCH", "Enhanced Multiple Entry PHR for multiple TRP STx2P (one octet Ci)", 34, some 220),
  ("UL-SCH", "Enhanced Single Entry PHR for multiple TRP STx2P", 34, some 221),
  ("UL-SCH", "SL LBT failure", 34, some 222),
  ("UL-SCH", "Multiple Entry PHR with assumed PUSCH (four octets Ci)", 34, some 223),
  ("UL-SCH", "Multiple Entry PHR with assumed PUSCH (one octet Ci)", 34, some 224),
  ("UL-SCH", "Single Entry PHR with assumed PUSCH", 34, some 225),
  ("UL-SCH", "SL-PRS Resource Request", 34, some 226),
  ("UL-SCH", "Refined Long BSR", 34, some 227),
  ("UL-SCH", "Single Entry DSR", 34, some 228),
  ("UL-SCH", "Enhanced Multiple Entry PHR for multiple TRP (four octets Ci)", 34, some 229),
  ("UL-SCH", "Enhanced Multiple Entry PHR for multiple TRP (one octet Ci)", 34, some 230),
  ("UL-SCH", "Enhanced Single Entry PHR for multiple TRP", 34, some 231),
  ("UL-SCH", "Enhanced Multiple Entry PHR (four octets Ci)", 34, some 232),
  ("UL-SCH", "Enhanced Multiple Entry PHR (one octet Ci)", 34, some 233),
  ("UL-SCH", "Enhanced Single Entry PHR", 34, some 234),
  ("UL-SCH", "Enhanced BFR (one octet Ci)", 34, some 235),
  ("UL-SCH", "Enhanced BFR (four octets Ci)", 34, some 236),
  ("UL-SCH", "Truncated Enhanced BFR (four octets Ci)", 34, some 237),
  ("UL-SCH", "Positioning Measurement Gap Activation/Deactivation Request", 34, some 238),
  ("UL-SCH", "IAB-MT Recommended Beam Indication", 34, some 239),
  ("UL-SCH", "Desired IAB-MT PSD range", 34, some 240),
  ("UL-SCH", "Desired DL TX Power Adjustment", 34, some 241),
  ("UL-SCH", "Case-6 Timing Request", 34, some 242),
  ("UL-SCH", "Desired Guard Symbols for Case-6 timing", 34, some 243),
  ("UL-SCH", "Desired Guard Symbols for Case-7 timing", 34, some 244),
  ("UL-SCH", "Extended Short Truncated BSR", 34, some 245),
  ("UL-SCH", "Extended Long Truncated BSR", 34, some 246),
  ("UL-SCH", "Extended Short BSR", 34, some 247),
  ("UL-SCH", "Extended Long BSR", 34, some 248),
  ("UL-SCH", "Extended Pre-emptive BSR", 34, some 249),
  ("UL-SCH", "BFR (four octets Ci)", 34, some 250),
  ("UL-SCH", "Truncated BFR (four octets Ci)", 34, some 251),
  ("UL-SCH", "Multiple Entry Configured Grant Confirmation", 34, some 252),
  ("UL-SCH", "Sidelink Configured Grant Confirmation", 34, some 253),
  ("UL-SCH", "Desired Guard Symbols", 34, some 254),
  ("UL-SCH", "Pre-emptive BSR", 34, some 255),
  ("SL-SCH", "Enhanced Sidelink Inter-UE Coordination Request", 53, none),
  ("SL-SCH", "Enhanced Sidelink Inter-UE Coordination Information", 54, none),
  ("SL-SCH", "Sidelink Inter-UE Coordination Request", 59, none),
  ("SL-SCH", "Sidelink Inter-UE Coordination Information", 60, none),
  ("SL-SCH", "Sidelink DRX Command", 61, none),
  ("SL-SCH", "Sidelink CSI Reporting", 62, none)]

/-- The codes of an uplink CCCH: LX, the LCID, the size in bits, the kind of UE, whether the PUCCH repetition of the Msg4 HARQ-ACK and the PDSCH repetition of Msg4 are asked. -/
def ccchCodes : List CcchCode := [
  ⟨0, 0, 64, "other", false, false⟩,
  ⟨0, 35, 48, "RedCap", false, false⟩,
  ⟨0, 36, 64, "RedCap", false, false⟩,
  ⟨0, 52, 48, "other", false, false⟩,
  ⟨1, 0, 48, "eRedCap", false, false⟩,
  ⟨1, 1, 64, "eRedCap", false, false⟩,
  ⟨1, 2, 48, "other", true, false⟩,
  ⟨1, 3, 64, "other", true, false⟩,
  ⟨1, 4, 48, "RedCap", true, false⟩,
  ⟨1, 5, 64, "RedCap", true, false⟩,
  ⟨1, 6, 48, "eRedCap", true, false⟩,
  ⟨1, 7, 64, "eRedCap", true, false⟩,
  ⟨1, 8, 48, "other", false, true⟩,
  ⟨1, 9, 64, "other", false, true⟩,
  ⟨1, 10, 48, "RedCap", false, true⟩,
  ⟨1, 11, 64, "RedCap", false, true⟩,
  ⟨1, 12, 48, "eRedCap", false, true⟩,
  ⟨1, 13, 64, "eRedCap", false, true⟩,
  ⟨1, 14, 48, "other", true, true⟩,
  ⟨1, 15, 64, "other", true, true⟩,
  ⟨1, 16, 48, "RedCap", true, true⟩,
  ⟨1, 17, 64, "RedCap", true, true⟩,
  ⟨1, 18, 48, "eRedCap", true, true⟩,
  ⟨1, 19, 64, "eRedCap", true, true⟩]

def paddingLcid : Nat := 63
/-- The identities that the tables leave reserved: LCIDs by channel, and codepoints of the one-octet eLCID. -/
def reservedLcids : List (String × List (Nat × Nat)) := [("DL-SCH", [(35, 46)]), ("MBS", [(33, 63)]), ("UL-SCH", [(37, 42), (47, 47)]), ("SL-SCH", [(39, 52)])]
def reservedElcids : List (String × List (Nat × Nat)) := [("DL-SCH", [(0, 207)]), ("UL-SCH", [(0, 214)])]
def reservedIn (t : List (String × List (Nat × Nat))) (channel : String) (v : Nat) : Bool := t.any fun (c, l) => c == channel && l.any fun (a, b) => a ≤ v && v ≤ b
/-- The sidelink logical channels for signalling with a fixed LCID, and for three of them the LCID of their duplicates. -/
def scchIdentities : List (String × Nat × Option Nat) := [("SCCH with unprotected PC5-S messages", 0, none), ("SCCH with the PC5-S messages that establish security", 1, some 20), ("SCCH with other protected PC5-S messages", 2, some 21), ("SCCH with PC5-RRC messages", 3, some 22),
  ("SCCH with end-to-end SRB messages of a U2U relay", 55, none), ("SCCH with RRC messages by SL-RLC0", 56, none), ("SCCH with RRC messages by SL-RLC1", 57, none), ("SCCH with sidelink discovery messages", 58, none)]

/-! ## The reader -/

/-- A piece of a MAC PDU: what it is, the channel whose tables it follows, its LCID, its eLCID with the number of its octets, LX, its reserved bits, whether L has 16 bits, the length, the extension bit E, and a value (the Backoff Indicator, the RAPID, or the bit S).
From: 38.321 6.1.2, 38.321 6.1.5, 38.321 6.1.5a, 38.321 6.1.6 -/
structure SubPdu where
  kind : String
  lcid : Nat := 0
  elcid : Option (Nat × Nat) := none
  lx : Nat := 0
  reserved : Nat := 0
  long : Option Bool := none
  size : Nat := 0
  e : Option Nat := none
  value : Nat := 0
deriving DecidableEq

def ceOf (channel : String) (lcid : Nat) (one : Option Nat) : Option String := (ceIdentities.find? fun (c, _, l, e) => c == channel && l == lcid && e == one).map (·.2.1)
/-- The size in octets of a fixed-sized MAC CE or payload. -/
def ceOctets (name : String) : Nat := ((ceFigureOf name).getD []).foldl (fun n p => match p.piece with | .bits _ k => n + k | _ => n) 0 / 8
/-- The size of the eLCID that an LCID announces, on the DL-SCH and the UL-SCH: none, one octet, two octets. -/
def elcidOctets (channel : String) (lcid : Nat) : Nat := if channel == "DL-SCH" || channel == "UL-SCH" then (if lcid == 34 then 1 else if lcid == 33 then 2 else 0) else 0
def reservedIdentity (channel : String) (lcid : Nat) (elcid : Option (Nat × Nat)) : Bool :=
  reservedIn reservedLcids channel lcid || match elcid with | some (1, v) => reservedIn reservedElcids channel v | _ => false
def octetNat (l : List Int) : Nat := octetsValue l

/-- The subPDUs of a MAC PDU of a shared channel, until the octets end; none when a subheader or what it announces does not fit, or when an identity is reserved. The MAC SDUs of an MSGB are read as those of a DL-SCH. -/
def readSubPdus (channel : String) : Nat → List Int → Option (List SubPdu)
  | _, [] => some []
  | 0, _ => none
  | n + 1, o :: r =>
    let b := o.toNat; let lcid := b % 64; let two := b / 64
    let next (s : SubPdu) (rest : List Int) : Option (List SubPdu) := if rest.length < s.size then none else (readSubPdus channel n (rest.drop s.size)).map (s :: ·)
    match (if channel == "UL-SCH" then ccchCodes.find? fun c => c.lx == b / 128 && c.lcid == lcid else none) with
    | some c => next { kind := "MAC SDU", lcid, lx := c.lx, reserved := two % 2, size := c.bits / 8 } r
    | none =>
      if channel == "UL-SCH" && b / 128 == 1 then none
      else if lcid == paddingLcid && channel != "MBS" then some [{ kind := "padding", lcid, reserved := two, size := r.length }]
      else
        let k := elcidOctets channel lcid; let code := octetNat (r.take k); let rest := r.drop k
        let elcid := if k == 0 then none else some (k, code); let ce := ceOf channel lcid (if k == 1 then some code else none)
        if r.length < k || reservedIdentity channel lcid elcid then none
        else if ce.any ceFixed then next { kind := "MAC CE", lcid, elcid, reserved := two, size := ceOctets (ce.getD "") } rest
        else
          let w := if two % 2 == 1 then 2 else 1
          if rest.length < w then none else next { kind := if ce.isSome then "MAC CE" else "MAC SDU", lcid, elcid, reserved := two / 2, long := some (w == 2), size := octetNat (rest.take w) } (rest.drop w)

def requestPreambles := "preambles configured for SI request or SIB1 request"
/-- The subPDUs of a Random Access Response, then the padding that has no subheader. A RAPID of a preamble for an SI or SIB1 request has no MAC RAR. -/
def readRar (requests : List Int) : Nat → List Int → Option (List SubPdu)
  | 0, _ | _, [] => none
  | n + 1, o :: r =>
    let b := o.toNat; let e := b / 128
    let s : SubPdu := if b / 64 % 2 == 0 then { kind := "Backoff Indicator", reserved := b / 16 % 4, value := b % 16, e := some e } else
      if requests.contains ((b % 64 : Nat) : Int) then { kind := "RAPID only", value := b % 64, e := some e } else { kind := "MAC RAR", value := b % 64, e := some e, size := ceOctets "MAC RAR" }
    if r.length < s.size then none else let rest := r.drop s.size
      if e == 0 then some (if rest.isEmpty then [s] else [s, { kind := "padding without subheader", size := rest.length }]) else (readRar requests n rest).map (s :: ·)
/-- The subPDUs of an MSGB. After a successRAR with S at 1 come the MAC SDUs, to the end or to a subPDU with padding; otherwise E tells whether another subPDU follows, and the padding has no subheader. -/
def readMsgb : Nat → List Int → Option (List SubPdu)
  | 0, _ | _, [] => none
  | n + 1, o :: r =>
    let b := o.toNat; let e := b / 128
    let s : SubPdu := if b / 64 % 2 == 1 then { kind := "fallbackRAR", value := b % 64, e := some e, size := ceOctets "fallbackRAR" } else
      if b / 32 % 2 == 0 then { kind := "Backoff Indicator", reserved := b / 16 % 2, value := b % 16, e := some e } else { kind := "successRAR", value := b / 16 % 2, reserved := b % 16, e := some e, size := ceOctets "successRAR" }
    if r.length < s.size then none else let rest := r.drop s.size
      if s.kind == "successRAR" && s.value == 1 then
        (readSubPdus "DL-SCH" rest.length rest).bind fun l =>
          if l.any (·.kind == "MAC SDU") && l.all (fun t => t.kind == "padding" || (t.kind == "MAC SDU" && t.lcid ≤ 32)) && (e == 0 || l.any (·.kind == "padding")) then some (s :: l) else none
      else if e == 0 then some (if rest.isEmpty then [s] else [s, { kind := "padding without subheader", size := rest.length }]) else (readMsgb n rest).map (s :: ·)

def buildsPdu (channel : String) (octets : List Int) (block : String := "") : Act := { verb := "builds the MAC PDU", name := channel, about := block, numbers := octets }
def isPduBuilt (s : Step) : Bool := s.isDeed "builds the MAC PDU"
def sharedChannels : List String := ["DL-SCH", "MBS", "UL-SCH", "SL-SCH"]
def transparentChannels : List String := ["PCH", "BCH", "DL-SCH with BCCH", "SL-BCH"]
/-- The subPDUs of the MAC PDU built, one at least; on the sidelink, those after the four octets of the SL-SCH subheader. -/
def pduOf (m : Memory) (a : Act) : Option (List SubPdu) :=
  let l := a.numbers
  (if a.name == "Random Access Response" then readRar ((listParam m requestPreambles "").getD []) l.length l
  else if a.name == "MSGB" then readMsgb l.length l
  else if a.name == "SL-SCH" then (if l.length < 4 then none else readSubPdus "SL-SCH" l.length (l.drop 4))
  else if sharedChannels.contains a.name then readSubPdus a.name l.length l else none).bind fun p => if p.isEmpty then none else some p
def Answer.pdu {k : String} (x : Answer k) : List SubPdu := (pduOf x.m x.act).getD []
def rankOf (order : List (List String)) (s : SubPdu) : Nat := (order.takeWhile fun l => !l.contains s.kind).length
/-- The pieces come in this order. -/
def piecesInOrder (order : List (List String)) (l : List SubPdu) : Bool := (l.zip (l.drop 1)).all fun (a, b) => rankOf order a ≤ rankOf order b

def sourceL2 := "identifier of the source that upper layers provide (24 bits)"
def destinationL2 := "identifier of the destination that upper layers provide (24 bits)"
def octetAt (a : Act) (i : Nat) : Nat := ((a.numbers[i]?).getD 0).toNat

/-! ## One subheader and what it stands for -/

def writesSubheader (channel kind what : String) (octets : List Int) : Act := { verb := "writes the MAC subheader", name := channel, value := kind, about := what, numbers := octets }
def isSubheader (s : Step) : Bool := s.isDeed "writes the MAC subheader"
/-- The kinds of things that a subheader stands for. For a MAC CE, `what` is its name; for a MAC SDU, its logical channel. -/
def kindCe := "MAC CE"
def kindDuplicate := "MAC SDU of a duplicate"
def kindCcch := "MAC SDU of the UL CCCH"
/-- The identity of a logical channel: what upper layers configure, or what the tables fix. -/
def channelIdentity := "logical channel identity"
def sduBytes := "size in bytes of what the subheader stands for"
/-- The header of a subheader of a shared channel: LCID, eLCID with its octets, and the octets of L. -/
def headerOf (a : Act) : Nat × Option (Nat × Nat) × List Int :=
  let lcid := octetAt a 0 % 64; let k := if a.value == kindCcch then 0 else elcidOctets a.name lcid
  (lcid, if k == 0 then none else some (k, octetNat ((a.numbers.drop 1).take k)), a.numbers.drop (1 + k))
def fixedForm (a : Act) : Bool := a.value == padding || a.value == kindCcch || (a.value == kindCe && ceFixed a.about)
/-- The index of a logical channel in the tables: the LCID, 64 more than a one-octet eLCID, 320 more than one of two octets. -/
def indexOf (lcid : Nat) : Option (Nat × Nat) → Nat
  | none => lcid
  | some (1, v) => v + 64
  | some (_, v) => v + 320
/-- The index that a logical channel has: one of signalling by the tables, another one by its identity; on the sidelink the duplicates of the identities 4 to 19 have 19 more. -/
def indexExpected (m : Memory) (a : Act) : Option Int :=
  let dup := a.value == kindDuplicate
  match (if a.name == "SL-SCH" then scchIdentities.find? (·.1 == a.about) else none) with
  | some (_, l, d) => if dup then d.map (fun (v : Nat) => (v : Int)) else some (l : Int)
  | none => if a.about == "CCCH" || a.about == "MCCH" then some 0 else (m.knows channelIdentity a.about).map fun v => if dup then v + 19 else v

/-- The UL CCCH at hand: the size of its SDU, the kind of UE, and the repetitions to ask for. -/
def ccchBits := "size of the UL CCCH SDU in bits"
def capabilityKind := "reduced capability kind of the UE"
def asksPdschRepetition := "asking for PDSCH repetition of Msg4"
def pucchCapable := "capable of PUCCH repetition of Msg4 HARQ-ACK"
def msg4Repetitions := "numberOfMsg4HARQ-ACK-Repetitions"
def msg4Threshold := "rsrp-ThresholdMsg4HARQ-ACK"
/-- PUCCH repetition of the Msg4 HARQ-ACK is asked for: the number of repetitions is configured, and the RSRP of the pathloss reference is below the threshold if there is one. None when the RSRP is not known. -/
def pucchAsked (m : Memory) : Option Bool :=
  if !m.is (fact pucchCapable) || !m.has msg4Repetitions then some false else
  match m.param msg4Threshold with
  | none => some true
  | some t => (m.knows "RSRP of the downlink pathloss reference").map fun r => decide (r < t)
def codeOfCcch (a : Act) : Option CcchCode := ccchCodes.find? fun c => c.lx == octetAt a 0 / 128 && c.lcid == octetAt a 0 % 64
def networkSupports := "support indicated by the network"

/-! ## Rules -/

/-- A MAC PDU is made of whole octets and of subPDUs, one at least, that follow each other to the end: each has its subheader just before what it stands for. The subheader has R, F, LCID, the eLCID that the LCID announces (one octet after 34, two after 33) and L for a MAC SDU or a variable-sized MAC CE; R, LCID and eLCID for a fixed-sized MAC CE or padding; LX or R, R and LCID for an UL CCCH, whose size comes from its code. No identity is a reserved one.
A Random Access Response has subPDUs of a Backoff Indicator, of a RAPID alone for a preamble of an SI or SIB1 request, or of a RAPID with its MAC RAR, E at 0 in the last one, then padding without subheader. An MSGB has a Backoff Indicator, fallbackRARs and successRARs; the MAC SDUs of CCCH, DCCH and DTCH come right after the one successRAR that announces them with S at 1, and then the padding has a subheader. -/
abbrev pduFollowsFormat : Rule (Answer "pduFollowsFormat") where
  sources := [⟨"38.321", "6.1.1"⟩, ⟨"38.321", "6.1.2"⟩, ⟨"38.321", "6.1.5"⟩, ⟨"38.321", "6.1.5a"⟩, ⟨"38.321", "6.1.6"⟩, ⟨"38.321", "6.2.1"⟩, ⟨"38.321", "6.2.2"⟩, ⟨"38.321", "6.2.2a"⟩, ⟨"38.321", "6.2.3"⟩, ⟨"38.321", "6.2.3a"⟩, ⟨"38.321", "6.2.4"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (sharedChannels ++ ["Random Access Response", "MSGB"]).contains x.act.name = true
  demands x := (pduOf x.m x.act).isSome = true ∧ x.act.numbers.all (fun o => 0 ≤ o && o < 256) = true
  respected := answer _ (buildsPdu "UL-SCH" [0x01, 2, 7, 7, 0x3d, 0x12, 0x3f, 0]) []
  broken := answer _ (buildsPdu "UL-SCH" [0x01, 9, 7, 7, 0x3d, 0x12, 0x3f, 0]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduFollowsFormat.watch : Watch pduFollowsFormat where read := look (answeringAll "pduFollowsFormat" (isPduBuilt))

/-- Every reserved bit of the subheaders of a MAC PDU is 0, those of the SL-SCH subheader too. In the uplink, the first bit is LX only with a code of its own table; elsewhere it is a reserved bit. -/
abbrev pduReservedBitsZero : Rule (Answer "pduReservedBitsZero") where
  sources := [⟨"38.321", "6.2.1"⟩, ⟨"38.321", "6.2.2"⟩, ⟨"38.321", "6.2.2a"⟩, ⟨"38.321", "6.2.4"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (pduOf x.m x.act).isSome = true
  demands x := x.pdu.all (fun s => s.reserved == 0) = true ∧ (x.act.name = "SL-SCH" → octetAt x.act 0 % 16 = 0)
  respected := answer _ (buildsPdu "DL-SCH" [0x3d, 0x12, 0x3f, 0]) []
  broken := answer _ (buildsPdu "DL-SCH" [0x3d, 0x12, 0xbf, 0]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduReservedBitsZero.watch : Watch pduReservedBitsZero where read := look (answeringAll "pduReservedBitsZero" (isPduBuilt))

/-- The Length field has 8 bits (F at 0) for a MAC SDU or a variable-sized MAC CE of less than 256 bytes, and 16 bits (F at 1) for a longer one. -/
abbrev lengthFieldShortest : Rule (Answer "lengthFieldShortest") where
  sources := [⟨"38.321", "6.2.1"⟩, ⟨"38.321", "6.2.4"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := x.pdu.any (fun s => s.long.isSome) = true
  demands x := x.pdu.all (fun s => s.long.all fun w => w == decide (256 ≤ s.size)) = true
  respected := answer _ (buildsPdu "DL-SCH" [0x01, 1, 7]) []
  broken := answer _ (buildsPdu "DL-SCH" [0x41, 0, 1, 7]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lengthFieldShortest.watch : Watch lengthFieldShortest where read := look (answeringAll "lengthFieldShortest" (isPduBuilt))

/-- The MAC CEs of a MAC PDU are together. In the downlink they come before every MAC SDU; in the uplink and on the sidelink, after every MAC SDU. Padding comes last. -/
abbrev pduPiecesInOrder : Rule (Answer "pduPiecesInOrder") where
  sources := [⟨"38.321", "6.1.2"⟩, ⟨"38.321", "6.1.6"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := sharedChannels.contains x.act.name = true ∧ x.pdu.isEmpty = false
  demands x := piecesInOrder (if ["DL-SCH", "MBS"].contains x.act.name then [["MAC CE"], ["MAC SDU"], ["padding"]] else [["MAC SDU"], ["MAC CE"], ["padding"]]) x.pdu = true
  respected := answer _ (buildsPdu "DL-SCH" [0x3d, 0x12, 0x01, 1, 7]) []
  broken := answer _ (buildsPdu "DL-SCH" [0x01, 1, 7, 0x3d, 0x12]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduPiecesInOrder.watch : Watch pduPiecesInOrder where read := look (answeringAll "pduPiecesInOrder" (isPduBuilt))

/-- In a Random Access Response or an MSGB, the subPDU with a Backoff Indicator only, if there is one, is the first of the MAC PDU, and it is the only one. -/
abbrev backoffSubPduFirst : Rule (Answer "backoffSubPduFirst") where
  sources := [⟨"38.321", "6.1.5"⟩, ⟨"38.321", "6.1.5a"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := ["Random Access Response", "MSGB"].contains x.act.name = true ∧ x.pdu.isEmpty = false
  demands x := (x.pdu.drop 1).all (fun s => s.kind != "Backoff Indicator") = true
  respected := answer _ (buildsPdu "Random Access Response" [0x82, 0x45]) [] { facts := [configured requestPreambles [5]] }
  broken := answer _ (buildsPdu "Random Access Response" [0xc5, 0x02]) [] { facts := [configured requestPreambles [5]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backoffSubPduFirst.watch : Watch backoffSubPduFirst where read := look (answeringAll "backoffSubPduFirst" (isPduBuilt))

/-- The Backoff Indicator of a Random Access Response or an MSGB is not 14 or 15, whose values are reserved. -/
abbrev backoffIndexNotReserved : Rule (Answer "backoffIndexNotReserved") where
  sources := [⟨"38.321", "7.2"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := ["Random Access Response", "MSGB"].contains x.act.name = true ∧ x.pdu.any (fun s => s.kind == "Backoff Indicator") = true
  demands x := x.pdu.all (fun s => s.kind != "Backoff Indicator" || (backoffValue (s.value : Int)).isSome) = true
  respected := answer _ (buildsPdu "MSGB" [0x0d]) []
  broken := answer _ (buildsPdu "MSGB" [0x0e]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backoffIndexNotReserved.watch : Watch backoffIndexNotReserved where read := look (answeringAll "backoffIndexNotReserved" (isPduBuilt))

/-- On the PCH, on the BCH, on the DL-SCH for the BCCH and on the SL-BCH, the MAC PDU is the MAC SDU and nothing else, and its size is that of the transport block. -/
abbrev transparentPdu : Rule (Answer "transparentPdu") where
  sources := [⟨"38.321", "6.1.4"⟩]
  strength := .must
  actors := ["gNB", "UE"]
  applies x := transparentChannels.contains x.act.name = true
  demands x := (∀ l ∈ listParam x.m "octets of the MAC SDU" "", x.act.numbers = l) ∧ ∀ n ∈ x.m.knows "size of the transport block in octets", (x.act.numbers.length : Int) = n
  respected := answer _ (buildsPdu "PCH" [1, 2, 3]) [] { facts := [configured "octets of the MAC SDU" [1, 2, 3], known "size of the transport block in octets" 3] }
  broken := answer _ (buildsPdu "PCH" [3, 1, 2, 3]) [] { facts := [configured "octets of the MAC SDU" [1, 2, 3], known "size of the transport block in octets" 4] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transparentPdu.watch : Watch transparentPdu where read := look (answeringAll "transparentPdu" (isPduBuilt))

/-- A MAC entity puts one MAC PDU at most in a transport block. -/
abbrev onePduPerBlock : Rule (Answer "onePduPerBlock") where
  sources := [⟨"38.321", "6.1.2"⟩, ⟨"38.321", "6.1.6"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := ["DL-SCH", "UL-SCH", "SL-SCH"].contains x.act.name = true
  demands x := x.m.is (fact "with a MAC PDU of this MAC entity in it already" "" x.act.about) = false
  respected := answer _ (buildsPdu "DL-SCH" [0x3f] "TB 2") [] { facts := [fact "with a MAC PDU of this MAC entity in it already" "" "TB 1"] }
  broken := answer _ (buildsPdu "DL-SCH" [0x3f] "TB 1") [] { facts := [fact "with a MAC PDU of this MAC entity in it already" "" "TB 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onePduPerBlock.watch : Watch onePduPerBlock where read := look (answeringAll "onePduPerBlock" (isPduBuilt))

/-- A MAC PDU of the SL-SCH starts with the SL-SCH subheader: the version V on 4 bits, which is 0, four reserved bits, the 16 most significant bits of the Source Layer-2 ID and the 8 most significant bits of the Destination Layer-2 ID. -/
abbrev slSchSubheader : Rule (Answer "slSchSubheader") where
  sources := [⟨"38.321", "6.1.6"⟩, ⟨"38.321", "6.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.act.name = "SL-SCH"
  demands x := 4 ≤ x.act.numbers.length ∧ octetAt x.act 0 / 16 = 0 ∧ (∀ s ∈ x.m.knows sourceL2, octetsValue ((x.act.numbers.drop 1).take 2) = s.toNat / 256) ∧ ∀ d ∈ x.m.knows destinationL2, octetAt x.act 3 = d.toNat / 65536
  respected := answer _ (buildsPdu "SL-SCH" [0, 0x12, 0x34, 0xab, 0x04, 1, 7]) [] { facts := [known sourceL2 0x123456, known destinationL2 0xabcdef] }
  broken := answer _ (buildsPdu "SL-SCH" [0, 0x34, 0x56, 0xef, 0x04, 1, 7]) [] { facts := [known sourceL2 0x123456, known destinationL2 0xabcdef] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSchSubheader.watch : Watch slSchSubheader where read := look (answeringAll "slSchSubheader" (isPduBuilt))

/-- The subheader of padding, of a fixed-sized MAC CE and of an UL CCCH has neither F nor L: the octet of the LCID and the eLCID that it announces. The one of another MAC SDU and of a variable-sized MAC CE has F and L, and L is the size in bytes of what follows, on 8 bits with F at 0 and on 16 bits with F at 1. -/
abbrev subheaderForm : Rule (Answer "subheaderForm") where
  sources := [⟨"38.321", "6.1.2"⟩, ⟨"38.321", "6.1.5a"⟩, ⟨"38.321", "6.1.6"⟩, ⟨"38.321", "6.2.1"⟩, ⟨"38.321", "6.2.4"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := sharedChannels.contains x.act.name = true ∧ x.act.numbers.isEmpty = false
  demands x := if fixedForm x.act then (headerOf x.act).2.2 = [] else (headerOf x.act).2.2.length = (if octetAt x.act 0 / 64 % 2 == 1 then 2 else 1) ∧ ∀ n ∈ x.m.knows sduBytes, (octetsValue (headerOf x.act).2.2 : Int) = n
  respected := answer _ (writesSubheader "DL-SCH" macSdu "DRB 1" [0x04, 20]) [] { facts := [known sduBytes 20] }
  broken := answer _ (writesSubheader "DL-SCH" macSdu "DRB 1" [0x04, 22]) [] { facts := [known sduBytes 20] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subheaderForm.watch : Watch subheaderForm where read := look (answeringAll "subheaderForm" (isSubheader))

/-- The subheader of a MAC CE has the identity that the tables give to this MAC CE on its channel: its LCID, or the LCID 34 and its one-octet eLCID. A MAC CE that the tables of a channel do not have is not sent on it. -/
abbrev macCeIdentity : Rule (Answer "macCeIdentity") where
  sources := [⟨"38.321", "6.2.1"⟩, ⟨"38.321", "6.2.4"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := x.act.value = kindCe ∧ sharedChannels.contains x.act.name = true
  demands x := ceOf x.act.name (headerOf x.act).1 (((headerOf x.act).2.1).bind fun p => if p.1 == 1 then some p.2 else none) = some x.act.about
  respected := answer _ (writesSubheader "DL-SCH" kindCe "Timing Advance Command" [0x3d]) []
  broken := answer _ (writesSubheader "DL-SCH" kindCe "Timing Advance Command" [0x3c]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macCeIdentity.watch : Watch macCeIdentity where read := look (answeringAll "macCeIdentity" (isSubheader))

/-- The subheader of a MAC SDU has the identity of its logical channel: 0 for the downlink CCCH and for an MCCH; the LCID or, from 64 and from 320 on, the eLCID that upper layers gave it; on the sidelink, the fixed LCID of a logical channel for signalling. A duplicate on the sidelink has the LCID that goes with the one of its logical channel: 20 to 22 for 1 to 3, and 19 more for 4 to 19. -/
abbrev macSduIdentity : Rule (Answer "macSduIdentity") where
  sources := [⟨"38.321", "6.2.1"⟩, ⟨"38.321", "6.2.4"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (x.act.value = macSdu ∨ x.act.value = kindDuplicate) ∧ (indexExpected x.m x.act).isSome = true
  demands x := indexExpected x.m x.act = some (indexOf (headerOf x.act).1 (headerOf x.act).2.1 : Int)
  respected := answer _ (writesSubheader "SL-SCH" kindDuplicate "sidelink DRB 1" [0x17, 9]) [] { facts := [known channelIdentity 4 "sidelink DRB 1"] }
  broken := answer _ (writesSubheader "SL-SCH" kindDuplicate "sidelink DRB 1" [0x04, 9]) [] { facts := [known channelIdentity 4 "sidelink DRB 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macSduIdentity.watch : Watch macSduIdentity where read := look (answeringAll "macSduIdentity" (isSubheader))

/-- The subheader of padding has the LCID 63, on every shared channel whose table has it. -/
abbrev paddingIdentity : Rule (Answer "paddingIdentity") where
  sources := [⟨"38.321", "6.2.1"⟩, ⟨"38.321", "6.2.4"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := x.act.value = padding ∧ sharedChannels.contains x.act.name = true
  demands x := (headerOf x.act).1 = paddingLcid ∧ x.act.name ≠ "MBS"
  respected := answer _ (writesSubheader "UL-SCH" padding "" [0x3f]) []
  broken := answer _ (writesSubheader "UL-SCH" padding "" [0x3e]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def paddingIdentity.watch : Watch paddingIdentity where read := look (answeringAll "paddingIdentity" (isSubheader))

/-- The subheader of an UL CCCH has a code for what it is: the size of its SDU, 48 or 64 bits, the kind of UE (RedCap, eRedCap or another), and the repetitions that it asks for, LX being 1 exactly for the codes of Table 6.2.1-2c. A UE capable of PUCCH repetition of the Msg4 HARQ-ACK takes a code with it when the number of repetitions is configured and either no RSRP threshold is configured or the RSRP of the downlink pathloss reference is below it. -/
abbrev ulCcchCode : Rule (Answer "ulCcchCode") where
  sources := [⟨"38.321", "6.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.act.value = kindCcch ∧ (pucchAsked x.m).isSome = true
  demands x := (codeOfCcch x.act).any (fun c => (x.m.knows ccchBits).all (· == (c.bits : Int)) && (!["RedCap", "eRedCap", "other"].any (fun u => x.m.is (fact capabilityKind u) && u != c.ue)) && c.pdsch == x.m.is (fact asksPdschRepetition) && some c.pucch == pucchAsked x.m) = true
  respected := answer _ (writesSubheader "UL-SCH" kindCcch "" [0x82]) [] { facts := [known ccchBits 48, fact capabilityKind "other", fact pucchCapable, configured msg4Repetitions [2], fact networkSupports "" "PUCCH repetition of Msg4 HARQ-ACK"] }
  broken := answer _ (writesSubheader "UL-SCH" kindCcch "" [0x34]) [] { facts := [known ccchBits 48, fact capabilityKind "other", fact pucchCapable, configured msg4Repetitions [2], fact networkSupports "" "PUCCH repetition of Msg4 HARQ-ACK"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ulCcchCode.watch : Watch ulCcchCode where read := look (answeringAll "ulCcchCode" (isSubheader))

/-- A UE takes a code of Table 6.2.1-2c only if the network indicates that it supports what the code stands for: eRedCap UEs, PUCCH repetition of the Msg4 HARQ-ACK, PDSCH repetition of Msg4, or their combination. -/
abbrev ccchCodeSupported : Rule (Answer "ccchCodeSupported") where
  sources := [⟨"38.321", "6.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.act.value = kindCcch ∧ (codeOfCcch x.act).any (fun c => c.lx == 1) = true
  demands x := (codeOfCcch x.act).all (fun c => (!(c.ue == "eRedCap") || x.m.is (fact networkSupports "" "eRedCap")) && (!c.pucch || x.m.is (fact networkSupports "" "PUCCH repetition of Msg4 HARQ-ACK")) && (!c.pdsch || x.m.is (fact networkSupports "" "PDSCH repetition of Msg4"))) = true
  respected := answer _ (writesSubheader "UL-SCH" kindCcch "" [0x80]) [] { facts := [fact networkSupports "" "eRedCap"] }
  broken := answer _ (writesSubheader "UL-SCH" kindCcch "" [0x80]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ccchCodeSupported.watch : Watch ccchCodeSupported where read := look (answeringAll "ccchCodeSupported" (isSubheader))

/-- The subheaders of a Random Access Response and of an MSGB tell what they stand for: a Backoff Indicator with T, or T1 and T2, at 0; a RAPID, the identifier of the preamble received, with T or T1 at 1; a successRAR with T1 at 0 and T2 at 1, and S at 1 exactly when subPDUs with MAC SDUs follow. Each is one octet.
E is 1 exactly when another subPDU follows; in an MSGB, a subPDU with a MAC SDU does not count. -/
abbrev responseSubheaders : Rule (Answer "responseSubheaders") where
  sources := [⟨"38.321", "6.1.5"⟩, ⟨"38.321", "6.1.5a"⟩, ⟨"38.321", "6.2.2"⟩, ⟨"38.321", "6.2.2a"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := ["Random Access Response", "MSGB"].contains x.act.name = true ∧ ["Backoff Indicator", "RAPID only", "MAC RAR", "fallbackRAR", "successRAR"].contains x.act.value = true
  demands x := let o := octetAt x.act 0; x.act.numbers.length = 1 ∧ (x.m.is (fact "another subPDU, none with a MAC SDU, following" "yes") → o / 128 = 1) ∧ (x.m.is (fact "another subPDU, none with a MAC SDU, following" "no") → o / 128 = 0)
    ∧ (if x.act.value == "Backoff Indicator" then o / 64 % 2 = 0 ∧ (x.act.name = "MSGB" → o / 32 % 2 = 0) ∧ ∀ v ∈ x.m.knows "index of the overload to tell", (o % 16 : Int) = v
    else if x.act.value == "successRAR" then o / 32 % 4 = 1 ∧ (x.m.is (fact "MAC SDUs following the successRAR" "yes") → o / 16 % 2 = 1) ∧ (x.m.is (fact "MAC SDUs following the successRAR" "no") → o / 16 % 2 = 0)
    else o / 64 % 2 = 1 ∧ ∀ v ∈ x.m.knows "index of the preamble received", (o % 64 : Int) = v)
  respected := answer _ (writesSubheader "MSGB" "successRAR" "" [0x30]) [] { facts := [fact "MAC SDUs following the successRAR" "yes", fact "another subPDU, none with a MAC SDU, following" "no"] }
  broken := answer _ (writesSubheader "MSGB" "successRAR" "" [0x20]) [] { facts := [fact "MAC SDUs following the successRAR" "yes", fact "another subPDU, none with a MAC SDU, following" "no"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseSubheaders.watch : Watch responseSubheaders where read := look (answeringAll "responseSubheaders" (isSubheader))

/-- The subPDU of a RAPID that is one of the preambles configured for SI request or SIB1 request has no MAC RAR; the one of another RAPID has it. -/
abbrev noRarForRequests : Rule (Answer "noRarForRequests") where
  sources := [⟨"38.321", "6.1.5"⟩, ⟨"38.321", "6.2.2"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.act.name = "Random Access Response" ∧ (x.act.value = "RAPID only" ∨ x.act.value = "MAC RAR") ∧ (listParam x.m requestPreambles "").isSome = true
  demands x := x.act.value = (if ((listParam x.m requestPreambles "").getD []).contains ((octetAt x.act 0 % 64 : Nat) : Int) then "RAPID only" else "MAC RAR")
  respected := answer _ (writesSubheader "Random Access Response" "RAPID only" "" [0x45]) [] { facts := [configured requestPreambles [5]] }
  broken := answer _ (writesSubheader "Random Access Response" "MAC RAR" "" [0x45]) [] { facts := [configured requestPreambles [5]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRarForRequests.watch : Watch noRarForRequests where read := look (answeringAll "noRarForRequests" (isSubheader))

def availableOctets := "octets available for the MAC CE with its subheader"
/-- The octets before the parts that a truncated report may leave out, its subheader included, and the octets of each part. -/
def truncatedSizes : List (String × Nat × Nat) := [("Long Truncated BSR", 2 + 1, 1), ("Extended Long Truncated BSR", 3 + 32, 1), ("Truncated SL-BSR", 2, 2), ("Truncated BFR (one octet Ci)", 2 + 1, 1), ("Truncated BFR (four octets Ci)", 3 + 4, 1)]
/-- How many parts there would be with enough room: the LCGs of the bitmap, the sidelink LCGs with data, the SCells of the bitmap. -/
def partsWanted (x : CeSeen) : Option Nat :=
  if x.name == "Truncated SL-BSR" then (x.m.knows "number of sidelink LCGs with data" "").map (·.toNat) else if x.has "LCG" then some (x.ones "LCG").length else some (x.ones "C").length
/-- A truncated report has as many parts as its room allows with its subheader, and no more: the Buffer Size fields of a Long Truncated BSR, of an Extended Long Truncated BSR and of a Truncated SL-BSR within the padding bits, and the octets with AC of a Truncated BFR within the available grant. Nothing is left out when everything fits. -/
abbrev truncatedReportFull : Rule (Answer "truncatedReportFull") where
  sources := [⟨"38.321", "6.1.3.1"⟩, ⟨"38.321", "6.1.3.23"⟩, ⟨"38.321", "6.1.3.33"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := truncatedSizes.any (·.1 == x.act.name) = true ∧ (x.m.knows availableOctets "").isSome = true ∧ (partsWanted x.ce).isSome = true
  demands x := ∀ t ∈ truncatedSizes, t.1 = x.act.name → ∀ b ∈ x.m.knows availableOctets "", ∀ n ∈ partsWanted x.ce, t.2.1 ≤ b.toNat ∧ (if x.act.name == "Truncated BFR (one octet Ci)" || x.act.name == "Truncated BFR (four octets Ci)" then (x.ce.vals "AC").length else (x.ce.vals "Buffer Size").length) = min n ((b.toNat - t.2.1) / t.2.2)
  respected := answer _ (writesCe "Long Truncated BSR" [0x07, 1, 2]) [] { facts := [known availableOctets 5] }
  broken := answer _ (writesCe "Long Truncated BSR" [0x07, 1]) [] { facts := [known availableOctets 5] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def truncatedReportFull.watch : Watch truncatedReportFull where read := look (answeringAll "truncatedReportFull" (isCeWritten))

def givesPriority (ce : String) (priority : Int) : Act := { verb := "gives the MAC CE the priority for logical channel prioritization", name := ce, numbers := [priority] }
def fixedPriorityCes : List String := ["Sidelink CSI Reporting", "Sidelink Inter-UE Coordination Information", "Enhanced Sidelink Inter-UE Coordination Information", "Sidelink Inter-UE Coordination Request", "Enhanced Sidelink Inter-UE Coordination Request"]
/-- The MAC CEs for sidelink CSI reporting, for Inter-UE Coordination Information and for its request, enhanced or not, have the priority 1, the highest, whatever they carry. -/
abbrev sidelinkCePriority : Rule (Answer "sidelinkCePriority") where
  sources := [⟨"38.321", "6.1.3.35"⟩, ⟨"38.321", "6.1.3.53"⟩, ⟨"38.321", "6.1.3.54"⟩]
  strength := .must
  actors := ["UE"]
  applies x := fixedPriorityCes.contains x.act.name = true
  demands x := x.act.numbers = [1]
  respected := answer _ (givesPriority "Sidelink CSI Reporting" 1) []
  broken := answer _ (givesPriority "Sidelink CSI Reporting" 3) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkCePriority.watch : Watch sidelinkCePriority where read := look (answeringAll "sidelinkCePriority" (fun s => s.isDeed "gives the MAC CE the priority for logical channel prioritization"))

def pduSubject : Subject where
  title := "MAC PDUs and subheaders: pieces, order, lengths, identities"
  members := [⟨pduFollowsFormat.watch⟩, ⟨pduReservedBitsZero.watch⟩, ⟨lengthFieldShortest.watch⟩, ⟨pduPiecesInOrder.watch⟩, ⟨backoffSubPduFirst.watch⟩, ⟨backoffIndexNotReserved.watch⟩, ⟨transparentPdu.watch⟩, ⟨onePduPerBlock.watch⟩, ⟨slSchSubheader.watch⟩, ⟨subheaderForm.watch⟩, ⟨macCeIdentity.watch⟩, ⟨macSduIdentity.watch⟩, ⟨paddingIdentity.watch⟩, ⟨ulCcchCode.watch⟩, ⟨ccchCodeSupported.watch⟩, ⟨responseSubheaders.watch⟩, ⟨noRarForRequests.watch⟩, ⟨truncatedReportFull.watch⟩, ⟨sidelinkCePriority.watch⟩]
  scenario := exhibit 1 pduFollowsFormat.respected .deed ++ exhibit 2 pduReservedBitsZero.respected .deed ++ exhibit 3 lengthFieldShortest.respected .deed ++ exhibit 4 pduPiecesInOrder.respected .deed ++ exhibit 5 backoffSubPduFirst.respected .deed ++ exhibit 6 backoffIndexNotReserved.respected .deed ++ exhibit 7 transparentPdu.respected .deed ++ exhibit 8 onePduPerBlock.respected .deed ++ exhibit 9 slSchSubheader.respected .deed ++ exhibit 10 subheaderForm.respected .deed ++ exhibit 11 macCeIdentity.respected .deed ++ exhibit 12 macSduIdentity.respected .deed ++ exhibit 13 paddingIdentity.respected .deed ++ exhibit 14 ulCcchCode.respected .deed ++ exhibit 15 ccchCodeSupported.respected .deed ++ exhibit 16 responseSubheaders.respected .deed ++ exhibit 17 noRarForRequests.respected .deed ++ exhibit 18 truncatedReportFull.respected .deed ++ exhibit 19 sidelinkCePriority.respected .deed
  together := Or.inr (by decide +kernel)

end FiveG.Mac
