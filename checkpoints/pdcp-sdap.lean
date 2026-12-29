import FiveG.NrPdcp.Events
import FiveG.Sdap.Events

/-! The PDCP and SDAP tests of TS 38.523-1, clauses 7.1.3 and 7.1.4, listed in tests.txt, as courses of events of the PDCP or SDAP entities of the UE.

How every test is translated:
* Only the entities of the UE are written, never those of the SS, one for each radio bearer that the test uses. The RRC, NAS, MAC and PHY messages are written only when the PDCP PDU that carries them has a verdict.
* The UE is in test loop mode A for PDCP (38.509 5.3.4.1): each PDCP SDU delivered comes back on the same bearer. So each `delivers` is followed by a `sduFromAbove`, with the same octets. For SDAP it is mode B, and the SDAP SDU comes back.
* A course starts when the bearer is configured, with all its variables at 0: what passed on it in the preamble is left out.
* Default values. Clause 4 of TS 38.508-1, where the tests take their default PDCP-Config, is not in the folder of specifications. What the tests say of it, or need, is taken:
  SNs of 18 bits (the sizes in the notes of 7.1.3.4.1; the UE is not a RedCap one, which would have 12), statusReportRequired for an AM DRB (7.1.3.5.3 expects a report without configuring it,
  and other tests take it away), RLC AM. No SDAP header: the first octet of the SDU would only be moved, and no test of PDCP speaks of it.
* The connectivity, when the test leaves the choice: NR, or NR-DC when two cell groups are needed, unless said otherwise.
* An SDU has the octets of `sdu`, different for each. A "Data PDU" of n octets is a PDCP Data PDU of n octets, header included. Keys, MAC-I and RRC messages are made up: the tests do not give them.
* `confirmed` is written each time the SS acknowledges in RLC AM, which it does unless the test says that it does not.
* The grants are not events: PDCP does not see them. When the test withholds them, the UE is written as one that keeps its SDUs in PDCP until the grant.
* An LTM cell switch gives PDCP no event of its own: this is what "PDCP persists" means. For an AM DRB, `recoveryAsked` is written: the LTM-Candidate of the tests has no ltm-NoResetID,
  so RLC is re-established, and RRC asks for a data recovery (38.331 5.3.5.18.6). Nothing waits for an acknowledgement and statusReportRequired is absent: this asks nothing of the UE.
* What happens inside is written only where a test purpose or a step names it, and for the expiries, which must always be written.

A forbidden course is the expected one with one fault, named by the step whose verdict fails. It goes on to the end when the fault changes nothing for what follows, or only shifts it in a known way;
otherwise it is cut soon after the fault, because what a UE at fault does next is not known. -/

open FiveG FiveG.Checkpoint
open FiveG.NrRlc (Octets)

namespace PdcpTests
open FiveG.NrPdcp

/-! ### Tools -/

def ue := "UE DRB1"

/-- Events of several entities, in order, numbered from 1. -/
def run (l : List (String × PdcpAct)) : List Event := l.zipIdx.map fun ((e, a), i) => say (i + 1) (i + 1) e a
/-- A course of one entity. -/
def course (l : List PdcpAct) : List Event := story 1 ue l

/-- SDU#k, of `size` octets. -/
def sdu (k : Nat) (size : Nat := 20) : Octets := (List.range size).map fun i => (k * 37 + i).toUInt8

/-- An algorithm (0 null, 1 SNOW 3G, 2 AES) and the number of a key. -/
def ka (algorithm key : Nat) : Option KeyedAlgorithm := some ⟨algorithm, key⟩

/-- An AM DRB, and a UM one: it sends through link 0 and receives from link 1. -/
def am : PdcpConfig := { bearer := .drb, sendBits := 18, receiveBits := 18, statusReport := true, security := { ciphering := ka 2 1 } }
def um : PdcpConfig := { am with am := false, links := [{ kind := .umTransmitting }, { kind := .umReceiving }], statusReport := false }
/-- The same with another key. -/
def key (c : PdcpConfig) (k : Nat) : PdcpConfig := { c with security := { ciphering := ka 2 k } }

/-- A PDCP Data PDU with an SN of 18 bits. -/
def pdu (sn : Nat) (s : Octets) : Octets := dataPdu am 18 sn s

/-- An SDU, given with this id, is sent with this SN through link 0. -/
def up (id sn : Nat) (s : Octets) : List PdcpAct := [.sduFromAbove id s {}, .submits 0 (pdu sn s)]
/-- For an AM DRB: SDU#k comes with this SN, is delivered, and comes back with this other one. -/
def loop (k down back : Nat) : List PdcpAct := [.receives 0 (pdu down (sdu k)), .delivers (sdu k)] ++ up k back (sdu k)
/-- The same, and the SS acknowledges. -/
def loopAck (k down back : Nat) : List PdcpAct := loop k down back ++ [.confirmed 0 k]
def upAck (k back : Nat) : List PdcpAct := up k back (sdu k) ++ [.confirmed 0 k]

/-! ### 7.1.3.1.1  Sequence numbers of 12 bits

The whole wrap is kept, 4098 SDUs, one at a time (note 4: iteration_size is 1): an SN that wraps cannot be reached with fewer. -/

/-- `wrong k`: the SN, if wrong, of the k-th PDU of the UE, k from 0. -/
def t311 (count : Nat) (wrong : Nat → Option Nat := fun _ => none) : List Event :=
  let c := { am with sendBits := 12, receiveBits := 12 }
  course <| .configured c :: (List.range count).flatMap (fun k =>
    let s : Octets := [0x45, (k / 256).toUInt8, k.toUInt8, 7]       -- "Small PDCP SDU size", not given
    [.receives 0 (dataPdu c 12 (k % 4096) s), .delivers s, .sduFromAbove k s {}, .submits 0 (dataPdu c 12 ((wrong k).getD (k % 4096)) s), .confirmed 0 k]) ++ [.settled]

def c311 : Case where
  id := "7.1.3.1.1"
  cites := ["38.323 5.2.1", "38.323 5.2.2.1", "38.323 6.2.2.2"]
  expected := t311 4098
  forbidden := [
    -- The verdict is given each time (SN + 1) mod 256 = 0: here at SN 255. The course stops one SDU later: the SDUs left out only repeat what the expected course says.
    ⟨"Step 2: the SN of the 256th PDU is not incremented, 254 again", t311 257 fun k => if k = 255 then some 254 else none⟩,
    ⟨"Step 4: after SN 4095, the next PDU has SN 1 and not 0", t311 4098 fun k => if k = 4096 then some 1 else none⟩,
    ⟨"Step 6: after the wrap, the SN is not incremented, 0 again", t311 4098 fun k => if k = 4097 then some 0 else none⟩]

/-! ### Security: 7.1.3.2.1, 7.1.3.2.6 and 7.1.3.3.1

Numbers of the keys: 1 KRRCint, 2 KRRCenc, 3 KUPint, 4 KUPenc from the master key; 5 to 8, the same from the secondary key. An RRC message is six octets that stand for it. -/

def srb (identity : Nat) (s : SecuritySet) : PdcpConfig := { bearer := .srb, channel := .dcch, identity := identity, security := s }
def rrc (n : Nat) : Octets := [n.toUInt8, 0x52, 0x52, 0x43, 0x20, n.toUInt8]
def mac (n : Nat) : Octets := [(0xA0 + n).toUInt8, 0x5C, 0x3E, n.toUInt8]

/-- The octets of the header. -/
def headerOf (c : PdcpConfig) : Nat := if c.sendBits = 12 then 2 else 3

/-- What must go into the integrity algorithm of this bearer: the header and the data, without the MAC-I. -/
def integrity (c : PdcpConfig) (count direction : Nat) (p : Octets) : Option SecurityUse :=
  c.security.integrity.map fun a => ⟨a, if c.bearer = .srb then .rrcInt else .upInt, count, c.identity - 1, direction, 0, p.length - 4⟩
/-- What must go into the ciphering algorithm: the data and the MAC-I. -/
def ciphering (c : PdcpConfig) (count direction : Nat) (p : Octets) : Option SecurityUse :=
  c.security.ciphering.map fun a => ⟨a, if c.bearer = .srb then .rrcEnc else .upEnc, count, c.identity - 1, direction, headerOf c, p.length⟩

/-- Integrity: a PDU comes and is verified; an SDU is sent. `use`: what goes into the algorithm, if it is wrong. -/
def verifiedDown (c : PdcpConfig) (sn : Nat) (s : Octets) (m : Octets) : List PdcpAct :=
  let p := dataPdu c c.sendBits sn s m
  [.receives 0 p, .protects .integrity (integrity c sn 1 p), .verified true, .delivers s]
def protectedUp (c : PdcpConfig) (id sn : Nat) (s : Octets) (m : Octets) (use : Option (Option SecurityUse) := none) : List PdcpAct :=
  let p := dataPdu c c.sendBits sn s m
  [.sduFromAbove id s {}, .submits 0 p, .protects .integrity (use.getD (integrity c sn 0 p))]

/-! 7.1.3.2.1. The connectivity is NGEN-DC, with SRB3: it is the only one that goes through all the steps, 1a, 2a and 3a. For PDCP, steps 1b1 and 1b2 (NR) are the same as 1a1 and 1a2.
SRB1 and DRB1 use the master key, SRB3 the secondary one.

Step 2a4 makes the UE suspend the SCG (38.331 5.7.3.2, 37.340 for NGEN-DC), and no step resumes it. Step 3a1 then uses "DRB", without saying which: only the MCG DRB can still answer, and it is the one written.
By clause 7.1.3.0 the data would go on the SCG DRB. -/

def t321 (f : Nat) : List Event :=
  let c1 := srb 1 { ciphering := ka 1 2, integrity := ka 1 1 }
  let c3 := srb 3 { ciphering := ka 1 6, integrity := ka 1 5 }
  let cd := { am with security := { ciphering := ka 1 4, integrity := ka 1 3 } }
  let S1 := (·.map ("UE SRB1", ·)); let S3 := (·.map ("UE SRB3", ·)); let D := (·.map ("UE DRB1", ·))
  let answer3 := dataPdu c3 12 0 (rrc 4) (mac 4)
  let corrupted := dataPdu c3 12 1 (rrc 5) [0xA5, 0x5C, 0x3E, 0x04]       -- the MAC-I is `mac 5` with one bit changed
  run <| S1 [.configured c1] ++ S3 [.configured c3] ++ D [.configured cd]
    -- 1a1 and 1a2: UECapabilityEnquiry and UECapabilityInformation
    ++ S1 (verifiedDown c1 0 (rrc 1) (mac 1)
      ++ (if f = 12 then protectedUp c1 1 0 (rrc 2) [0, 0, 0, 0] (some none) else protectedUp c1 1 0 (rrc 2) (mac 2)) ++ [.confirmed 0 1, .settled])
    -- 2a1 and 2a2: RRCReconfiguration and RRCReconfigurationComplete
    ++ S3 (verifiedDown c3 0 (rrc 3) (mac 3)
      ++ protectedUp c3 1 0 (rrc 4) (mac 4) (if f = 22 then some (integrity { c3 with security := c1.security } 0 0 answer3) else none) ++ [.confirmed 0 1, .settled])
    -- 2a3: the integrity verification fails
    ++ S3 [.receives 0 corrupted, .protects .integrity (integrity c3 1 1 corrupted), .computesXMac (mac 5), .verified false, .indicatesFailure (f != 24), .discards]
    -- 2a4: SCGFailureInformationNR
    ++ (if f = 24 then S1 [.settled] else S1 (protectedUp c1 2 1 (rrc 6) (mac 6) ++ [.confirmed 0 2, .settled]))
    -- 3a1 and 3a2
    ++ D (verifiedDown cd 0 (sdu 1) (mac 7) ++ (if f = 32 then protectedUp cd 1 0 (sdu 1) [] (some none) else protectedUp cd 1 0 (sdu 1) (mac 8)) ++ [.confirmed 0 1, .settled])

def c321 : Case where
  id := "7.1.3.2.1"
  cites := ["38.323 5.9", "38.323 5.2.2.1", "33.501 5.6.2", "33.501 D.3.1", "38.331 5.7.3.1", "38.331 5.7.3.2", "38.331 5.7.3.3"]
  expected := t321 0
  forbidden := [
    ⟨"Steps 1a2 and 1b2: the answer on SRB1 is not integrity protected, and its MAC-I is 0", t321 12⟩,
    ⟨"Step 2a2: the MAC-I of the answer on SRB3 is computed with the KRRCint of SRB1, from the master key", t321 22⟩,
    ⟨"Step 2a4: PDCP does not indicate the integrity verification failure on SRB3, so the failure is not reported on SRB1", t321 24⟩,
    ⟨"Step 3a2: the PDU looped back on the DRB is not integrity protected, and has no MAC-I", t321 32⟩]
  left := ["That the MAC-I is the one that 128-NIA1 (SNOW 3G) gives: an algorithm is a number, and the MAC-I are made up.",
    "The failure type srb3-IntegrityFailure, and all that the RRC messages say."]

/-! 7.1.3.2.6. The integrity algorithm is a PIXIT parameter, not null: here AES. Two bearers, of 18 bits: MCG DRB1 (the DRB identity of the default EPS bearer is taken as 1) and SCG DRB2.
The test has keyToUse = secondary for both, though one is an MCG DRB, in EN-DC, whose key would rather be the master one. This is kept: both have the keys 7 and 8. -/

def t326 (f : Nat) : List Event :=
  let c (i : Nat) := { am with identity := i, security := { ciphering := ka 2 8, integrity := ka 2 7 } }
  let M := (·.map ("UE MCG DRB1", ·)); let S := (·.map ("UE SCG DRB2", ·))
  let back := dataPdu (c 2) 18 0 (sdu 2) (mac 4)
  run <| M [.configured (c 1)] ++ S [.configured (c 2)]
    -- 1 and 2
    ++ M (verifiedDown (c 1) 0 (sdu 1) (mac 1) ++ (if f = 2 then protectedUp (c 1) 1 0 (sdu 1) [] (some none) else protectedUp (c 1) 1 0 (sdu 1) (mac 2)) ++ [.confirmed 0 1, .settled])
    -- 3 and 4
    ++ S (verifiedDown (c 2) 0 (sdu 2) (mac 3) ++ protectedUp (c 2) 2 0 (sdu 2) (mac 4) (if f = 4 then some (integrity (c 1) 0 0 back) else none) ++ [.confirmed 0 2, .settled])

def c326 : Case where
  id := "7.1.3.2.6"
  cites := ["33.401 7.3.3", "33.401 7.3.4", "36.300 14.1", "36.331 5.3.1.2"]
  expected := t326 0
  forbidden := [
    ⟨"Step 2: the PDU looped back on the MCG DRB is not integrity protected, and has no MAC-I", t326 2⟩,
    ⟨"Step 4: the MAC-I of the PDU looped back on the SCG DRB is computed with the BEARER of the MCG DRB, 0 and not 1", t326 4⟩]
  left := ["That the MAC-I is the one that the algorithm gives: an algorithm is a number, and the MAC-I are made up."]

/-- Ciphering: a PDU comes and is deciphered; an SDU is sent. -/
def cipheredDown (c : PdcpConfig) (sn : Nat) (s : Octets) (m : Octets) : List PdcpAct :=
  let p := dataPdu c c.sendBits sn s m
  [.receives 0 p, .protects .ciphering (ciphering c sn 1 p), .delivers s]
def cipheredUp (c : PdcpConfig) (id sn : Nat) (s : Octets) (m : Octets) (use : Option SecurityUse → Option SecurityUse := fun u => u) : List PdcpAct :=
  let p := dataPdu c c.sendBits sn s m
  [.sduFromAbove id s {}, .submits 0 p, .protects .ciphering (use (ciphering c sn 0 p)), .confirmed 0 id, .settled]

/-! 7.1.3.3.1. The connectivity is EN-DC: it is the one, with NGEN-DC, that goes through steps 1a, 2a, 3 and 4. For PDCP, steps 1b1 and 1b2 (NR) are the same as 1a1 and 1a2.
MCG DRB1 has the master key, SCG DRB2 the secondary one. The integrity algorithm of the SRB is not said: AES here. -/

def t331 (f : Nat) : List Event :=
  let c1 := srb 1 { ciphering := ka 1 2, integrity := ka 2 1 }
  let cm := { am with security := { ciphering := ka 1 4 } }
  let cs := { am with identity := 2, security := { ciphering := ka 1 8 } }
  let S1 := (·.map ("UE SRB1", ·)); let M := (·.map ("UE MCG DRB1", ·)); let S := (·.map ("UE SCG DRB2", ·))
  run <| S1 [.configured c1] ++ M [.configured cm] ++ S [.configured cs]
    -- 1a1 and 1a2
    ++ S1 (cipheredDown c1 0 (rrc 1) (mac 1) ++ cipheredUp c1 1 0 (rrc 2) (mac 2) (if f = 12 then fun _ => none else id))
    -- 2a1 and 2a2
    ++ S (cipheredDown cs 0 (sdu 1) [] ++ cipheredUp cs 1 0 (sdu 1) [] (if f = 22 then (·.map fun u => { u with direction := 1 }) else id))
    -- 3 and 4
    ++ M (cipheredDown cm 0 (sdu 2) [] ++ cipheredUp cm 2 0 (sdu 2) [] (if f = 4 then fun _ => none else id))

def c331 : Case where
  id := "7.1.3.3.1"
  cites := ["38.323 5.8", "33.501 5.6.1", "33.501 D.2.1.1", "36.331 6.3.2"]
  expected := t331 0
  forbidden := [
    ⟨"Steps 1a2 and 1b2: the answer on SRB1 is not ciphered", t331 12⟩,
    ⟨"Step 2a2: the PDU looped back on the SCG DRB is ciphered with DIRECTION 1, the one of the downlink", t331 22⟩,
    ⟨"Step 4: the PDU looped back on the MCG DRB is not ciphered", t331 4⟩]
  left := ["That the ciphered octets are those that 128-NEA1 (SNOW 3G) gives: PDUs are written before ciphering, and an algorithm is a number."]

/-! ### 7.1.3.4.1  Lossless handover

SDU#k has the SN k of the downlink. The first PDUs are 0 to 4, and all come back with the same SN.
#7 waits for #6 from step 20 to step 29, through the second handover: t-Reordering must not expire before. The test does not give its value. -/

def t341 (f : Nat) : List Event :=
  let start : List PdcpAct := [.configured am]
    -- 1 to 6. The SS does not acknowledge #2 to #4.
    ++ loopAck 0 0 0 ++ loopAck 1 1 1 ++ loop 2 2 2 ++ loop 3 3 3 ++ loop 4 4 4
    -- 8 to 11
    ++ [.reestablishmentAsked (key am 2)] ++ (if f = 11 then [] else [.submits 0 (statusReport 5 [])])
    -- 12 to 15. The report of the SS tells nothing new: #0 and #1 were acknowledged. The UE may submit #2 to #4 before it comes: only the grants of the test make them pass after it.
    ++ [.receives 0 (statusReport 2 [])]
    ++ [2, 3, 4].flatMap (fun m => if f = 15 ∧ m = 3 then [] else [.submits 0 (pdu m (sdu m))])
    ++ [.settled]
  if f = 15 then course start else
  let start := start ++ [.confirmed 0 2, .confirmed 0 3, .confirmed 0 4]
    -- 16 to 20
    ++ loopAck 5 5 5 ++ [.receives 0 (pdu 7 (sdu 7))]
  -- 21. The test looks for "PDU#7"; in this course the UE gives it the SN 6.
  if f = 21 then course (start ++ [.delivers (sdu 7)] ++ up 7 6 (sdu 7) ++ [.settled]) else
  let start := start ++ [.settled]
    -- 23 to 27. #7 is the first bit of the bitmap.
    ++ [.reestablishmentAsked (key am 3), .submits 0 (statusReport 6 [true]), .receives 0 (statusReport 6 [])]
    -- 28A
    ++ [.receives 0 (pdu 5 (sdu 5))]
  -- 28B. The test looks for the SN 5; a UE that delivers #5 again sends it back as a new SDU, with the SN 6.
  if f = 28 then course (start ++ [.delivers (sdu 5)] ++ up 105 6 (sdu 5) ++ [.settled]) else
  course <| start ++ [.discards, .settled, .receives 0 (pdu 6 (sdu 6))]
    -- 30 and 31
    ++ (if f = 30 then [.delivers (sdu 7), .delivers (sdu 6)] ++ upAck 7 6 ++ upAck 6 7
        else if f = 31 then .delivers (sdu 6) :: upAck 6 6
        else [.delivers (sdu 6), .delivers (sdu 7)] ++ upAck 6 6 ++ upAck 7 7) ++ [.settled]

def c341 : Case where
  id := "7.1.3.4.1"
  cites := ["38.323 5.1.2", "38.323 5.2.2.1", "38.323 5.3", "38.323 5.4.1", "38.323 5.4.2", "38.323 7.1", "38.331 5.3.5.3", "38.331 5.3.5.5.1", "38.331 5.3.5.5.2"]
  expected := t341 0
  forbidden := [
    ⟨"Step 11: no PDCP status report after the handover", t341 11⟩,
    ⟨"Step 15: PDU#3, not acknowledged, is not retransmitted; cut there, because it would be due again at the second handover", t341 15⟩,
    ⟨"Step 21: SDU#7 is delivered though SDU#6 is missing; cut there", t341 21⟩,
    ⟨"Step 28B: SDU#5, already received, is delivered a second time; cut there", t341 28⟩,
    -- The verdict of step 31 fails too: the two SDUs come back in the wrong order.
    ⟨"Step 30: SDU#7 is delivered before SDU#6, and takes the SN 6", t341 30⟩,
    ⟨"Step 31: SDU#7, received before the second handover, is not delivered after SDU#6", t341 31⟩]
  left := ["The cell on which each PDU passes."]

/-! ### 7.1.3.4.2  Handover that is not lossless

One verdict for two test purposes: one forbidden course for each. -/

def t342 (f : Nat) : List Event :=
  let down (k sn : Nat) : List PdcpAct := [.receives 1 (pdu sn (sdu k)), .delivers (sdu k)]
  course <| [.configured um]
    -- 1 to 3
    ++ down 0 0 ++ up 0 0 (sdu 0) ++ down 1 1 ++ up 1 1 (sdu 1)
    -- 4
    ++ [.reestablishmentAsked (key um 2)]
    ++ (if f = 0 then [.initially .txNext 0, .initially .rxNext 0, .initially .rxDeliv 0] else [])
    -- 6 and 7
    ++ (if f = 2 then [.receives 1 (pdu 0 (sdu 2)), .discards] else down 2 0 ++ up 2 (if f = 1 then 2 else 0) (sdu 2)) ++ [.settled]

def c342 : Case where
  id := "7.1.3.4.2"
  cites := ["38.323 5.1.2"]
  expected := t342 0
  forbidden := [
    ⟨"Step 7, first test purpose: PDU#2 has SN 2 and not 0, TX_NEXT was not reset", t342 1⟩,
    ⟨"Step 7, second test purpose: RX_DELIV was not reset, and PDU#2, with SN 0, is discarded as already received", t342 2⟩]

/-! ### 7.1.3.4.3  DAPS handover

Link 0 is the source cell, NR Cell 1, and link 1 the target cell, NR Cell 2. Once the source is released, the only link left, the one of NR Cell 2, is link 0.
The message of step 1 changes no key: both cells have the same security. `switchAsked` comes with the end of the random access, step 4. -/

def t343 (f : Nat) : List Event :=
  let daps := { am with links := [{ kind := .am }, { kind := .am, target := true }], daps := true, targetSecurity := am.security }
  let p := pdu 0 (sdu 0)
  let report := statusReport 1 []
  course <| [.configured am]
    -- 1
    ++ [.reconfigured daps]
    -- 2 and 3. The SS does not acknowledge.
    ++ [.receives 0 p, .delivers (sdu 0), .sduFromAbove 0 (sdu 0) {}, .submits (if f = 3 then 1 else 0) p]
    -- 4 to 7. The two PDUs can come in any order; 38.323 5.4.1 puts the report first.
    ++ [.switchAsked] ++ (if f = 7 then [] else [.submits 1 report]) ++ (if f = 6 then [] else [.submits 1 p]) ++ [.settled]
    ++ (if f = 6 then [] else [.confirmed 1 0])
    -- 8 to 10
    ++ [.reconfigured { am with dapsSourceRelease := true }] ++ (if f = 10 then [] else [.submits 0 report]) ++ [.settled]

def c343 : Case where
  id := "7.1.3.4.3"
  cites := ["38.331 5.3.5.5.2", "38.323 4.2.2", "38.323 5.4.1", "38.323 5.8", "38.323 5.9", "38.323 5.13"]
  expected := t343 0
  forbidden := [
    ⟨"Step 3: before the uplink data switching, the PDU goes to the target cell and not to the source cell", t343 3⟩,
    ⟨"Step 6: after the uplink data switching, the PDU that the source cell did not acknowledge is not retransmitted to the target cell", t343 6⟩,
    ⟨"Step 7: no PDCP status report when the uplink data switching is requested", t343 7⟩,
    ⟨"Step 10: no PDCP status report when the source cell is released", t343 10⟩]

/-! ### 7.1.3.5.1  Discard

SDUs of 43, 59, 75, 91 and 107 octets, for PDUs of 46, 62, 78, 94 and 110. The SNs of the last two are 3 and 4 here, as 38.323 5.2.1 gives them; the test does not check them (note 1). -/

/-- SDU of the k-th PDU, k from 0. -/
def sized (k : Nat) : Octets := sdu (k + 1) (43 + 16 * k)
/-- It comes by the UM DRB, and is given back; it waits in PDCP. -/
def waits (k sn : Nat) (s : Octets) : List PdcpAct := [.receives 1 (pdu sn s), .delivers s, .sduFromAbove k s {}]

/-- The course of the UM DRB, the same in 7.1.3.5.14. `kept`: SDU#3 is not discarded. `lost`: this one of the last two is not sent. -/
def discards3 (kept : Bool := false) (lost : Option Nat := none) : List PdcpAct :=
  [.configured { um with discardTimer := true }]
    ++ [0, 1, 2].flatMap (fun k => waits k k (sized k))
    ++ [0, 1, 2].flatMap (fun k => [.discardExpires k, .keepsSdu k (kept && k = 2)])
    ++ [3, 4].flatMap (fun k => waits k k (sized k))
    ++ (if kept then [.submits 0 (pdu 2 (sized 2))] else [])
    ++ [3, 4].flatMap (fun k => if lost = some k then [] else [.submits 0 (pdu k (sized k))]) ++ [.settled]

def c351 : Case where
  id := "7.1.3.5.1"
  cites := ["38.323 5.3"]
  expected := course discards3
  forbidden := [
    ⟨"Step 7: the first PDU is PDU#3, of 78 octets, though the discard timer of its SDU expired", course (discards3 (kept := true))⟩,
    ⟨"Step 8: PDU#5 is not sent, though the discard timer of its SDU did not expire", course (discards3 (lost := some 4))⟩]
  left := ["The value of the discard timer, 500 ms: the course only says when it expires."]

/-! ### 7.1.3.5.12  PDCP SN gap report

The table of PDCP parameters does not configure sn-GapReport; 38.323 5.16.2 does not ask for it in order to receive a report. `gapReport` is left `false`. -/

def t3512 (f : Nat) : List Event :=
  let gap (after : List Nat) (bits : Nat) := gapReport 3 ((List.range bits).map fun i => (i + 4) ∈ after)      -- it says that 3 and these are discarded
  let cut (l : List PdcpAct) := course (l ++ [.settled])
  let l : List PdcpAct := [.configured am]
    -- 1 to 3
    ++ loopAck 0 0 0 ++ [.receives 0 (pdu 2 (sdu 2)), .starts]
    -- 5. #3 and #4 are discarded; #1 is still missing.
    ++ [.receives 0 (gap [4] 8)]
  if f = 61 then cut (l ++ [.delivers (sdu 2)] ++ upAck 2 1) else
  let l := l ++ [.has .rxDeliv 1, .settled, .reorderingExpires]
  -- 6
  if f = 62 then cut l else
  let l := l ++ [.delivers (sdu 2), .has .rxDeliv 5] ++ upAck 2 1
    -- 7
    ++ [.receives 0 (pdu 5 (sdu 5))]
  -- 8
  if f = 8 then cut l else
  let l := l ++ [.delivers (sdu 5)] ++ upAck 5 2
    -- 9 to 11. Now #6 is discarded too, the only one missing before #7, and #8.
    ++ [.receives 0 (pdu 7 (sdu 7)), .starts, .receives 0 (gap [4, 6, 8] 8)]
  -- 12
  if f = 12 then cut (l ++ [.settled, .reorderingExpires, .delivers (sdu 7)] ++ upAck 7 3) else
  let l := l ++ [.delivers (sdu 7), .has .rxDeliv 9] ++ upAck 7 3
    -- 13 and 14. #8 comes, though it was said to be discarded.
    ++ [.receives 0 (pdu 8 (sdu 8))]
  if f = 14 then cut (l ++ [.delivers (sdu 8)] ++ upAck 8 4) else
  let l := l ++ [.discards, .settled]
    -- 15 to 17
    ++ [.receives 0 (gap [4, 6, 8, 10] 8), .has .rxDeliv 9, .starts, .receives 0 (pdu 9 (sdu 9))]
  -- 18
  if f = 18 then cut l else
  let l := l ++ [.delivers (sdu 9), .has .rxDeliv 11] ++ upAck 9 4
    -- 19 and 20
    ++ [.receives 0 (pdu 10 (sdu 10))]
  if f = 20 then cut (l ++ [.delivers (sdu 10)] ++ upAck 10 5) else
  let l := l ++ [.discards, .settled]
    -- 21. #12 is discarded, and #11 missing.
    ++ [.receives 0 (gap [4, 6, 8, 10, 12] 16)]
  if f = 241 then cut (l ++ [.has .rxNext 11, .runs false, .receives 0 (pdu 11 (sdu 11)), .delivers (sdu 11)] ++ upAck 11 5) else
  let l := l ++ [.has .rxNext 13, .starts]
    -- 22 to 24
    ++ [.reorderingExpires, .has .rxDeliv 13, .receives 0 (pdu 11 (sdu 11))]
  if f = 242 then cut (l ++ [.delivers (sdu 11)] ++ upAck 11 5) else cut (l ++ [.discards])

def c3512 : Case where
  id := "7.1.3.5.12"
  cites := ["38.323 5.2.2.1", "38.323 5.2.2.2", "38.323 5.16.2", "38.323 6.1.2", "38.323 6.2.3.5", "38.323 6.3.8", "38.323 6.3.15", "38.323 6.3.16"]
  expected := t3512 0
  -- All are cut after the fault: it changes what is delivered later.
  forbidden := [
    ⟨"Step 6, check 2: SDU#2 is delivered when the gap report comes, before t-Reordering expires, though SDU#1 is missing", t3512 61⟩,
    ⟨"Step 6, check 1: SDU#2 is not delivered when t-Reordering expires", t3512 62⟩,
    ⟨"Step 8: SDU#5 is not delivered, as if SDU#3 and SDU#4, discarded, were still missing", t3512 8⟩,
    ⟨"Step 12: SDU#7 is not delivered when the gap report comes, only when t-Reordering expires", t3512 12⟩,
    ⟨"Step 14: SDU#8, which was said to be discarded, is delivered", t3512 14⟩,
    ⟨"Step 18: SDU#9 is not delivered when it comes, before t-Reordering expires", t3512 18⟩,
    ⟨"Step 20: SDU#10, which was said to be discarded, is delivered", t3512 20⟩,
    ⟨"Step 24, RX_NEXT: the gap report does not update RX_NEXT, so t-Reordering does not start, and SDU#11 is delivered", t3512 241⟩,
    ⟨"Step 24, RX_DELIV: SDU#11 is delivered though t-Reordering expired before", t3512 242⟩]
  left := ["The measured times T1 to T6: the course only says whether t-Reordering expires before or after."]

/-! ### LTM cell switch: 7.1.3.5.13, 7.1.3.5.14, 7.1.3.5.14A.1 and 7.1.3.5.15 -/

/-- In 7.1.3.5.13, .14A.1 and .15, statusReportRequired is absent. -/
def silent : PdcpConfig := { am with statusReport := false }

/-- SDUs are delivered, those of `ks`, then sent back with SNs from 0. -/
def back (ks : List Nat) : List PdcpAct := ks.map (fun k => .delivers (sdu k)) ++ (ks.zipIdx.flatMap fun (k, sn) => upAck k sn)

/-- 7.1.3.5.13. `ks`: what is delivered when t-Reordering expires. A UE could also see the timer expire before the switch; the test waits after it (step 16). -/
def t3513 (ks : List Nat) : List Event := course <| [.configured silent]
    -- 3 and 4
    ++ [.receives 0 (pdu 1 (sdu 1)), .starts, .receives 0 (pdu 2 (sdu 2))]
    -- 9: 160 ms, no more 750 ms
    ++ [.reorderingChanged, .starts]
    -- 14: the cell switch
    ++ [.recoveryAsked [0], .runs true, .settled]
    -- 16 to 20
    ++ [.reorderingExpires] ++ back ks ++ [.settled]

def c3513 : Case where
  id := "7.1.3.5.13"
  cites := ["38.331 5.3.5.18.6", "38.323 5.2.2.1", "38.323 5.2.2.2", "38.323 5.2.2.3", "38.323 7.1", "38.323 7.3"]
  -- The second test purpose says that the new value is taken into account "at the next LTM cell switch"; step 9 says that the timer restarts at step 9, and note 1 counts on it. The course follows step 9.
  expected := t3513 [1, 2]
  forbidden := [
    -- Step 20 fails too: SDU#2 then has the SN 0.
    ⟨"Step 19: SDU#1 is lost with the cell switch, and is not delivered when t-Reordering expires", t3513 [2]⟩,
    ⟨"Step 20: SDU#2 is lost with the cell switch, and is not delivered when t-Reordering expires", t3513 [1]⟩]
  left := ["Step 13: the PRACH preamble on NR Cell 2.", "That the timer runs with the new value, 160 ms, and the 750 ms of note 1: the course only says that the timer starts again, and when it expires."]

/- 7.1.3.5.14. The discard timers go on through the cell switch, which comes after the first three SDUs. The DRB is UM: nothing is asked of PDCP at the switch, so nothing is written. The value is 1500 ms. -/
def c3514 : Case where
  id := "7.1.3.5.14"
  cites := ["38.331 5.3.5.18.6", "38.321 5.18.35", "38.323 5.3", "38.323 7.1", "38.323 7.2", "38.323 7.3"]
  expected := course discards3
  forbidden := [
    ⟨"Step 14: the first PDU on NR Cell 3 is PDU#3, of 78 octets, though the discard timer of its SDU expired", course (discards3 (kept := true))⟩,
    ⟨"Step 15: PDU#5 is not sent, though the discard timer of its SDU did not expire", course (discards3 (lost := some 4))⟩]
  left := ["Step 16: the RRCReconfigurationComplete on NR Cell 3.", "The cell switch, and the cell on which each PDU passes: PDCP is told nothing.", "The value of the discard timer, 1500 ms."]

/-- 7.1.3.5.14A.1 and 7.1.3.5.15: the cell switch comes when SDU#1 and SDU#2 wait for SDU#0. `ks`: what is delivered when it comes. -/
def switched (ks : List Nat) : List Event := course <| [.configured silent]
    -- 3 and 4
    ++ [.receives 0 (pdu 1 (sdu 1)), .starts, .receives 0 (pdu 2 (sdu 2))]
    -- 12: the cell switch
    ++ [.recoveryAsked [0], .has .rxDeliv 0, .has .rxNext 3, .runs true, .settled]
    -- 14 to 17
    ++ [.receives 0 (pdu 0 (sdu 0))] ++ back ks ++ [.settled]

def switchFaults : List Forbidden := [
  -- An SDU lost shifts the SNs of the next ones, so their verdicts fail too.
  ⟨"Step 15: SDU#0 is not delivered, but SDU#1 and SDU#2 are", switched [1, 2]⟩,
  ⟨"Step 16: SDU#1, received before the cell switch, is not delivered", switched [0, 2]⟩,
  ⟨"Step 17: SDU#2, received before the cell switch, is not delivered", switched [0, 1]⟩]

/- The title speaks of a Master Key; no step and no message changes it, and nothing is written of it. Step 14 names NR Cell 3, the SCell. -/
def c3514A : Case where
  id := "7.1.3.5.14A.1"
  cites := ["38.331 5.3.5.18.6", "38.323 5.2.2.1", "38.323 5.2.2.2", "38.323 5.2.2.3"]
  expected := switched [0, 1, 2]
  forbidden := switchFaults
  left := ["The cell on which each PDU passes."]

/- The same with a cell of the SCG, from NR Cell 10 to NR Cell 30. -/
def c3515 : Case where
  id := "7.1.3.5.15"
  cites := ["38.331 5.3.5.18.6", "38.323 5.2.2.1", "38.323 5.2.2.2", "38.323 5.2.2.3"]
  expected := switched [0, 1, 2]
  forbidden := switchFaults
  left := ["The cell on which each PDU passes."]

/-! ### 7.1.3.5.1a  Extended discard timer

discardTimerExt2, 2000 ms, holds instead of discardTimer, 500 ms. When the 500 ms have passed, step 2, no timer has expired, so nothing is written.
The PDU of 94 octets has the SN 2, as 38.323 5.2.1 gives it; the test does not check it (note 1). -/

def t351a (f : Nat) : List Event := course <| [.configured { um with discardTimer := true }]
    -- 1 to 4
    ++ waits 0 0 (sdu 1 43) ++ (if f = 4 then [.keepsSdu 0 false] else [.submits 0 (pdu 0 (sdu 1 43))]) ++ [.settled]
    -- 6 and 7
    ++ waits 1 1 (sdu 2 59) ++ [.discardExpires 1, .keepsSdu 1 (f = 10)]
    -- 8 to 10
    ++ waits 2 2 (sdu 3 91) ++ (if f = 10 then [.submits 0 (pdu 1 (sdu 2 59))] else []) ++ [.submits 0 (pdu 2 (sdu 3 91)), .settled]

def c351a : Case where
  id := "7.1.3.5.1a"
  cites := ["38.323 5.3", "38.323 7.1", "38.323 6.3.5", "38.323 7.3", "38.331 6.3.2"]
  expected := t351a 0
  forbidden := [
    ⟨"Step 4: the SDU is discarded after 500 ms, when its discard timer has not expired", t351a 4⟩,
    ⟨"Step 10: the first PDU has 62 octets, though the discard timer of its SDU expired", t351a 10⟩]
  left := ["The values of discardTimer and discardTimerExt2, and that the second holds: the course only says when the discard timer expires."]

/-! ### 7.1.3.5.2  Split DRB

Link 0 is the RLC entity of the MCG, link 1 the one of the SCG; the SS sends on link 1. The course starts with the configuration that step 0A gives: the primary path before it is not said.
`pendingInAll`: what waits is the only SDU, counted here as its PDCP Data PDU, 64 or 164 octets. A UE that counts the SDU alone has 3 octets less, which changes nothing.
At steps 4 and 8 the UE may choose its path. The course takes the primary one at step 4 and the secondary one at step 8; every other choice is as right. -/

def t352 (f : Nat) : List Event :=
  let c := { am with links := [{ kind := .am }, { kind := .am }], split := true, primary := 0, splitSecondary := some 1, splitThreshold := some 100, discardTimer := true }
  /- The SDU k comes and goes back through these links; if through none, its timer expires. -/
  let pass (k size : Nat) (links : List Nat) : List PdcpAct :=
    let s := sdu k (size - 3)
    [.receives 1 (pdu k s), .delivers s, .sduFromAbove k s {}] ++ links.flatMap (fun l => [.submits l (pdu k s), .pendingInAll size])
      ++ [.settled] ++ (match links with | [] => [.discardExpires k] | l :: _ => [.confirmed l k])
  course <| [.configured c]
    -- 1 and 2
    ++ pass 0 64 (if f = 2 then [] else if f = 21 then [0, 1] else [0])
    -- 2A to 2D
    ++ [.reconfigured { c with primary := 1, splitSecondary := some 0 }] ++ pass 1 64 (if f = 3 then [] else if f = 31 then [1, 0] else [1])
    -- 3 and 4
    ++ pass 2 164 (if f = 4 then [] else if f = 42 then [1, 0] else [1])
    -- 5 to 8
    ++ [.reconfigured { c with primary := 1, splitSecondary := some 0, splitThreshold := some 0 }] ++ pass 3 64 (if f = 8 then [] else if f = 82 then [0, 1] else [0])

def c352 : Case where
  id := "7.1.3.5.2"
  cites := ["38.323 5.2.1"]
  expected := t352 0
  forbidden := [
    ⟨"Step 2: below the threshold, the PDU is not sent on the primary RLC entity, nor on the other", t352 2⟩,
    ⟨"Table 2, step 1, with step 2: below the threshold, the PDU is sent on the secondary RLC entity too", t352 21⟩,
    ⟨"Step 2D: the primary path has changed, and the PDU is not sent", t352 3⟩,
    ⟨"Table 2, step 1, with step 2D: below the threshold, the PDU is sent on the secondary RLC entity too", t352 31⟩,
    ⟨"Steps 4a1 and 4b1: above the threshold, the PDU is sent on neither RLC entity", t352 4⟩,
    ⟨"Steps 4a2 and 4b2: above the threshold, the PDU is sent on both RLC entities", t352 42⟩,
    ⟨"Steps 8a1 and 8b1: with a threshold of 0, the PDU is sent on neither RLC entity", t352 8⟩,
    ⟨"Steps 8a2 and 8b2: with a threshold of 0, the PDU is sent on both RLC entities", t352 82⟩]
  left := ["The value of the discard timer, 500 ms."]

/-! ### 7.1.3.5.3  Data recovery

The connectivity is EN-DC: the bearer keeps one RLC entity, on the PSCell. In NR-DC it becomes a split bearer, and the same PDUs go to the RLC entity of the PCell. -/

def t353 (again : List Nat) : List Event := course <| [.configured am]
    -- 3 and 4, without acknowledgement
    ++ [0, 1, 2].flatMap (fun k => loop k k k)
    -- 5 to 8
    ++ [.settled, .recoveryAsked [0], .submits 0 (statusReport 3 [])]
    -- 9
    ++ again.map (fun k => .submits 0 (pdu k (sdu k))) ++ [.settled] ++ again.map (fun k => .confirmed 0 k)

def c353 : Case where
  id := "7.1.3.5.3"
  cites := ["38.323 5.2.1", "38.323 5.4.1", "38.323 5.5", "38.331 5.3.5.4.3"]
  expected := t353 [0, 1, 2]
  forbidden := [
    ⟨"Step 9, k = 1: PDU#1, not acknowledged, is not retransmitted", t353 [0, 2]⟩,
    ⟨"Step 9, k = 0 to 2: the PDUs are not retransmitted in ascending order of COUNT", t353 [2, 1, 0]⟩]

/-! ### 7.1.3.5.4  Reordering

SNs of 18 bits, so X = 131072, half of the SN space. RX_DELIV is 0: 38.323 5.2.2.1 gives RCVD_HFN = -1, a COUNT that does not exist, below the window. The test calls it out of the window. -/

def t354 (f : Nat) : List Event :=
  let cut (l : List PdcpAct) := course (l ++ [.settled])
  /- These SDUs are delivered, and sent back with SNs from this one. -/
  let out (sn : Nat) (ks : List Nat) : List PdcpAct := ks.map (fun k => .delivers (sdu k)) ++ (ks.zipIdx.flatMap fun (k, i) => upAck k (sn + i))
  -- 1 and 2
  let l : List PdcpAct := [.configured am, .receives 0 (pdu 131072 (sdu 6))]
  if f = 2 then cut (l ++ out 0 [6]) else
  let l := l ++ [.discards, .settled]
    -- 3 to 6
    ++ [.receives 0 (pdu 1 (sdu 1)), .starts, .receives 0 (pdu 2 (sdu 2)), .stores, .receives 0 (pdu 0 (sdu 0))]
  -- 7 to 9
  if f = 7 then cut (l ++ out 0 [1, 2]) else if f = 8 then cut (l ++ out 0 [0, 2]) else if f = 9 then cut (l ++ out 0 [0, 1]) else
  let l := l ++ [.delivers (sdu 0), .delivers (sdu 1), .delivers (sdu 2), .stops] ++ upAck 0 0 ++ upAck 1 1 ++ upAck 2 2
    -- 10 to 13
    ++ [.receives 0 (pdu 4 (sdu 4)), .starts, .receives 0 (pdu 7 (sdu 7)), .receives 0 (pdu 3 (sdu 3))]
  -- 14 and 15. The test does not check the SNs there.
  if f = 14 then cut (l ++ out 3 [4]) else if f = 15 then cut (l ++ out 3 [3]) else
  -- 16
  if f = 161 then cut (l ++ out 3 [3, 4, 7]) else
  let l := l ++ [.delivers (sdu 3), .delivers (sdu 4), .starts] ++ upAck 3 3 ++ upAck 4 4 ++ [.settled, .reorderingExpires]
  if f = 162 then cut l else
  let l := l ++ out 5 [7]
    -- 17 to 19
    ++ [.receives 0 (pdu 9 (sdu 9)), .starts, .reorderingChanged]
  -- 21
  if f = 211 then cut (l ++ out 6 [9]) else
  let l := l ++ [.starts, .settled, .reorderingExpires]
  if f = 212 then cut l else cut (l ++ out 6 [9])

def c354 : Case where
  id := "7.1.3.5.4"
  cites := ["38.323 5.2.2.1", "38.323 5.2.2.2", "38.323 5.2.2.3"]
  expected := t354 0
  -- All are cut after the fault. An SDU lost shifts the SNs of the next ones: at step 7, those of steps 8 and 9 are wrong too, and at step 8, that of step 9.
  forbidden := [
    ⟨"Step 2: the SDU whose COUNT is out of the window is delivered", t354 2⟩,
    ⟨"Step 7: SDU#0 is not delivered, but SDU#1 and SDU#2 are", t354 7⟩,
    ⟨"Step 8: SDU#1, stored, is not delivered after SDU#0", t354 8⟩,
    ⟨"Step 9: SDU#2, stored, is not delivered after SDU#1", t354 9⟩,
    ⟨"Step 14: SDU#3 is not delivered, but SDU#4 is", t354 14⟩,
    ⟨"Step 15: SDU#4, stored, is not delivered after SDU#3", t354 15⟩,
    ⟨"Step 16, check 2: SDU#7 is delivered with SDU#4, before t-Reordering expires", t354 161⟩,
    ⟨"Step 16, check 1: SDU#7 is not delivered when t-Reordering expires", t354 162⟩,
    ⟨"Step 21, check 2: SDU#9 is delivered when t-Reordering is reconfigured, before it expires", t354 211⟩,
    ⟨"Step 21, check 1: SDU#9 is not delivered when t-Reordering expires", t354 212⟩]
  left := ["The measured times T1 to T4 and the values of t-Reordering, 300 then 750 ms: the course only says when the timer starts and expires."]

/-! ### Duplication: 7.1.3.5.5 and 7.1.3.5.6

What the last step looks for, a copy sent after the other one is acknowledged, is the work of RLC. For PDCP the fault is not to indicate the discard to the RLC entity, or to submit the PDU again. -/

/-- SDU#k comes on link 0, and goes back through these links. -/
def copies (k : Nat) (links : List Nat) : List PdcpAct :=
  [.receives 0 (pdu k (sdu k)), .delivers (sdu k), .sduFromAbove k (sdu k) {}] ++ links.map (fun l => .submits l (pdu k (sdu k)))

/- 7.1.3.5.5, in NR-DC. Link 0 is the MCG RLC entity, the primary one, and link 1 the SCG one, the split secondary one. The test does not say how the preamble configures pdcp-Duplication: step 2 needs it configured, and not active yet. -/
def t355 (f : Nat) : List Event :=
  let c := { am with links := [{ kind := .am }, { kind := .am }], split := true, splitSecondary := some 1, duplication := true }
  course <| [.configured c]
    -- 2 to 4A, without acknowledgement
    ++ [.duplicationForBearer true] ++ copies 0 (if f = 4 then [1] else if f = 41 then [0] else [0, 1]) ++ [.settled]
    -- 5 to 7
    ++ [.duplicationForBearer false] ++ copies 1 (if f = 7 then [] else [0]) ++ [.settled] ++ (if f = 7 then [] else [.confirmed 0 1])
    -- 8 to 8D, without acknowledgement
    ++ [.reconfigured { c with duplicationState := [1] }] ++ copies 2 (if f = 83 then [1] else if f = 84 then [0] else [0, 1]) ++ [.settled]
    -- 9 to 13. The PDU stays in the secondary RLC entity until it is discarded.
    ++ copies 3 [0, 1] ++ [.confirmed 0 3, .tells 1 (.discard 3) (f != 131)] ++ (if f = 132 then [.submits 0 (pdu 3 (sdu 3))] else []) ++ [.settled]

def c355 : Case where
  id := "7.1.3.5.5"
  cites := ["38.321 5.10", "38.321 6.1.3.10", "38.323 5.2.1", "38.323 5.11.1", "38.323 5.11.2", "38.331 5.3.5.6.4"]
  expected := t355 0
  forbidden := [
    ⟨"Step 4: duplication is active, and the PDU is not sent on the primary RLC entity", t355 4⟩,
    ⟨"Step 4A: duplication is activated by the MAC CE, and the PDU is not sent on the secondary RLC entity", t355 41⟩,
    ⟨"Step 7: duplication is deactivated, and the PDU is not sent on the primary RLC entity", t355 7⟩,
    ⟨"Step 8C: duplication is active, and the PDU is not sent on the primary RLC entity", t355 83⟩,
    ⟨"Step 8D: duplication is activated by RRC, and the PDU is not sent on the secondary RLC entity", t355 84⟩,
    ⟨"Step 13, secondary: the delivery is confirmed by the primary RLC entity, and the discard is not indicated to the secondary one", t355 131⟩,
    ⟨"Step 13, primary: the PDU is submitted a second time to the primary RLC entity, after the confirmation", t355 132⟩]
  left := ["That the secondary RLC entity really discards the PDU, and the grants that it does not have from step 9 to step 12."]

/- 7.1.3.5.6; its two subclauses, .6.1 and .6.2, have the same course with other carriers. Links 0, 1 and 2 are the RLC entities of NR Cell 1, the primary one, NR Cell 3 and NR Cell 6.
The table has duplicationState = {true, true, false}. With two secondary RLC entities, 38.331 reads the first two and ignores the third: duplication is active for both from step 1 on,
before the MAC CE of step 3A, and the PDU of step 2 goes on the three links. The test only checks the primary one there, and activates "all" at step 3A as if it was needed. The configuration of the table is kept. -/
def t356 (f : Nat) : List Event :=
  let c := { am with links := [{ kind := .am }, { kind := .am }, { kind := .am }], duplication := true, duplicationState := [1, 2] }
  course <| [.configured c]
    -- 2 and 3
    ++ copies 0 (if f = 3 then [1, 2] else [0, 1, 2]) ++ [.settled] ++ (if f = 3 then [] else [.confirmed 0 0, .tells 1 (.discard 0) true, .tells 2 (.discard 0) true])
    -- 3A to 4A, without acknowledgement
    ++ [.duplicationForLinks true [1, 2]] ++ copies 1 (if f = 34 then [1, 2] else if f = 4 then [0, 2] else if f = 41 then [0, 1] else [0, 1, 2]) ++ [.settled]
    -- 5 to 7, without acknowledgement
    ++ [.duplicationForLinks false [2]] ++ copies 2 (if f = 7 then [0, 1, 2] else [0, 1]) ++ [.settled]
    -- 15 to 21
    ++ copies 3 (if f = 21 then [0, 1, 2] else [0, 1]) ++ [.confirmed 0 3, .tells 1 (.discard 3) (f != 20)] ++ (if f = 19 then [.submits 0 (pdu 3 (sdu 3))] else []) ++ [.settled]

def c356 : Case where
  id := "7.1.3.5.6"
  cites := ["38.321 5.10", "38.321 6.1.3.11", "38.321 6.1.3.32", "38.323 5.2.1", "38.323 5.11.1", "38.323 5.11.2", "38.331 5.3.5.6.4"]
  expected := t356 0
  forbidden := [
    ⟨"Step 3: the PDU is not sent on the primary RLC entity", t356 3⟩,
    ⟨"Step 3D: duplication is active for all, and the PDU is not sent on the primary RLC entity", t356 34⟩,
    ⟨"Step 4: duplication is active for all, and the PDU is not sent on the RLC entity of NR Cell 3", t356 4⟩,
    ⟨"Step 4A: duplication is active for all, and the PDU is not sent on the RLC entity of NR Cell 6", t356 41⟩,
    ⟨"Step 7: the PDU is sent on the RLC entity of NR Cell 6, deactivated", t356 7⟩,
    ⟨"Step 19: the PDU is submitted a second time to the primary RLC entity, after the confirmation", t356 19⟩,
    ⟨"Step 20: the delivery is confirmed by the primary RLC entity, and the discard is not indicated to the RLC entity of NR Cell 3", t356 20⟩,
    -- The PDU goes to PDCP's lower layer at step 17; it is on the air, for lack of grants, at step 21.
    ⟨"Step 21: the PDU is submitted to the RLC entity of NR Cell 6, still deactivated", t356 21⟩]
  left := ["That the RLC entities really discard the PDU, and the grants that they do not have from step 15 to step 18."]

/-! ### 7.1.3.5.7  Ethernet header compression

CIDs of 15 bits. A is 0x0123 and B is 0x0045: they can have any value (note 2). The course starts with the configuration of step 1. That message has drb-ContinueEHC-DL and -UL and no reestablishPDCP,
though 38.331 only speaks of them for a re-establishment; they do nothing here.
The message of step 6 is named "PDCP Control PDU #0" in the table; its description, a PDCP Data PDU, is what is written. -/

def t357 (f : Nat) : List Event :=
  let c := { um with ehcSend := true, ehcReceive := true, ehcCidBits := 15, ehcMaxCid := some 32767, continueEhcSend := true, continueEhcReceive := true }
  -- Destination, source, length/type: 0x88B5, for local experiments.
  let header : Octets := [0x02, 0, 0, 0, 0, 0x01, 0x02, 0, 0, 0, 0, 0x02, 0x88, 0xB5]
  let payload (k : Nat) := sdu k 46
  let full (cid : Octets) (k : Nat) : Octets := cid ++ header ++ payload k
  let compressed (cid : Octets) (k : Nat) : Octets := match cid with | h :: t => (h + 0x80) :: t ++ payload k | [] => []
  let a : Octets := [0x01, 0x23]; let b : Octets := [0x00, 0x45]
  let given (k : Nat) : PdcpAct := .sduFromAbove k (header ++ payload k) { type := .ethernet, carriesIp := false }
  course <| [.configured c]
    -- 3 and 4
    ++ [.receives 1 (pdu 0 (full a 0)), .delivers (header ++ payload 0), .feedbackMade .ehcFeedback false a] ++ (if f = 4 then [] else [.submits 0 (feedbackPdu .ehcFeedback a)])
    -- 5
    ++ [given 0, .submits 0 (pdu 0 ((if f = 5 then compressed else full) b 0)), .settled]
    -- 6 and 7
    ++ [.receives 1 (pdu 1 (compressed a 1)), .delivers (header ++ payload 1), given 1, .submits 0 (pdu 1 ((if f = 7 then compressed else full) b 1)), .settled]
    -- 8
    ++ [.receives 1 (feedbackPdu .ehcFeedback b), .givesFeedback .ehcFeedback b true]
    -- 9 and 10
    ++ [.receives 1 (pdu 2 (compressed a 2)), .delivers (header ++ payload 2), given 2, .submits 0 (pdu 2 ((if f = 10 then full else compressed) b 2)), .settled]

def c357 : Case where
  id := "7.1.3.5.7"
  cites := ["38.323 5.12"]
  expected := t357 0
  forbidden := [
    ⟨"Step 4: the EHC feedback for the CID A is not sent", t357 4⟩,
    ⟨"Step 5: the first packet with the CID B has no full header", t357 5⟩,
    ⟨"Step 7: no feedback came for the CID B, and the packet has no full header", t357 7⟩,
    ⟨"Step 10: the feedback came for the CID B, and the packet still has a full header", t357 10⟩]

/-! ### Uplink data compression: 7.1.3.6.1, 7.1.3.6.4, 7.1.3.6.6, 7.1.3.6.7, 7.1.3.6.8 and 7.1.3.6.9

The SDUs are IP packets: IPv4, UDP and 16 octets of text. The size of the compression buffer is not in the tests: 2048 octets, without a dictionary.
The compressed blocks are real ones: `fresh k` and `next k` are what zlib gives for SDU#k with fixed Huffman codes and a sync flush, without its last four octets, 00 00 FF FF. `fresh`: the buffer has only zeros; `next`: it has the SDU before.
Another UE may give other blocks for the same SDU. The checksums are calculated below. -/

/-- SDU#k. The last octet is chosen so that the checksums differ. -/
def packet (k : Nat) : Octets :=
  [0x45, 0, 0, 44, 0, k.toUInt8, 0, 0, 64, 17, 246, (189 - k).toUInt8, 192, 0, 2, 1, 192, 0, 2, 2] ++ [0x30, 0x39, 0x30, 0x39, 0, 24, 0, 0]
    ++ [112, 97, 99, 107, 101, 116, 32, 110, 117, 109, 98, 101, 114, 32, (48 + k).toUInt8, [49, 52, 55, 50, 57].getD k 0]      -- "packet number 01"

/-- SDU#k compressed when the buffer has only zeros. -/
def fresh : Nat → Octets
  | 0 => [114, 101, 96, 208, 1, 209, 14, 130, 223, 246, 30, 96, 96, 98, 4, 98, 38, 3, 75, 3, 75, 6, 9, 6, 134, 130, 196, 228, 236, 212, 18, 133, 188, 210, 220, 164, 212, 34, 5, 3, 67, 0, 0]
  | 2 => [114, 101, 96, 208, 97, 96, 98, 96, 112, 16, 252, 182, 251, 0, 3, 19, 35, 16, 51, 25, 88, 26, 88, 50, 72, 48, 48, 20, 36, 38, 103, 167, 150, 40, 228, 149, 230, 38, 165, 22, 41, 24, 153, 3, 0]
  | 4 => [114, 101, 96, 208, 97, 96, 97, 96, 112, 16, 252, 182, 243, 0, 3, 19, 35, 16, 51, 25, 88, 26, 88, 50, 72, 48, 48, 20, 36, 38, 103, 167, 150, 40, 228, 149, 230, 38, 165, 22, 41, 152, 88, 2, 0]
  | _ => []

/-- SDU#k compressed when SDU#k-1 was the last one put into the buffer. -/
def next : Nat → Octets
  | 1 => [2, 171, 101, 4, 171, 221, 131, 95, 173, 161, 9, 0]
  | 2 => [2, 171, 101, 2, 171, 221, 141, 95, 173, 145, 57, 0]
  | 3 => [2, 171, 101, 6, 171, 221, 133, 95, 173, 177, 17, 0]
  | 4 => [2, 171, 101, 1, 171, 221, 137, 95, 173, 137, 37, 0]
  | _ => []

/-- The compression buffer when these SDUs were put into it, the last one at the end. -/
def buffer (before : List Nat) : Octets := let l := before.flatMap packet; List.replicate (2048 - l.length) 0 ++ l
/-- One's complement of the last four bits of the sum of the sixteen values of four bits in the first four and the last four octets of the buffer (38.323 B.2.2.3). -/
def checksum (b : Octets) : Nat := 15 - ((b.take 4 ++ b.drop (b.length - 4)).foldl (fun s o => s + o.toNat / 16 + o.toNat % 16) 0) % 16

example : [[], [0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [2], [2, 3]].map (checksum ∘ buffer) = [15, 13, 9, 5, 9, 5, 9] := by decide +kernel

/-- What a UDC packet has wrong, if anything. -/
inductive Wrong where
  | nothing
  | sum (n : Nat)       -- this checksum
  | uncompressed        -- FU = 0, and the SDU as it is
deriving DecidableEq

/-- SDU#k comes with this SN and goes back compressed with the same one, FU = 1 and FR = 0. `before`: the SDUs in the compression buffer. The SS acknowledges. -/
def udc (k sn : Nat) (before : List Nat) (w : Wrong := .nothing) : List PdcpAct :=
  let block := if before = [] then fresh k else next k
  let header (n : Nat) : UInt8 := (128 + n).toUInt8
  let p : Octets := match w with | .nothing => header (checksum (buffer before)) :: block | .sum n => header n :: block | .uncompressed => 0 :: packet k
  [.receives 0 (pdu sn (packet k)), .delivers (packet k), .sduFromAbove k (packet k) {}, .submits 0 (pdu sn p), .carries k, .bufferIs (buffer before), .settled, .confirmed 0 k]

/-- statusReportRequired is absent in 7.1.3.6.4, .6 and .7, and nothing depends on it in the others. -/
def compressing : PdcpConfig := { silent with udc := some { bufferSize := 2048 } }

/- 7.1.3.6.1 -/
def t361 (f : Nat) (w : Wrong := .sum 15) : List Event := course <| .configured compressing ::
    (List.range 5).flatMap fun k => udc k k (List.range k) (if f = 2 * k + 3 then w else .nothing)

def c361 : Case where
  id := "7.1.3.6.1"
  cites := ["38.323 5.14.2", "38.323 B.1", "38.323 B.2.1", "38.323 B.2.2"]
  expected := t361 0
  -- From step 5 on, the wrong checksum is 1111, the one of a buffer that has only zeros.
  forbidden := [
    ⟨"Step 3, checksum: the first checksum is 0000 and not 1111", t361 3 (.sum 0)⟩,
    ⟨"Step 3, FU: the first packet is not compressed, FU = 0", t361 3 .uncompressed⟩,
    ⟨"Step 5: the checksum of PDU#1 is not the one of the compression buffer", t361 5⟩,
    ⟨"Step 7: the checksum of PDU#2 is not the one of the compression buffer", t361 7⟩,
    ⟨"Step 9: the checksum of PDU#3 is not the one of the compression buffer", t361 9⟩,
    ⟨"Step 11: the checksum of PDU#4 is not the one of the compression buffer", t361 11⟩]

/- The three tests where PDCP is re-established. `SNs`: those of the five PDUs. The first re-establishment is without drb-ContinueUDC, the second one with it. `kept`: at the first, the buffer is not reset; `lost`: at the second, it is.
The tests expect FR = 0 in the first PDU after the buffer is reset. 38.323 B.1 says that "if reset procedure is triggered", the first packet after it has FR = 1. It may mean only the reset after a checksum error, 5.14.7;
5.1.2 only says that the buffer is reset. What the tests say is written. -/
def resetting (suspended : Bool) (SNs : List Nat) (kept lost : Bool := false) : List Event :=
  let sn (k : Nat) := SNs.getD k 0
  let asked (k : Nat) (continued : Bool) : List PdcpAct := (if suspended then [.suspendAsked] else []) ++ [.reestablishmentAsked { key compressing k with continueUdc := continued }]
  let old := if kept then [0, 1] else []
  course <| [.configured compressing] ++ udc 0 (sn 0) [] ++ udc 1 (sn 1) [0]
    ++ asked 2 false ++ [.resets .udcBuffer (!kept)] ++ udc 2 (sn 2) old ++ udc 3 (sn 3) (old ++ [2])
    ++ asked 3 true ++ [.resets .udcBuffer lost] ++ udc 4 (sn 4) (if lost then [] else old ++ [2, 3])

def c364 : Case where
  id := "7.1.3.6.4"
  cites := ["38.323 5.1.2", "38.331 5.3.5.6.5"]
  expected := resetting false [0, 1, 2, 3, 4]
  forbidden := [
    ⟨"Step 10: handover without drb-ContinueUDC, and the compression buffer is not reset: the checksum is not 1111", resetting false [0, 1, 2, 3, 4] (kept := true)⟩,
    ⟨"Step 13a5: handover with drb-ContinueUDC, and the compression buffer is reset: the checksum is 1111", resetting false [0, 1, 2, 3, 4] (lost := true)⟩]
  left := ["The cell on which each PDU passes."]

/- At the resumption, RRC asks for the re-establishment (reestablishPDCP): the suspension put the SNs back to 0. -/
def c366 : Case where
  id := "7.1.3.6.6"
  cites := ["38.323 5.1.2", "38.331 5.3.5.6.5", "38.331 5.3.8.3", "38.331 5.3.13.3"]
  expected := resetting true [0, 1, 0, 1, 0]
  forbidden := [
    ⟨"Step 12: resumption without drb-ContinueUDC, and the compression buffer is not reset: the checksum is not 1111", resetting true [0, 1, 0, 1, 0] (kept := true)⟩,
    ⟨"Step 15a7: resumption with drb-ContinueUDC, and the compression buffer is reset: the checksum is 1111", resetting true [0, 1, 0, 1, 0] (lost := true)⟩]

/- RRC connection re-establishment. Step 15 begins with "CHECK" but has no verdict, and speaks of "PDU#4" with the SN 3, where the others would say PDU#3: it is written as SDU#3, and has no forbidden course. -/
def c367 : Case where
  id := "7.1.3.6.7"
  cites := ["38.323 5.1.2", "38.331 5.3.5.6.5", "38.331 5.3.7.2", "38.331 5.3.5.3"]
  expected := resetting false [0, 1, 2, 3, 4]
  forbidden := [
    ⟨"Step 13: re-establishment without drb-ContinueUDC, and the compression buffer is not reset: the checksum is not 1111", resetting false [0, 1, 2, 3, 4] (kept := true)⟩,
    ⟨"Step 15a8: re-establishment with drb-ContinueUDC, and the compression buffer is reset: the checksum is 1111", resetting false [0, 1, 2, 3, 4] (lost := true)⟩]
  left := ["The cell on which each PDU passes."]

/- 7.1.3.6.8 (NR-DC) and 7.1.3.6.9 (NE-DC): one SDU on an SCG DRB. Its identity is taken as 2. -/
def scg (w : Wrong := .nothing) : List Event := course <| .configured { compressing with identity := 2 } :: udc 0 0 [] w
def scgFaults : List Forbidden := [
  ⟨"Step 4, checksum: the first checksum is 0000 and not 1111", scg (.sum 0)⟩,
  ⟨"Step 4, FU: the packet is not compressed, FU = 0", scg .uncompressed⟩]

def c368 : Case where
  id := "7.1.3.6.8"
  cites := ["38.323 5.14.2", "38.331 5.3.5.3", "38.331 5.3.5.5.1", "38.331 5.3.5.5.7", "38.331 5.3.5.6.4", "38.331 5.3.5.6.5"]
  expected := scg
  forbidden := scgFaults

def c369 : Case where
  id := "7.1.3.6.9"
  cites := ["38.323 5.14.2", "38.331 5.3.5.3", "38.331 5.3.5.5.1", "38.331 5.3.5.5.7", "38.331 5.3.5.6.4", "38.331 5.3.5.6.5", "36.331 5.3.5.3", "36.331 5.3.10.3e", "36.331 5.3.10.10"]
  expected := scg
  forbidden := scgFaults

end PdcpTests

/-! ## SDAP

One entity, for the PDU session. DRB j, the default one, is bearer 1, and DRB k is bearer 2. In test loop mode B, each SDAP SDU delivered comes back; the NAS gives it the QFI of the QoS flow of the test.
Opening and closing the loop, and the IP PDU delay of 1 second, change nothing for SDAP. An end marker is written with the event that causes it, before the SDU that comes back. -/

namespace SdapTests
open FiveG.Sdap
open PdcpTests (sdu)

def course (l : List SdapAct) : List Event := story 1 "UE session 1" l

/-- An SDU of this flow comes on DRB k or j; what it does; it comes back. -/
def loop (flow bearer : Nat) (down : Octets) (s : Octets) (does : List SdapAct) (backOn : Nat) (up : Octets) : List SdapAct :=
  [.receives bearer down] ++ does ++ [.delivers s, .sduFromAbove flow s, .submits backOn up]

/- 7.1.4.1. The fifth test purpose speaks of an "existing" mapping rule that the new one updates; the QFI 4 has none before step 5. The end marker is due all the same: without a rule, the flow went on the default DRB (37.324 5.3.1). -/
def t411 (f : Nat) : List Event :=
  let s1 := sdu 1; let s2 := sdu 2; let s3 := sdu 3
  course <| [.configured { bearers := [⟨1, false, true, true⟩, ⟨2, false, true, true⟩], default := some 1, rules := [⟨1, 2⟩, ⟨2, 2⟩, ⟨5, 1⟩, ⟨6, 1⟩] }]
    -- 1 and 2
    ++ (if f = 21 then [.receives 2 (dlPdu false false 2 s1)] else loop 2 2 (dlPdu false false 2 s1) s1 [] (if f = 2 then 1 else 2) (ulPdu 2 s1))
    -- 3 and 4: reflective mapping
    ++ loop 5 2 (dlPdu true false 5 s2) s2 (if f = 42 then [] else [.submits 1 (endMarker 5)]) (if f = 4 then 1 else 2) (ulPdu 5 s2)
    -- 5
    ++ [.ruleConfigured 4 2] ++ (if f = 63 then [] else [.submits 1 (endMarker 4)])
    -- 7 and 8
    ++ loop 4 2 (dlPdu false false 4 s3) s3 [] (if f = 8 then 1 else 2) (ulPdu 4 s3)

def c411 : Case where
  id := "7.1.4.1"
  cites := ["37.324 5.2.1", "37.324 5.2.2", "37.324 5.3.1", "37.324 5.3.2", "37.324 6.2.2.1", "37.324 6.2.2.2", "37.324 6.2.2.3", "37.324 6.2.3", "37.324 6.3.4", "24.501 6.2.5.1.3"]
  expected := t411 0
  forbidden := [
    ⟨"Step 2, downlink: the SDU received with a header is not delivered, and does not come back", t411 21⟩,
    ⟨"Step 2, uplink: the SDU of the QFI 2 goes on the default DRB j, and not on DRB k as its mapping rule says", t411 2⟩,
    ⟨"Table 2, step 1: no end marker for the QFI 5 on DRB j when reflective mapping moves it to DRB k", t411 42⟩,
    ⟨"Step 4: after the RDI, the SDU of the QFI 5 still goes on DRB j", t411 4⟩,
    ⟨"Table 3, step 1: no end marker for the QFI 4 on DRB j when RRC maps it to DRB k", t411 63⟩,
    ⟨"Step 8: after the configuration by RRC, the SDU of the QFI 4 goes on DRB j", t411 8⟩]
  left := ["That NAS finds the QFI of the uplink SDU from the QoS rules (24.501 6.2.5.1.3): the QFI is given with the SDU.", "The PDU SESSION MODIFICATION COMPLETE of table 4."]

/- 7.1.4.2. DRB k has no header at all; DRB j has one in the uplink only, since steps 2, 4 and 10 look for it and steps 3 and 9 send none. The first test purpose says "configured without SDAP header", which is only true of the downlink. -/
def t412 (f : Nat) : List Event :=
  let s1 := sdu 1; let s2 := sdu 2; let s3 := sdu 3; let s4 := sdu 4
  course <| [.configured { bearers := [⟨1, false, true, false⟩, ⟨2, false, false, false⟩], default := some 1 }]
    -- 1 and 2
    ++ loop 2 2 s1 s1 [] (if f = 2 then 2 else 1) (if f = 2 then s1 else ulPdu 2 s1)
    -- 3 and 4
    ++ loop 5 1 s2 s2 [] 1 (if f = 4 then s2 else ulPdu 5 s2)
    -- 5
    ++ [.ruleConfigured 2 2] ++ (if f = 62 then [] else [.submits 1 (endMarker 2)])
    -- 7 and 8
    ++ loop 2 2 s3 s3 [] (if f = 8 then 1 else 2) (if f = 8 then ulPdu 2 s3 else s3)
    -- 9 and 10
    ++ loop 5 1 s4 s4 [] (if f = 10 then 2 else 1) (if f = 10 then s4 else ulPdu 5 s4)

def c412 : Case where
  id := "7.1.4.2"
  cites := ["37.324 5.2.1", "37.324 5.2.2", "37.324 5.3.1", "37.324 6.2.2.1", "37.324 6.2.3", "24.501 6.2.5.1.3"]
  expected := t412 0
  forbidden := [
    ⟨"Step 2: without a mapping rule, the SDU of the QFI 2 goes back on DRB k, where it came from, and not on the default DRB j", t412 2⟩,
    ⟨"Step 4: the SDU of the QFI 5 goes on DRB j without its SDAP header", t412 4⟩,
    ⟨"Table 2, step 1: no end marker for the QFI 2 on DRB j when RRC maps it to DRB k", t412 62⟩,
    ⟨"Step 8: after the configuration by RRC, the SDU of the QFI 2 still goes on DRB j", t412 8⟩,
    ⟨"Step 10: the SDU of the QFI 5, which still has no rule, goes on DRB k", t412 10⟩]
  left := ["That NAS finds the QFI of the uplink SDU from the QoS rules (24.501 6.2.5.1.3): the QFI is given with the SDU."]

end SdapTests

open PdcpTests SdapTests in
/-- The 28 tests, in the order of tests.txt. -/
def cases : List Case := [c311, c321, c326, c331, c341, c342, c343, c351, c3512, c3513, c3514, c3514A, c3515, c351a, c352, c353, c354, c355, c356, c357,
  c361, c364, c366, c367, c368, c369, c411, c412]
