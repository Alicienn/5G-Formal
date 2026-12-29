import FiveG.NrRlc.Events

/-! The RLC tests of TS 38.523-1, clauses 7.1.2.2 and 7.1.2.3, listed in tests.txt, as courses of events of the RLC entities of the UE.

How every test is translated:
* Only the entities of the UE are written, never those of the SS. An unacknowledged bearer has two, `rx` and `tx`; an acknowledged one has `ue`.
* The UE is in test loop mode A: each PDCP SDU received comes back in the uplink. So each `delivers` is followed, once PDCP can release it in order, by a `sduFromAbove`.
  PDCP works between the two: an SDU delivered by RLC after a gap waits there until the gap is filled.
* An RLC SDU is a PDCP data PDU: three octets of header with an 18-bit PDCP SN, then data. It is written as if it were not ciphered.
  SDU#k of a test has the data pattern k, and PDCP SN k - 1 unless said otherwise. The number k is also its `id`.
* An SN field that the test leaves to TS 38.508-1 has 18 bits: this is what the sizes in the notes of the tests give for a UE that is not RedCap, and this UE is the one translated.
  Where the test lets pc_um_WithShortSN choose, the UE has short SNs, of 6 bits.
* The size of an `opportunity` is the grant less 2 octets of MAC subheader and, where the notes count it, 2 octets of BSR. `plenty` stands for the "UL default grant", whose size the tests do not give.
* `opportunity` with nothing after it: the UE could transmit and has, or must have, nothing to say.
* What happens inside is written only where a test purpose or a step names it, and for the expiries, which must always be written.
* STATUS PDUs of the UE that 38.322 requires and that the test does not mention are written, with a comment.

A forbidden course is the expected one with one fault, named by the step whose verdict fails. It goes on to the end when the fault changes nothing for what follows;
otherwise it is cut soon after the fault, because what a UE at fault does next is not known. -/

open FiveG FiveG.NrRlc FiveG.Checkpoint

namespace RlcTests

/-! ### Tools -/

def ue := "UE DRB1"
def rx := "UE DRB1 receiving"
def tx := "UE DRB1 sending"

/-- Events of several entities, in order, numbered from 1. -/
def run (l : List (String × Act)) : List Event := l.zipIdx.map fun ((e, a), i) => say (i + 1) (i + 1) e a
def R (l : List Act) : List (String × Act) := l.map (rx, ·)
def T (l : List Act) : List (String × Act) := l.map (tx, ·)

/-- SDU#k, of `size` octets: a PDCP data PDU with this PDCP SN. -/
def sdu (size k : Nat) (pdcpSn : Nat := k - 1) : Octets :=
  [(128 + pdcpSn / 65536).toUInt8, (pdcpSn / 256).toUInt8, pdcpSn.toUInt8] ++ (List.range (size - 3)).map fun i => (k * 37 + i).toUInt8

/-- `n` octets of an SDU, from octet `a`. -/
def piece (s : Octets) (a n : Nat) : Octets := (s.drop a).take n

/-- The size of the default grant, chosen here. -/
def plenty := 200

def umSending (bits : Nat) : Act := .configured { kind := .umTransmitting, channel := .dtch, sendBits := bits, receiveBits := bits }
def umReceiving (bits : Nat) : Act := .configured { kind := .umReceiving, channel := .dtch, sendBits := bits, receiveBits := bits }
def umStart (bits : Nat) : List (String × Act) := R [umReceiving bits] ++ T [umSending bits]

def am (bits : Nat) : EntityConfig := { kind := .am, channel := .dtch, sendBits := bits, receiveBits := bits }

/-- SDU#a to SDU#b are indicated as delivered. -/
def delivered (a b : Nat) : List Act := (List.range' a (b + 1 - a)).map .indicatesDelivery

/-- The SS acknowledges all up to `ack`, not included, which is new for SDU#a to SDU#b. -/
def acks (bits ack a b : Nat) : List Act := .receives (statusPdu bits ack []) :: delivered a b

/-! ### 7.1.2.2.1  UM, segmentation and reassembly, SI field -/

/-- `f`: the step that fails, 0 for none. -/
def t221 (f : Nat) : List Event :=
  let s1 := sdu 25 1          -- the test does not give the size of SDU#1
  let s2 := sdu 75 2          -- 25 + 25 + 25, note 3
  let u2 := sdu 75 2 (if f = 3 then 0 else 1)     -- the PDCP SN of the uplink counts what is looped back
  run <| umStart 6
  -- 1 to 3
  ++ R [.receives (umdPdu 6 .whole 0 0 s1)]
  ++ (if f = 3 then T [.opportunity 26] else R [.delivers s1] ++ T [.sduFromAbove 1 s1, .opportunity 26, .submits (umdPdu 6 .whole 0 0 s1)])
  -- 4 to 6
  ++ R [.receives (umdPdu 6 .firstSegment 0 0 (piece s2 0 25)), .receives (umdPdu 6 .middleSegment 0 25 (piece s2 25 25)),
        .receives (umdPdu 6 .lastSegment 0 50 (piece s2 50 25)), .delivers s2]
  -- 7 to 10. PDUs of 26, 28 and 28 octets, note 2
  ++ T ([.sduFromAbove 2 u2, .opportunity 26]
    ++ (if f = 8 then [.submits (umdPdu 6 .whole 0 0 (piece u2 0 25)), .carries 2 0 25] else [.submits (umdPdu 6 .firstSegment 0 0 (piece u2 0 25))])
    ++ [.opportunity 28]
    ++ (if f = 9 then [.submits (umdPdu 6 .lastSegment 0 25 (piece u2 25 25)), .carries 2 25 25] else [.submits (umdPdu 6 .middleSegment 0 25 (piece u2 25 25))])
    ++ [.opportunity 28]
    ++ (if f = 10 then [.submits (umdPdu 6 .middleSegment 0 50 (piece u2 50 25)), .carries 2 50 25] else [.submits (umdPdu 6 .lastSegment 0 50 (piece u2 50 25))]))

def c221 : Case where
  id := "7.1.2.2.1"
  cites := ["38.322 5.2.2.2.1", "38.322 5.2.2.2.2", "38.322 6.2.3.4", "38.322 6.2.2.3"]
  expected := t221 0
  forbidden := [
    ⟨"Step 3: the complete SDU#1, with SI 00, is not delivered, so it does not come back", t221 3⟩,
    ⟨"Step 8: the first segment has SI 00, and no SN", t221 8⟩,
    ⟨"Step 9: the middle segment has SI 10, as if it were the last", t221 9⟩,
    ⟨"Step 10: the last segment has SI 11, as if another followed", t221 10⟩]

/-! ### 7.1.2.2.3 and 7.1.2.2.4  UM, sequence numbers of 6 and of 12 bits

The whole wrap is kept, 65 and 4097 SDUs: an SN that wraps cannot be reached with fewer.
The forbidden courses whose fault comes earlier stop one SDU after it: the SDUs left out only repeat what the expected course says. -/

/-- `count` SDUs of two halves, each in two PDUs down and two PDUs up. `wrong k part`: the SN, if wrong, of this part (0 or 1) of the k-th SDU, k from 0. -/
def wrap (bits half count : Nat) (wrong : Nat → Nat → Option Nat := fun _ _ => none) : List Event :=
  let header := if bits = 6 then 1 else 2
  run <| umStart bits ++ (List.range count).flatMap fun k =>
    let s := sdu (2 * half) (k + 1); let sn := k % 2 ^ bits
    R [.receives (umdPdu bits .firstSegment sn 0 (piece s 0 half)), .receives (umdPdu bits .lastSegment sn half (piece s half half)), .delivers s]
    ++ T [.sduFromAbove (k + 1) s,
          .opportunity (header + half), .submits (umdPdu bits .firstSegment ((wrong k 0).getD sn) 0 (piece s 0 half)),
          .opportunity (header + 2 + half), .submits (umdPdu bits .lastSegment ((wrong k 1).getD sn) half (piece s half half))]

/-- The `part` of the k-th SDU has this wrong SN. -/
def at_ (k part sn : Nat) : Nat → Nat → Option Nat := fun k' p => if k' = k ∧ p = part then some sn else none

def snCites := ["38.322 5.2.2.1.1", "38.322 5.2.2.2", "38.322 6.2.2.3", "38.322 6.2.3.3", "38.322 7.1"]

def c223 : Case where
  id := "7.1.2.2.3"
  cites := snCites
  expected := wrap 6 6 65
  -- The verdict of steps 9 and 10 is given each time (SN + 1) mod 16 = 0: here at SN 15.
  forbidden := [
    ⟨"Step 4: the first segment of the first SDU has SN 1", wrap 6 6 2 (at_ 0 0 1)⟩,
    ⟨"Step 5: the last segment of the first SDU has SN 1", wrap 6 6 2 (at_ 0 1 1)⟩,
    ⟨"Step 9: the SN of the first segment of SDU#16 is not incremented, 14 again", wrap 6 6 17 (at_ 15 0 14)⟩,
    ⟨"Step 10: the SN of the last segment of SDU#16 is not incremented, 14 again", wrap 6 6 17 (at_ 15 1 14)⟩,
    ⟨"Step 14: after SN 63, the first segment of SDU#65 has SN 1 and not 0", wrap 6 6 65 (at_ 64 0 1)⟩,
    ⟨"Step 15: after SN 63, the last segment of SDU#65 has SN 1 and not 0", wrap 6 6 65 (at_ 64 1 1)⟩]

def c224 : Case where
  id := "7.1.2.2.4"
  cites := snCites
  expected := wrap 12 5 4097
  -- The verdict of steps 9 and 10 is given each time (SN + 1) mod 256 = 0: here at SN 255.
  forbidden := [
    ⟨"Step 4: the first segment of the first SDU has SN 1", wrap 12 5 2 (at_ 0 0 1)⟩,
    ⟨"Step 5: the last segment of the first SDU has SN 1", wrap 12 5 2 (at_ 0 1 1)⟩,
    ⟨"Step 9: the SN of the first segment of SDU#256 is not incremented, 254 again", wrap 12 5 257 (at_ 255 0 254)⟩,
    ⟨"Step 10: the SN of the last segment of SDU#256 is not incremented, 254 again", wrap 12 5 257 (at_ 255 1 254)⟩,
    ⟨"Step 14: after SN 4095, the first segment of SDU#4097 has SN 1 and not 0", wrap 12 5 4097 (at_ 4096 0 1)⟩,
    ⟨"Step 15: after SN 4095, the last segment of SDU#4097 has SN 1 and not 0", wrap 12 5 4097 (at_ 4096 1 1)⟩]

/-! ### 7.1.2.2.5  UM, receive window and t-Reassembly

The test writes "SN=w" in steps 3A and 3B without saying what w is. It is read as UM_Window_Size, 32: this SN moves SN 0 out of the window, which step 6 needs. -/

def t225 (f : Nat) : List Event :=
  let s (k : Nat) := sdu 12 k
  let first (sn k : Nat) : Act := .receives (umdPdu 6 .firstSegment sn 0 (piece (s k) 0 7))
  let last (sn k : Nat) : Act := .receives (umdPdu 6 .lastSegment sn 7 (piece (s k) 7 5))
  -- An SDU looped back, with the PDCP SN of the uplink (notes 3 to 7). The grants are of 144 bits, note 2, then the default ones.
  let back (k pdcpSn size : Nat) := T [.sduFromAbove k (sdu 12 k pdcpSn), .opportunity size, .submits (umdPdu 6 .whole 0 0 (sdu 12 k pdcpSn))]
  let gone := f = 4 ∨ f = 41        -- one SDU less has come back: the PDCP SNs that follow are one less
  let upTo6 := umStart 6
    -- 1 to 3
    ++ R [first 0 1, first 1 2, last 1 2] ++ (if f = 4 then [] else R [.delivers (s 2)])
    -- 3A: the window becomes 1 to 32, and SN 0 falls outside it
    ++ R ([first 32 5] ++ if f = 6 then [] else [.keepsSegments 0 false])
    -- 3B
    ++ R [last 32 5] ++ (if f = 41 then [] else R [.delivers (s 5)])
    -- 3C to 4A
    ++ (if f = 4 then T [.opportunity 14] else back 2 0 14)
    ++ (if f = 41 then T [.opportunity 14] else back 5 (if f = 4 then 0 else 1) 14)
    -- 5 and 6. By 38.322, SN 0 is now outside the window and seen as ahead of it: the PDU is not discarded, it is placed and moves the window again,
    -- to 33 up to 0. This starts t-Reassembly again. SDU#1 has lost its first segment all the same.
    ++ R [last 0 1]
  if f = 6 then run (upTo6 ++ R [.delivers (s 1)] ++ back 1 2 plenty) else
  run <| upTo6 ++ T [.opportunity plenty] ++ R [.expires .reassembly]
    -- 7 to 10. t-Reassembly starts, because SN 1 to 4 are missing.
    ++ R [first 5 3, .expires .reassembly]
    ++ (if f = 10 then R [last 5 3, .delivers (s 3)] ++ back 3 2 plenty else
      R [.has .rxNextReassembly 6, .keepsSegments 5 false, last 5 3, .discards] ++ T [.opportunity plenty]
    -- 11 to 13
      ++ R [first 8 6, last 8 6] ++ (if f = 13 then T [.opportunity plenty] else R [.delivers (s 6)] ++ back 6 (if gone then 1 else 2) plenty))

def c225 : Case where
  id := "7.1.2.2.5"
  cites := ["38.322 5.2.2.2.1", "38.322 5.2.2.2.2", "38.322 5.2.2.2.3", "38.322 5.2.2.2.4", "38.322 7.1"]
  expected := t225 0
  forbidden := [
    ⟨"Step 4: SDU#2 is complete and is not delivered", t225 4⟩,
    ⟨"Step 4A: SDU#5, whose SN moved the window, is complete and is not delivered", t225 41⟩,
    -- Cut after the fault: the window of this UE is then not the one of the test.
    ⟨"Step 6: the first segment of SDU#1 was kept after its SN fell outside the window, and SDU#1 is delivered", t225 6⟩,
    -- Cut after the fault, for the same reason.
    ⟨"Step 10: the first segment of SDU#3 was kept after t-Reassembly expired, and SDU#3 is delivered", t225 10⟩,
    ⟨"Step 13: SDU#6 is complete and is not delivered", t225 13⟩]
  left := ["The times: the PDUs of steps 1 to 5 come before t-Reassembly (200 ms) expires, step 9 after it. The course only says when the timer expires."]

/-! ### 7.1.2.2.5a  UM, t-ReassemblyExt-r17

`.reassembly` is the timer in force: here with the value of t-ReassemblyExt-r17, 1100 ms. The vocabulary has no value of a timer.

The test waits in step 2 for "t-Reassembly for the UMD PDU#1" to expire. By 38.322 5.2.2.2.3 no t-Reassembly runs after PDU#1, with either value:
it is the first segment of the next expected SN, and nothing is missing before its last octet. So no expiry is written, and step 4 passes
in a UE that uses t-Reassembly instead of t-ReassemblyExt-r17 too. -/

def t225a (f : Nat) : List Event :=
  let s (k : Nat) := sdu 12 k
  let first (sn k : Nat) : Act := .receives (umdPdu 6 .firstSegment sn 0 (piece (s k) 0 7))
  let last (sn k : Nat) : Act := .receives (umdPdu 6 .lastSegment sn 7 (piece (s k) 7 5))
  let back (k pdcpSn : Nat) := T [.sduFromAbove k (sdu 12 k pdcpSn), .opportunity plenty, .submits (umdPdu 6 .whole 0 0 (sdu 12 k pdcpSn))]
  run <| umStart 6
    -- 1 to 4
    ++ R [first 0 1, last 0 1] ++ (if f = 4 then R [.discards] ++ T [.opportunity plenty] else R [.delivers (s 1)] ++ back 1 0)
    -- 5 and 6
    ++ R [first 2 2, .starts .reassembly, .expires .reassembly]
    -- 7 and 8
    ++ (if f = 8 then R [last 2 2, .delivers (s 2)] ++ back 2 1
        else R [.has .rxNextReassembly 3, .keepsSegments 2 false, last 2 2, .discards] ++ T [.opportunity plenty])

def c225a : Case where
  id := "7.1.2.2.5a"
  cites := ["38.322 5.2.2.2.1", "38.322 5.2.2.2.3", "38.322 5.2.2.2.4", "38.322 7.1", "38.331 6.3.2"]
  expected := t225a 0
  forbidden := [
    ⟨"Step 4: SDU#1 is given up before t-ReassemblyExt-r17 expired, and its last segment is discarded", t225a 4⟩,
    ⟨"Step 8: SDU#2 is delivered though t-ReassemblyExt-r17 expired between its segments", t225a 8⟩]
  left := ["That the UE ignores t-Reassembly (200 ms) and uses t-ReassemblyExt-r17 (1100 ms): no event gives the value of a timer, and nothing is deduced from times."]

/-! ### 7.1.2.2.6  UM, re-establishment

With SNs of 6 bits: SDUs of 12 octets, in halves (note 1). -/

def t226 (f : Nat) : List Event :=
  let s (k : Nat) := sdu 12 k
  let first (sn k : Nat) : Act := .receives (umdPdu 6 .firstSegment sn 0 (piece (s k) 0 6))
  let last (sn k : Nat) : Act := .receives (umdPdu 6 .lastSegment sn 6 (piece (s k) 6 6))
  let whole (k pdcpSn : Nat) := T [.sduFromAbove k (sdu 12 k pdcpSn), .opportunity plenty, .submits (umdPdu 6 .whole 0 0 (sdu 12 k pdcpSn))]
  let halves (k pdcpSn sn1 sn2 : Nat) := let u := sdu 12 k pdcpSn
    T [.sduFromAbove k u, .opportunity 7, .submits (umdPdu 6 .firstSegment sn1 0 (piece u 0 6)), .opportunity 9, .submits (umdPdu 6 .lastSegment sn2 6 (piece u 6 6))]
  -- RRC asks for it with reestablishRLC. The RLC configuration stays the same.
  let again (rxToo txToo : Bool) :=
    R ([.reestablishmentAsked] ++ if rxToo then [.keepsInAll 0, .initially .rxNextReassembly 0, .initially .rxNextHighest 0] else [])
    ++ T ([.reestablishmentAsked] ++ if txToo then [.initially .txNext 0] else [])
  let p := if f = 6 then 1 else 0       -- SDU#2 came back too: the PDCP SNs that follow are one more
  run <| umStart 6
    -- 1 to 3
    ++ R [.receives (umdPdu 6 .whole 0 0 (s 1)), .delivers (s 1)] ++ whole 1 0 ++ R [first 0 2]
    -- 4 to 6
    ++ again (f != 6) true
    ++ (if f = 6 then R [last 0 2, .delivers (s 2)] ++ whole 2 1
        else R [last 0 2, .starts .reassembly] ++ T [.opportunity plenty] ++ R [.expires .reassembly])
    -- 7 to 10
    ++ R [first 1 3, last 1 3, .delivers (s 3)] ++ halves 3 (1 + p) (if f = 9 then 1 else 0) (if f = 10 then 1 else 0)
    -- 11 to 15
    ++ again true (f != 14 && f != 15)
    ++ R [first 0 4, last 0 4, .delivers (s 4)] ++ halves 4 (2 + p) (if f = 14 then 1 else 0) (if f = 15 then 1 else 0)

def c226 : Case where
  id := "7.1.2.2.6"
  cites := ["38.322 5.1.2", "38.322 7.1", "38.331 5.3.5.5.4"]
  expected := t226 0
  forbidden := [
    ⟨"Step 6: the first segment of SDU#2 was kept through the re-establishment, and SDU#2 is delivered", t226 6⟩,
    ⟨"Step 9: the first segment of SDU#3 has SN 1 and not 0", t226 9⟩,
    ⟨"Step 10: the last segment of SDU#3 has SN 1 and not 0", t226 10⟩,
    ⟨"Step 14: the first segment of SDU#4 has SN 1: TX_Next was not reset", t226 14⟩,
    ⟨"Step 15: the last segment of SDU#4 has SN 1: TX_Next was not reset", t226 15⟩]
  left := ["The RRCReconfiguration with sync and its answer: only the request for re-establishment that RLC gets is written."]

/-! ### 7.1.2.3.1  AM, segmentation and reassembly, SI field -/

def t231 (f : Nat) : List Event :=
  let s1 := sdu 24 1          -- the test does not give the size of SDU#1
  let s2 := sdu 72 2          -- 24 + 24 + 24, note 3
  course 1 ue <| [.configured (am 12)]
    -- 1 to 3
    ++ [.receives (amdPdu 12 false .whole 0 0 s1), .delivers s1, .sduFromAbove 1 s1, .opportunity 26]
    ++ (if f = 2 then [.submits (amdPdu 12 true .firstSegment 0 0 s1), .carries 1 0 24] else [.submits (amdPdu 12 true .whole 0 0 s1)])
    ++ acks 12 1 1 1
    -- 4 to 6
    ++ [.receives (amdPdu 12 false .firstSegment 1 0 (piece s2 0 24)), .receives (amdPdu 12 false .middleSegment 1 24 (piece s2 24 24)),
        .receives (amdPdu 12 false .lastSegment 1 48 (piece s2 48 24)), .delivers s2, .sduFromAbove 2 s2]
    -- 6A to 9. PDUs of 26, 28 and 28 octets, note 2. The last one empties the buffer: it has a poll.
    ++ [.opportunity 26]
    ++ (if f = 7 then [.submits (amdPdu 12 false .whole 1 0 (piece s2 0 24)), .carries 2 0 24] else [.submits (amdPdu 12 false .firstSegment 1 0 (piece s2 0 24))])
    ++ [.opportunity 28]
    ++ (if f = 8 then [.submits (amdPdu 12 false .lastSegment 1 24 (piece s2 24 24)), .carries 2 24 24] else [.submits (amdPdu 12 false .middleSegment 1 24 (piece s2 24 24))])
    ++ [.opportunity 28]
    ++ (if f = 9 then [.submits (amdPdu 12 true .middleSegment 1 48 (piece s2 48 24)), .carries 2 48 24] else [.submits (amdPdu 12 true .lastSegment 1 48 (piece s2 48 24))])
    -- 10
    ++ acks 12 2 2 2

def c231 : Case where
  id := "7.1.2.3.1"
  cites := ["38.322 6.2.2.4", "38.322 6.2.3.4"]
  expected := t231 0
  forbidden := [
    ⟨"Step 2: the complete SDU#1 is sent with SI 01", t231 2⟩,
    ⟨"Step 7: the first segment has SI 00", t231 7⟩,
    ⟨"Step 8: the middle segment has SI 10, as if it were the last", t231 8⟩,
    ⟨"Step 9: the last segment has SI 11, as if another followed", t231 9⟩]

/-! ### 7.1.2.3.3  AM, sequence numbers of 12 bits

The whole wrap is kept, 4097 SDUs, one at a time (note 4: iteration_size is 1).
Each AMD PDU of the UE empties its buffer, so each has a poll, and the SS answers with a STATUS PDU (step 3a1). -/

/-- `wrong k`: the SN, if wrong, of the k-th SDU, k from 0. -/
def t233 (count : Nat) (wrong : Nat → Option Nat := fun _ => none) : List Event :=
  course 1 ue <| .configured { am 12 with pollPdu := some 2048, pollByte := some 25000 } :: (List.range count).flatMap fun k =>
    let s := sdu 4 (k + 1)
    [.receives (amdPdu 12 false .whole (k % 4096) 0 s), .delivers s, .sduFromAbove (k + 1) s,
     .opportunity plenty, .submits (amdPdu 12 true .whole ((wrong k).getD (k % 4096)) 0 s)] ++ acks 12 ((k + 1) % 4096) (k + 1) (k + 1)

def c233 : Case where
  id := "7.1.2.3.3"
  cites := ["38.322 5.2.3.1.1", "38.322 5.2.3.2.1", "38.322 5.2.3.2.2", "38.322 6.2.2.4", "38.322 7.1"]
  expected := t233 4097
  forbidden := [
    -- The verdict is given each time (SN + 1) mod 256 = 0: here at SN 255. The course stops one SDU later.
    ⟨"Step 2: SDU#256 has SN 256 and not 255", t233 257 fun k => if k = 255 then some 256 else none⟩,
    ⟨"Step 5: after SN 4095, SDU#4097 has SN 1 and not 0", t233 4097 fun k => if k = 4096 then some 1 else none⟩]

/-! ### 7.1.2.3.5  AM, transmitting and receiving windows, W = AM_Window_Size = 2048

Nothing is shortened: the window is full only after 2048 SDUs. -/

def t235 (f : Nat) : List Event :=
  let W := 2048
  let s (k : Nat) := sdu 4 k                                                       -- note 4
  let sent (k : Nat) (poll : Bool) : Act := .submits (amdPdu 12 poll .whole (k - 1) 0 (s k))
  let start : List Act := [.configured (am 12)]
    -- 1: W + 1 SDUs, while the UE has no grant
    ++ (List.range (W + 1)).flatMap (fun j => [.receives (amdPdu 12 false .whole j 0 (s (j + 1))), .delivers (s (j + 1)), .sduFromAbove (j + 1) (s (j + 1))])
    -- 2 and 2A: SN 0 to W - 2, one in each grant
    ++ (List.range (W - 1)).flatMap (fun j => [.opportunity 6, if f = 2 ∧ j = 255 then .submits (amdPdu 12 false .whole 256 0 (s 256)) else sent (j + 1) false])
    -- 3: the window is now full, hence the poll
    ++ [.opportunity 6, sent W (f != 3)]
    -- 4 and 5
    ++ [.opportunity plenty] ++ (if f = 5 then [sent (W + 1) true] else [])
    -- 6
    ++ acks 12 W 1 W
  let outside : Act := .receives (amdPdu 12 true .whole ((2 * W + 1) % 4096) 0 (s (W + 2)))
  course 1 ue <|
    if f = 7 then start ++ [.opportunity plenty] else
    -- 7 and 8
    let start := start ++ [.opportunity plenty] ++ (if f = 5 then [] else [sent (W + 1) true]) ++ acks 12 (W + 1) (W + 1) (W + 1)
    if f = 10 then start ++ [outside, .places, .delivers (s (W + 2)), .opportunity plenty] else
    -- 9 and 10
    start ++ [outside, .discards, .opportunity plenty, .submits (statusPdu 12 (W + 1) [])]
    -- 11 to 13. The STATUS PDU of step 10 started t-StatusProhibit, whose value the test does not give: the next one can only come once it expired.
    ++ [.expires .statusProhibit, .receives (amdPdu 12 true .whole (W + 1) 0 (s (W + 2)))]
    ++ (if f = 13 then [.opportunity plenty, .submits (statusPdu 12 (W + 2) [])] else
      [.delivers (s (W + 2)), .sduFromAbove (W + 2) (s (W + 2)), .opportunity plenty, .submits (statusPdu 12 (if f = 12 then W + 1 else W + 2) []), sent (W + 2) true]
    -- 14
      ++ acks 12 (W + 2) (W + 2) (W + 2))

def c235 : Case where
  id := "7.1.2.3.5"
  -- The test checks the transmitting window, 38.322 5.2.3.1.1, and does not cite it.
  cites := ["38.322 5.2.3.2.1", "38.322 5.2.3.2.2", "38.322 5.2.3.2.3", "38.322 7.2"]
  expected := t235 0
  forbidden := [
    -- The verdict is given each time (SN + 1) mod 256 = 0: here at SN 255.
    ⟨"Step 2A: SDU#256 has SN 256 and not 255", t235 2⟩,
    ⟨"Step 3: no poll in SN W-1, though no new SDU can be sent after it", t235 3⟩,
    -- SN W is then already sent when step 7 waits for it.
    ⟨"Step 5: SN W is sent though it is outside the transmitting window", t235 5⟩,
    ⟨"Step 7: SN W is not sent though the window moved; cut there", t235 7⟩,
    ⟨"Step 10: the PDU outside the receiving window is delivered, and no STATUS PDU answers its poll; cut there", t235 10⟩,
    ⟨"Step 12: the STATUS PDU has ACK_SN W+1, as if SN W+1 had not been received", t235 12⟩,
    ⟨"Step 13: the SDU with SN W+1 is acknowledged and is not delivered, so it does not come back; cut there", t235 13⟩]
  left := ["Step 5 watches only for t-PollRetransmit/2 (150 ms): the course says it by having no expiry of t-PollRetransmit before the STATUS PDU of step 6."]

/-! ### 7.1.2.3.6  AM, polling

RRC changes pollPDU in steps 8 and 16. This is written as another `configured`, for an entity that goes on with its state: no re-establishment is asked. -/

/-- `n` SDUs from SN `base`, the uplink five SDUs behind the downlink: one PDU every 20 ms each way, the grants from 100 ms on.
`polls j`: the j-th PDU of the uplink has a poll, j from 0. The SS acknowledges all after each j of `ackAfter`. -/
def stream (base n : Nat) (polls : Nat → Bool) (ackAfter : List Nat) : List Act :=
  (List.range (n + 5)).flatMap fun i =>
    let s (j : Nat) := sdu 122 (base + j + 1)
    (if i < n then [.receives (amdPdu 18 false .whole (base + i) 0 (s i)), .delivers (s i), .sduFromAbove (base + i + 1) (s i)] else [])
    ++ (if i < 5 then [] else
      let j := i - 5
      [.opportunity 125, .submits (amdPdu 18 (polls j) .whole (base + j) 0 (s j))]
      ++ if ackAfter.contains j then
          let before := ((ackAfter.filter (· < j)).map (· + 1)).foldl max 0
          acks 18 (base + j + 1) (base + before + 1) (base + j + 1)
        else [])

/-- `f`: the step that fails; 21, 31, 41, 43, 45: a step of the parallel tables -2, -3 and -4. -/
def t236 (f : Nat) : List Event :=
  let config (p : Nat) : Act := .configured { am 18 with pollPdu := some p, pollByte := some 25000 }        -- kB25 is 25000 octets, note 1 of table -4
  let s (sn : Nat) := sdu 122 (sn + 1)
  let again (sn : Nat) (poll : Bool) : List Act := [.opportunity 125, .submits (amdPdu 18 poll .whole sn 0 (s sn))]
  let part1 := [config 256]
    -- 2, 3 and table -2: all four SDUs are there before the first grant
    ++ (List.range 4).flatMap (fun j => [.receives (amdPdu 18 false .whole j 0 (s j)), .delivers (s j), .sduFromAbove (j + 1) (s j)])
    ++ again 0 false ++ again 1 false ++ again 2 false ++ again 3 (f != 21)
    -- 4: 38.322 lets the UE choose the SDU, here the one with the highest SN. Without a poll before it, t-PollRetransmit does not run.
    ++ (if f = 21 then [] else [.expires .pollRetransmit] ++ again 3 (f != 4))
    -- 5 to 7
    ++ acks 18 4 1 4 ++ [.opportunity plenty]
  course 1 ue <|
    if f = 21 then part1 else
    if f = 7 then part1 ++ [.submits (amdPdu 18 true .whole 3 0 (s 3))] else
    part1
    -- 8 to 11 and table -3
    ++ [config 4] ++ stream 4 8 (fun j => j = (if f = 31 then 4 else 3) ∨ j = 7) []
    -- 12: SN 7, 10 and 11 are acknowledged
    ++ [.receives (statusPdu 18 12 [{ sn := 4, range := some 3 }, { sn := 8, range := some 2 }]), .indicatesDelivery 8, .indicatesDelivery 11, .indicatesDelivery 12]
    -- 13
    ++ again 4 false ++ again 5 false ++ again 6 false ++ again 8 false ++ again 9 (f != 13)
    -- 14 and 15
    ++ [.receives (statusPdu 18 12 [])] ++ [5, 6, 7, 9, 10].map .indicatesDelivery
    -- 16 to 20 and table -4. Not shortened: 205 PDUs of 122 octets are what reaches pollByte.
    -- A UE that polls one PDU late counts from there: 206 leads to 411.
    ++ [config 256] ++ stream 12 412 (fun j => (if f = 41 then [205, 410, 411] else if f = 43 then [204, 410, 411] else if f = 45 then [204, 409] else [204, 409, 411]).contains j) [204, 409, 411]

def c236 : Case where
  id := "7.1.2.3.6"
  cites := ["38.322 5.3.3.2", "38.322 7.3", "38.322 7.4"]
  expected := t236 0
  forbidden := [
    -- No t-PollRetransmit runs then, so step 4 fails too. Cut after step 7: PDU_WITHOUT_POLL would go on from 4.
    ⟨"Table -2, step 1: the last of the 4 AMD PDUs has no poll", t236 21⟩,
    ⟨"Step 4: the AMD PDU sent after t-PollRetransmit expired has no poll", t236 4⟩,
    ⟨"Step 7: SN 3 is retransmitted though it is acknowledged; cut there", t236 7⟩,
    ⟨"Table -3, step 1: with pollPDU 4, the 5th AMD PDU has the poll and not the 4th", t236 31⟩,
    ⟨"Step 13: SN 9, the last retransmission, has no poll", t236 13⟩,
    -- The second poll is then 205 PDUs after the first one, at the 411th.
    ⟨"Table -4, step 1: the 206th AMD PDU has the poll and not the 205th, which reaches pollByte", t236 41⟩,
    ⟨"Table -4, step 3: the 411th AMD PDU has the poll and not the 410th, which reaches pollByte", t236 43⟩,
    ⟨"Table -4, step 5: the 412th and last AMD PDU has no poll", t236 45⟩]
  left := ["Step 4, check 2: the time from the poll to the next one is t-PollRetransmit (400 ms). The course only says that the timer expired."]

/-! ### 7.1.2.3.7  AM, what triggers a STATUS PDU -/

/-- Steps 1 to 10 of 7.1.2.3.7, and 2 to 11 of 7.1.2.3.8, the same from SN `x` on. SDUs of 99 octets, SNs of 18 bits.
`silent`: no STATUS PDU when t-Reassembly expires. `early`: the second one does not wait for t-StatusProhibit. -/
def gaps (x : Nat) (silent early : Bool) : List Act :=
  let s (sn : Nat) := sdu 99 (sn + 1)
  let got (sn : Nat) : List Act := [.receives (amdPdu 18 false .whole (x + sn) 0 (s (x + sn))), .delivers (s (x + sn))]
  let loop (sn : Nat) : List Act := got sn ++ [.sduFromAbove (x + sn + 1) (s (x + sn))]
  let back (sn : Nat) (poll : Bool) : List Act := [.opportunity 102, .submits (amdPdu 18 poll .whole (x + sn) 0 (s (x + sn)))]
  -- PDCP keeps the SDU with SN x + 4 until the one before it comes.
  loop 0 ++ loop 1 ++ loop 2 ++ got 4 ++ back 0 false ++ back 1 false ++ back 2 true ++ acks 18 (x + 3) (x + 1) (x + 3)
  ++ [.expires .reassembly, .opportunity plenty] ++ (if silent then [] else [.submits (statusPdu 18 (x + 5) [{ sn := x + 3 }])])
  ++ got 5 ++ got 6 ++ got 8 ++ got 9
  -- SN x + 5 started t-Reassembly again. When it expires, a STATUS PDU is triggered, but t-StatusProhibit runs, unless no STATUS PDU was sent.
  ++ [.expires .reassembly, .opportunity plenty] ++ (if silent || early then [] else [.expires .statusProhibit, .opportunity plenty])
  ++ [.submits (statusPdu 18 (x + 7) [{ sn := x + 3 }])]
  -- t-Reassembly started once more when it expired, for SN x + 7.
  ++ [.expires .reassembly]

def t237 (f : Nat) : List Event :=
  let s (sn : Nat) := sdu 99 (sn + 1)
  let pdu (sn : Nat) (poll : Bool) : Act := .receives (amdPdu 18 poll .whole sn 0 (s sn))
  let got (sn : Nat) (poll : Bool) : List Act := [pdu sn poll, .delivers (s sn)]
  let give (a b : Nat) : List Act := (List.range' a (b + 1 - a)).map fun sn => .sduFromAbove (sn + 1) (s sn)
  -- SN a to b in one grant each, with a poll in the last
  let back (a b : Nat) : List Act := (List.range' a (b + 1 - a)).flatMap fun sn => [.opportunity 102, .submits (amdPdu 18 (sn = b) .whole sn 0 (s sn))]
  course 1 ue <| [.configured (am 18)]
    -- 1 to 10
    ++ gaps 0 (f = 8) (f = 10)
    -- 12
    ++ got 3 false ++ give 3 6 ++ got 7 true ++ give 7 9
    -- 13 and 14. 88 bits leave 7 octets to RLC, note 2.
    ++ [.expires .statusProhibit, .opportunity 7, .submits (statusPdu 18 (if f = 14 then 7 else 10) [])]
    -- 15 to 23
    ++ back 3 9 ++ acks 18 10 4 10 ++ [.expires .statusProhibit]
    -- 24 and 25: the poll of SN 12 has to wait, because SN 10 is missing
    ++ got 11 false ++ got 12 true ++ [.triggersReport (f = 25)]
    -- 26 to 28
    ++ got 10 false ++ give 10 12 ++ [.opportunity 7] ++ (if f = 28 then [] else [.submits (statusPdu 18 13 [])])
    -- 29 to 33
    ++ back 10 12 ++ acks 18 13 11 13 ++ (if f = 28 then [] else [.expires .statusProhibit])
    -- 34 to 37. ACK_SN is 18: SN 18 is missing, but t-Reassembly ran for SN 17 only. The PDU takes 3 + 4 octets.
    ++ got 17 false ++ got 19 true ++ [.expires .reassembly, .opportunity 7]
    ++ [if f = 37 then .submits (statusPdu 18 14 [{ sn := 13 }]) else .submits (statusPdu 18 18 [{ sn := 13, range := some 4 }])]
    -- t-Reassembly started again when it expired, for SN 18, and expires during the 300 ms before step 38.
    ++ [.expires .reassembly, .expires .statusProhibit]
    -- 38 to 40. 112 bits leave 10 octets to RLC, note 4: 3 + 4 + 3.
    ++ got 16 true ++ [.opportunity 10]
    ++ [if f = 40 then .submits (statusPdu 18 18 [{ sn := 13, range := some 3 }]) else .submits (statusPdu 18 20 [{ sn := 13, range := some 3 }, { sn := 18 }])]
    -- 41 to 50
    ++ got 13 false ++ give 13 13 ++ got 14 false ++ give 14 14 ++ got 15 false ++ give 15 17 ++ got 18 false ++ give 18 19
    ++ back 13 19 ++ acks 18 20 14 20

def c237 : Case where
  id := "7.1.2.3.7"
  cites := ["38.322 5.3.4"]
  expected := t237 0
  forbidden := [
    ⟨"Step 8: no STATUS PDU when t-Reassembly expires", t237 8⟩,
    ⟨"Step 10: the STATUS PDU is sent while t-StatusProhibit runs", t237 10⟩,
    ⟨"Step 14: the STATUS PDU has ACK_SN 7, as if the PDU with the poll and those after it had not been received", t237 14⟩,
    ⟨"Step 25: the poll of SN 12 triggers a STATUS report at once, though SN 12 is not below RX_Highest_Status", t237 25⟩,
    ⟨"Step 28: the poll that had to wait is forgotten, and no STATUS PDU is sent", t237 28⟩,
    ⟨"Step 37: the STATUS PDU has NACK_SN 13 without a NACK range, and stops there with ACK_SN 14", t237 37⟩,
    ⟨"Step 40: the STATUS PDU leaves out NACK_SN 18, though there is room for it, and has ACK_SN 18", t237 40⟩]
  left := ["Step 8, check 2: the STATUS PDU comes t-Reassembly (150 ms) after SN 4. The course only says that the timer expired.",
    "Step 10, check 2: it comes t-StatusProhibit (300 ms) after the one of step 8. The course only says that the timer expired.",
    "Step 25: the scheduling request, which belongs to MAC. The course says what would cause it: whether a STATUS report is triggered."]

/-! ### 7.1.2.3.8  AM, reconfiguration

The test runs the same sequence twice, before and after RRC changes the values of three timers. No event gives these values,
so the reconfiguration is a `configured` equal to the first one, for an entity that goes on with its state. -/

/-- `f`: the step of table -2 that fails, in the run that starts at SN `x`. -/
def t238run (x f : Nat) : List Act :=
  let s (sn : Nat) := sdu 99 (sn + 1)
  let got (sn : Nat) : List Act := [.receives (amdPdu 18 false .whole (x + sn) 0 (s (x + sn))), .delivers (s (x + sn))]
  let give (a b : Nat) : List Act := (List.range' (x + a) (b + 1 - a)).map fun sn => .sduFromAbove (sn + 1) (s sn)
  let back (a b : Nat) : List Act := (List.range' a (b + 1 - a)).flatMap fun sn => [.opportunity 102, .submits (amdPdu 18 (sn = b) .whole (x + sn) 0 (s (x + sn)))]
  -- 1 to 11
  gaps x (f = 9) (f = 11)
  -- 13: SN x + 9 comes a second time, with a poll. It is a duplicate.
  ++ got 3 ++ give 3 6 ++ got 7 ++ give 7 9 ++ [.receives (amdPdu 18 true .whole (x + 9) 0 (s (x + 9)))]
  -- 14 and 15
  ++ [.expires .statusProhibit, .opportunity 7, .submits (statusPdu 18 (x + 10) [])]
  -- 16 to 24
  ++ back 3 9 ++ acks 18 (x + 10) (x + 4) (x + 10)
  -- 25 to 27
  ++ got 10 ++ give 10 10 ++ [.opportunity plenty, .submits (amdPdu 18 true .whole (x + 10) 0 (s (x + 10))), .expires .statusProhibit]
  -- 28 and 29
  ++ [.expires .pollRetransmit, .opportunity plenty, .submits (amdPdu 18 (f != 28) .whole (x + 10) 0 (s (x + 10)))] ++ acks 18 (x + 11) (x + 11) (x + 11)

def t238 (f1 f2 : Nat) : List Event := course 1 ue <| [.configured (am 18)] ++ t238run 0 f1 ++ [.configured (am 18)] ++ t238run 11 f2

def c238 : Case where
  id := "7.1.2.3.8"
  cites := ["38.322 5.3.3.1", "38.322 5.3.3.2", "38.322 5.3.3.3", "38.322 5.3.4", "38.322 7.3", "38.331 5.3.5.5.4"]
  expected := t238 0 0
  forbidden := [
    ⟨"Step 9, first run: no STATUS PDU when t-Reassembly expires", t238 9 0⟩,
    ⟨"Step 11, first run: the STATUS PDU is sent while t-StatusProhibit runs", t238 11 0⟩,
    ⟨"Step 28, first run: the AMD PDU sent after t-PollRetransmit expired has no poll", t238 28 0⟩,
    ⟨"Step 9, after the reconfiguration: no STATUS PDU when t-Reassembly expires", t238 0 9⟩,
    ⟨"Step 11, after the reconfiguration: the STATUS PDU is sent while t-StatusProhibit runs", t238 0 11⟩,
    ⟨"Step 28, after the reconfiguration: the AMD PDU sent after t-PollRetransmit expired has no poll", t238 0 28⟩]
  left := ["All that the test is for: that the UE uses the new values of t-Reassembly (150, then 200 ms), t-StatusProhibit (300, then 400 ms) and t-PollRetransmit (400, then 500 ms). No event gives the value of a timer, and nothing is deduced from times. So check 2 of steps 9, 11 and 28 is left out in both runs."]

/-! ### 7.1.2.3.9  AM, reassembly

SDUs of 89 octets, SNs of 18 bits. The test speaks of "SO=0 and LSF=0. No header extension part" in steps 11 to 12, words of LTE: read as a first segment (SI 01), then a last one (SI 10, SO 45). -/

def t239 (f : Nat) : List Event :=
  let s (k : Nat) := sdu 89 k
  -- What a UE delivers that places the last segment one octet too early, over the last octet of the first one
  let bad (k cut : Nat) := piece (s k) 0 (cut - 1) ++ piece (s k) cut (89 - cut)
  let first (k n : Nat) (poll : Bool) : Act := .receives (amdPdu 18 poll .firstSegment (k - 1) 0 (piece (s k) 0 n))
  let last (k so : Nat) (poll : Bool) : Act := .receives (amdPdu 18 poll .lastSegment (k - 1) so (piece (s k) so (89 - so)))
  let r1 := if f = 7 then bad 1 45 else s 1
  let r2 := if f = 8 then bad 2 45 else s 2
  let r3 := if f = 15 then bad 3 45 else s 3
  let r5 := if f = 222 then bad 5 45 else s 5
  let r6 := if f = 302 then bad 6 40 else s 6
  let back (k : Nat) (u : Octets) (poll : Bool) : List Act := [.opportunity 92, .submits (amdPdu 18 poll .whole (k - 1) 0 u)]         -- 768 bits, note 1
  -- t-Reassembly expires, then the STATUS PDU, `wait` telling if t-StatusProhibit still ran
  let report (wait : Bool) (highest : Nat) (pdu : Octets) : List Act :=
    [.expires .reassembly] ++ (if f = 10 ∧ highest = 4 then [] else [.has .rxHighestStatus highest]) ++ (if wait then [.expires .statusProhibit] else []) ++ [.opportunity plenty, .submits pdu]
  course 1 ue <| [.configured (am 18)]
    -- 1 to 5. PDCP keeps SDU#4 and SDU#2 until SDU#1 comes.
    ++ [.receives (amdPdu 18 false .whole 3 0 (s 4)), .delivers (s 4), last 1 45 false, last 2 45 false, first 2 45 false, .delivers r2, first 1 45 false, .delivers r1]
    -- 6 to 8
    ++ [.sduFromAbove 1 r1, .sduFromAbove 2 r2] ++ back 1 r1 false ++ back 2 r2 true
    -- 9A and 10
    ++ report false 4 (if f = 10 then statusPdu 18 2 [] else statusPdu 18 4 [{ sn := 2 }])
    -- 11 to 12
    ++ [first 3 45 false, first 3 45 false, .discards, last 3 45 true, .delivers r3, .sduFromAbove 3 r3, .sduFromAbove 4 (s 4)]
    -- 13 and 14
    ++ [.expires .statusProhibit, .opportunity 7, .submits (statusPdu 18 4 (if f = 14 then [{ sn := 2 }] else []))]
    -- 14A to 16
    ++ back 3 r3 false ++ back 4 (s 4) (f != 151) ++ acks 18 4 1 4
    -- 17 and 18. Step 14 is less than 300 ms before: t-StatusProhibit ends after t-Reassembly. The same in steps 24 and 26.
    ++ [last 5 45 false] ++ report true 5 (statusPdu 18 5 [{ sn := 4, so := if f = 18 then none else some (0, 44) }])
    -- 19 to 22C
    ++ [first 5 45 true, .delivers r5, .sduFromAbove 5 r5, .expires .statusProhibit, .opportunity 7, .submits (statusPdu 18 (if f = 22 then 4 else 5) [])]
    ++ back 5 r5 true ++ acks 18 5 5 5
    -- 23 and 24
    ++ [last 6 60 false] ++ report true 6 (statusPdu 18 6 [{ sn := 5, so := some (0, if f = 24 then 60 else 59) }])
    -- 25 and 26: octets 60 to 88 were there already
    ++ [last 6 40 false, .dropsOctets 60 88] ++ report true 6 (statusPdu 18 6 [{ sn := 5, so := some (0, if f = 26 then 59 else 39) }])
    -- 27 to 31
    ++ [first 6 40 true, .delivers r6, .sduFromAbove 6 r6, .expires .statusProhibit, .opportunity 7, .submits (statusPdu 18 (if f = 30 then 5 else 6) [])]
    ++ back 6 r6 true ++ acks 18 6 6 6

def c239 : Case where
  id := "7.1.2.3.9"
  cites := ["38.322 4.2.1.3.3", "38.322 5.2.3.2.1", "38.322 5.2.3.2.2", "38.322 5.2.3.2.3", "38.322 5.2.3.2.4", "38.322 5.3.4"]
  expected := t239 0
  forbidden := [
    ⟨"Step 7: SDU#1 is put together with one octet lost where its segments meet", t239 7⟩,
    ⟨"Step 8: SDU#2 is put together with one octet lost where its segments meet", t239 8⟩,
    ⟨"Step 10: the STATUS PDU has ACK_SN 2 and no NACK_SN: RX_Highest_Status was not updated", t239 10⟩,
    ⟨"Step 14: the STATUS PDU still has NACK_SN 2, though SDU#3 is complete", t239 14⟩,
    ⟨"Step 15: SDU#3 is put together with one octet lost where its segments meet", t239 15⟩,
    ⟨"Step 15A: SDU#4, the last one to send, has no poll", t239 151⟩,
    ⟨"Step 18: the STATUS PDU has NACK_SN 4 without SOstart and SOend, though a part of it was received", t239 18⟩,
    ⟨"Step 22: the STATUS PDU has ACK_SN 4, though SDU#5 is complete", t239 22⟩,
    ⟨"Step 22B: SDU#5 is put together with one octet lost where its segments meet", t239 222⟩,
    ⟨"Step 24: SOend is 60 and not 59", t239 24⟩,
    ⟨"Step 26: SOend is still 59, though octets 40 to 59 were received", t239 26⟩,
    ⟨"Step 30: the STATUS PDU has ACK_SN 5, though SDU#6 is complete", t239 30⟩,
    ⟨"Step 30B: SDU#6 is put together with one octet lost where its segments meet", t239 302⟩]

/-! ### 7.1.2.3.9a  AM, t-ReassemblyExt-r17

`.reassembly` is the timer in force, here with the value of t-ReassemblyExt-r17, 2200 ms. The loop returns no data in this test.
A UE that uses t-Reassembly, 200 ms, sends its STATUS PDU before the timer in force expires: this is how step 2 fails here. -/

def t239a (f : Nat) : List Event :=
  let missing : Act := .submits (statusPdu 18 1 [{ sn := 0, so := some (0, 6) }])
  course 1 ue <| [.configured (am 18)]
    -- 1
    ++ [.receives (amdPdu 18 false .lastSegment 0 7 (piece (sdu 12 1) 7 5)), .starts .reassembly]
    -- 2
    ++ [.opportunity plenty] ++ (if f = 2 then [missing, .expires .statusProhibit] else [])
    -- 3 and 4
    ++ [.expires .reassembly] ++ (if f = 4 then [] else [.has .rxHighestStatus 1]) ++ [.opportunity plenty] ++ (if f = 4 then [] else [missing])

def c239a : Case where
  id := "7.1.2.3.9a"
  cites := ["38.322 4.2.1.3.3", "38.322 5.2.3.2.1", "38.322 5.2.3.2.3", "38.322 5.2.3.2.4", "38.322 5.3.4", "38.322 7.1", "38.331 6.3.2"]
  expected := t239a 0
  forbidden := [
    ⟨"Step 2: the STATUS PDU is sent before t-ReassemblyExt-r17 expired", t239a 2⟩,
    ⟨"Step 4: no STATUS PDU after t-ReassemblyExt-r17 expired", t239a 4⟩]
  left := ["That the UE ignores t-Reassembly (200 ms) and uses t-ReassemblyExt-r17 (2200 ms): no event gives the value of a timer. If the shorter one is written as an expiry, the course is right."]

/-! ### 7.1.2.3.10  AM, retransmission, with and without segmentation

SDUs of 91 octets, SNs of 18 bits, X = 0 (note 7). Steps 10 and 11 are repeated until RETX_COUNT = maxRetxThreshold - 1. The test leaves maxRetxThreshold to TS 38.508-1;
it is 4 here, which keeps the first retransmission, those that count, and the last one below the threshold. -/

def t2310 (f : Nat) : List Event :=
  let s (k : Nat) := sdu 91 k
  let loop (k : Nat) : List Act := [.receives (amdPdu 18 false .whole (k - 1) 0 (s k)), .delivers (s k), .sduFromAbove k (s k)]
  let send (k size : Nat) : List Act := [.opportunity size, .submits (amdPdu 18 true .whole (k - 1) 0 (s k))]
  let nack (ack k : Nat) (so : Option (Nat × Nat) := none) : Act := .receives (statusPdu 18 ack [{ sn := k - 1, so := so }])
  course 1 ue <| [.configured { am 18 with maxRetxThreshold := 4 }]
    -- 1 to 7
    ++ loop 1 ++ send 1 plenty ++ loop 2 ++ send 2 plenty
    ++ [nack 2 1, .indicatesDelivery 2] ++ (if f = 6 then [.opportunity plenty] else send 1 plenty) ++ acks 18 2 1 1
    -- 8 to 12
    ++ loop 3 ++ send 3 plenty
    ++ (List.range 4).flatMap (fun n => [nack 3 3, .retxCount 3 n] ++ if f = 11 ∧ n = 3 then [.opportunity plenty] else send 3 plenty)
    ++ acks 18 3 3 3
    -- 14 to 16. 808 bits, note 1
    ++ loop 4 ++ send 4 97
    -- 17 to 20. 408 bits: 3 + 44 octets, note 2; 456 bits: 5 + 47 octets and one of padding, note 5
    ++ [nack 4 4, .retxCount 4 0, .opportunity 47]
    ++ (if f = 19 then [.submits (amdPdu 18 false .whole 3 0 (piece (s 4) 0 44)), .carries 4 0 44] else [.submits (amdPdu 18 false .firstSegment 3 0 (piece (s 4) 0 44))])
    ++ [.opportunity 53]
    ++ (if f = 20 then [.submits (amdPdu 18 true .lastSegment 3 43 (piece (s 4) 44 47)), .carries 4 44 47] else [.submits (amdPdu 18 true .lastSegment 3 44 (piece (s 4) 44 47))])
    -- 21 to 25. 240 bits: 3 + 23 octets, note 3, then 5 + 21, note 6
    ++ [nack 4 4 (some (0, 43)), .retxCount 4 1, .opportunity 26]
    ++ (if f = 23 then [.submits (amdPdu 18 false .firstSegment 3 0 (piece (s 4) 1 23)), .carries 4 1 23] else [.submits (amdPdu 18 false .firstSegment 3 0 (piece (s 4) 0 23))])
    ++ [.opportunity 26]
    ++ (if f = 24 then [.submits (amdPdu 18 true .lastSegment 3 23 (piece (s 4) 23 21)), .carries 4 23 21] else [.submits (amdPdu 18 true .middleSegment 3 23 (piece (s 4) 23 21))])
    ++ acks 18 4 4 4

def c2310 : Case where
  id := "7.1.2.3.10"
  cites := ["38.322 5.3.2", "38.322 6.2.2.5", "38.322 6.2.3.3", "38.322 6.2.3.4", "38.322 6.2.3.5", "38.322 6.2.3.7", "38.322 6.2.3.10", "38.322 6.2.3.12", "38.322 6.2.3.14", "38.322 6.2.3.15"]
  expected := t2310 0
  forbidden := [
    ⟨"Step 6: SN 0 is reported missing and is not retransmitted", t2310 6⟩,
    ⟨"Step 11: SN 2 is not retransmitted the last time, though RETX_COUNT is below maxRetxThreshold", t2310 11⟩,
    ⟨"Step 19: the first segment of SDU#4 has SI 00", t2310 19⟩,
    ⟨"Step 20: the second segment has SO 43, and its data starts at octet 44", t2310 20⟩,
    ⟨"Step 23: the first part of segment 1 has the data from octet 1 on, and not from octet 0", t2310 23⟩,
    ⟨"Step 24: the second part of segment 1 has SI 10, as if it ended the SDU", t2310 24⟩]

/-! ### 7.1.2.3.11  AM, re-establishment

SNs of 18 bits; two SDUs of 40 octets, cut here in halves: the test does not say where. -/

def t2311 (f : Nat) : List Event :=
  let s (k : Nat) := sdu 40 k
  let first (sn k : Nat) (poll : Bool) : Act := .receives (amdPdu 18 poll .firstSegment sn 0 (piece (s k) 0 20))
  let last (sn k : Nat) : Act := .receives (amdPdu 18 false .lastSegment sn 20 (piece (s k) 20 20))
  let start : List Act := [.configured (am 18)]
    -- 1 to 4
    ++ [first 0 1 false, last 0 1, .delivers (s 1), last 1 2, .sduFromAbove 1 (s 1), .opportunity plenty, .submits (amdPdu 18 true .whole 0 0 (s 1))]
    -- Note 7: t-Reassembly expires before the reconfiguration, and the UE has no grant for the STATUS PDU.
    ++ [.expires .reassembly]
    -- 5
    ++ [.reestablishmentAsked] ++ (if f = 12 then [] else [.keepsInAll 0])
    ++ (if f = 0 then [.initially .txNextAck 0, .initially .txNext 0, .initially .pollSn 0, .initially .rxNext 0, .initially .rxHighestStatus 0, .initially .rxNextHighest 0] else [])
    -- 8 and 9: PDCP gives SDU#1 again (recoverPDCP). For RLC it is another SDU, with the id 101.
    ++ [.sduFromAbove 101 (s 1), .opportunity plenty, .submits (amdPdu 18 true .whole 0 0 (s 1)), .carries 101 0 40]
    ++ acks 18 1 101 101
    -- 10. Its poll waits until SDU#2 is complete.
    ++ [first 0 2 true]
  course 1 ue <|
    if f = 12 then start ++ [.delivers (s 2), .sduFromAbove 2 (s 2), .opportunity plenty, .submits (amdPdu 18 true .whole 1 0 (s 2))] else
    -- 12 to 15
    start ++ [.opportunity plenty, last 0 2, .delivers (s 2), .sduFromAbove 2 (s 2), .opportunity plenty, .submits (statusPdu 18 1 []),
      .submits (amdPdu 18 true .whole (if f = 14 then 2 else 1) 0 (s 2))] ++ acks 18 2 2 2

def c2311 : Case where
  id := "7.1.2.3.11"
  cites := ["38.322 5.1.2", "38.322 7.1", "38.331 5.3.11"]
  expected := t2311 0
  forbidden := [
    ⟨"Step 12: the last segment of SDU#2 was kept through the re-establishment, and SDU#2 is delivered; cut there", t2311 12⟩,
    ⟨"Step 14: SDU#2 has SN 2 and not 1, as if TX_Next still counted what was sent before the re-establishment", t2311 14⟩]
  left := ["The RRCReconfiguration with sync and its answer: only the request for re-establishment that RLC gets is written."]

/-! ### 7.1.2.3.12  AM, LTM cell switch

SNs of 18 bits. SDU#1 has 91 octets; SDU#2 (PDUs 2 and 3), SDU#3 (PDUs 4 and 5) and SDU#4 (PDUs 6 and 7) have 40, cut in halves here: the test does not say where.

Two places where the test disagrees with the specifications. The course keeps what the test says:
* Steps 33 to 38: RLC has just been re-established (step 31), so all its variables are 0 (38.322 5.1.2). Yet the test goes on with SN 1 in the downlink, and expects
  ACK_SN 2 in step 36 and SN 1 for the SDU in step 37. By 38.322 the UE would send this SDU with SN 0; and SN 0 of the downlink being missing, t-Reassembly would run from step 33,
  expire during step 34, and the STATUS PDUs would have NACK_SN 0. Steps 41 to 54 go on with these SNs, 2 and 3.
  Here the expected course cannot respect 38.322.
* Step 13: SDU#1 was never acknowledged. By 38.331 5.3.5.18.6 PDCP recovers its data after the switch, as step 8 of 7.1.2.3.11 expects, and gives SDU#1 again to RLC, which would send it with SN 0.
  The test expects no SDU in step 16, and SN 0 for SDU#2 in step 19. So no such SDU is written. For RLC alone, this is right.

A segment that comes alone starts t-Reassembly (200 ms), which expires before the cell switch: the UE then has to send a STATUS PDU. The test does not mention it, and does not say that the UE has no grant. -/

def t2312 (f : Nat) : List Event :=
  let s (k : Nat) := if k = 1 then sdu 91 1 else sdu 40 k
  let first (sn k : Nat) : Act := .receives (amdPdu 18 true .firstSegment sn 0 (piece (s k) 0 20))
  let last (sn k : Nat) : Act := .receives (amdPdu 18 false .lastSegment sn 20 (piece (s k) 20 20))
  -- The STATUS PDU that the test does not mention
  let missing (sn : Nat) : List Act := [.expires .reassembly, .opportunity plenty, .submits (statusPdu 18 (sn + 1) [{ sn := sn, so := some (0, 19) }]), .expires .statusProhibit]
  -- SDU#k is complete: STATUS PDU, the SDU comes back with this SN, the SS acknowledges it.
  let done (ack k sn : Nat) : List Act := [.delivers (s k), .sduFromAbove k (s k), .opportunity plenty, .submits (statusPdu 18 ack []), .submits (amdPdu 18 true .whole sn 0 (s k))]
  -- 1 to 12
  let part1 : List Act := [.configured (am 18), .receives (amdPdu 18 false .whole 0 0 (s 1)), .delivers (s 1), .sduFromAbove 1 (s 1), .opportunity plenty, .submits (amdPdu 18 true .whole 0 0 (s 1)),
      last 1 2] ++ missing 1
    -- 13: ltm-NoResetID is absent, RLC is re-established. An LTM cell switch also asks to reset RETX_COUNT: only SDU#1 is still there.
    ++ [.retxCountResetAsked 1, .reestablishmentAsked] ++ (if f = 16 then [] else [.keepsInAll 0])
    -- 15
    ++ [first 0 2]
  course 1 ue <|
    if f = 16 then part1 ++ [.delivers (s 2), .sduFromAbove 2 (s 2), .opportunity plenty, .submits (amdPdu 18 true .whole 0 0 (s 2))] else
    -- 16 to 20
    let part2 := part1 ++ [.opportunity plenty, last 0 2] ++ done 1 2 (if f = 19 then 1 else 0) ++ acks 18 1 2 2 ++ [.expires .statusProhibit]
      -- 23 to 30
      ++ [last 1 3] ++ missing 1
      -- 31: ltm-NoResetID (1) is not ltm-ServingCellNoResetID (2), RLC is re-established
      ++ [.reestablishmentAsked] ++ (if f = 34 then [] else [.keepsInAll 0])
      -- 33
      ++ [first 1 3]
    if f = 34 then part2 ++ done 2 3 1 else
    -- 34 to 38, with the SNs of the test
    let part2 := part2 ++ [.opportunity plenty, last 1 3]
    if f = 37 then part2 ++ [.opportunity plenty, .submits (statusPdu 18 2 [])] else
    part2 ++ done 2 3 1 ++ acks 18 2 3 3 ++ [.expires .statusProhibit]
      -- 41 to 48, with the SNs of the test
      ++ [last 2 4] ++ missing 2
      -- 49: ltm-NoResetID (1) is ltm-ServingCellNoResetID (1), RLC goes on. No SDU waits for an acknowledgement, so there is no RETX_COUNT to reset.
      -- 51 to 54
      ++ [first 2 4] ++ (if f = 53 then [.opportunity plenty] else done 3 4 2 ++ acks 18 3 4 4)

def c2312 : Case where
  id := "7.1.2.3.12"
  cites := ["38.331 5.3.5.18.6", "38.322 5.1.2", "38.322 7.1"]
  expected := t2312 0
  forbidden := [
    ⟨"Step 16: the last segment of SDU#2 was kept through the first cell switch, and SDU#2 is delivered; cut there", t2312 16⟩,
    ⟨"Step 19: SDU#2 has SN 1 and not 0: TX_Next was not reset", t2312 19⟩,
    ⟨"Step 34: the last segment of SDU#3 was kept through the second cell switch, and SDU#3 is delivered; cut there", t2312 34⟩,
    -- Not a wrong SN: SN 0, which is not the one of the test, is the one of 38.322.
    ⟨"Step 37: SDU#3 is complete and is not delivered; cut there", t2312 37⟩,
    ⟨"Step 53: the last segment of SDU#4 was lost in the third cell switch, though no re-establishment was asked: SDU#4 is not delivered", t2312 53⟩]
  left := ["The choice that the test is for: RRC compares ltm-NoResetID with ltm-ServingCellNoResetID and asks RLC for a re-establishment or not. The course only has the request that results.",
    "The cells: on which one each PDU passes.", "The messages of RRC, MAC and PHY that lead to each cell switch."]

/-! ### 7.1.2.3.15  AM, no retransmission after a discard

SNs of 18 bits, SDUs of 91 octets. -/

def t2315 (f : Nat) : List Event :=
  let s (k : Nat) := sdu 91 k
  let send (k : Nat) : List Act := [.opportunity plenty, .submits (amdPdu 18 true .whole (k - 1) 0 (s k))]
  let loop (k : Nat) : List Act := [.receives (amdPdu 18 false .whole (k - 1) 0 (s k)), .delivers (s k), .sduFromAbove k (s k)] ++ send k
  let nack : Act := .receives (statusPdu 18 3 [{ sn := 1 }])
  course 1 ue <| [.configured { am 18 with stopReTxDiscardedSdu := true }]
    -- 1 to 8
    ++ loop 1 ++ loop 2 ++ loop 3 ++ [nack, .indicatesDelivery 1, .indicatesDelivery 3] ++ send 2
    -- 9: discardTimer expires in PDCP
    ++ [.discardAsked 2]
    -- 10 and 11
    ++ [nack] ++ (if f = 11 then send 2 else [.considersNot 2, .opportunity plenty])

def c2315 : Case where
  id := "7.1.2.3.15"
  cites := ["38.322 5.2.3.1.1"]
  expected := t2315 0
  forbidden := [⟨"Step 11: SDU#2 is retransmitted though PDCP discarded it", t2315 11⟩]
  left := ["That PDCP gives the discard indication when its discardTimer (500 ms) expires: the course has the indication only."]

end RlcTests

open RlcTests in
def cases : List Case := [c221, c223, c224, c225, c225a, c226, c231, c2310, c2311, c2312, c2315, c233, c235, c236, c237, c238, c239, c239a]
