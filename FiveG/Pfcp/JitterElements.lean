import FiveG.Pfcp.ElementAdditionSubject

/-! The two ends of the range in an N6 Jitter Measurement (29.244 8.2.222). Its layout, its flag, its spare bits and its meaning stand in the general rules of `ElementCoding.lean`, `ElementAdditions.lean` and `ElementMeanings.lean`; what they leave out is that these two numbers have a sign: a burst may come before the moment at which it was expected. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-- A number of 32 bits in two's complement. -/
def signedOf32 (n : Nat) : Int := if n < 2147483648 then n else (n : Int) - 4294967296
example : signedOf32 4294967293 = -3 ∧ signedOf32 7 = 7 := by decide +kernel

/-- The two ends of the range that an N6 Jitter Measurement gives, as the 32 bits of each.
From: 29.244 8.2.222 -/
structure JitterRange where
  lower : Nat
  higher : Nat
deriving DecidableEq
def jitterRangeOf (x : IeSeen) : List JitterRange := if x.type != 327 then [] else
  match x.got.find? (·.name == "Lower DL Jitter Measurement"), x.got.find? (·.name == "Higher DL Jitter Measurement") with
  | some l, some h => [⟨l.value, h.value⟩]
  | _, _ => []
def jitterRangesSent (s : PfcpStep) : List JitterRange := (elementsSeen s).flatMap jitterRangeOf

/-- The lower and the higher jitter are the two ends of a range, as signed numbers: the lower one is not above the higher one. -/
abbrev jitterRangeIsInOrder : Rule JitterRange where
  sources := [⟨"29.244", "8.2.222"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.lower < 4294967296 ∧ x.higher < 4294967296
  demands x := signedOf32 x.lower ≤ signedOf32 x.higher
  respected := ⟨4294967293, 7⟩
  broken := ⟨7, 4294967293⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jitterRangeIsInOrder.watch : Watch jitterRangeIsInOrder where read := observe jitterRangesSent

/-- What a node says of one end of this range: that it is a negative number of milliseconds, a burst that came before its ideal start, or that it is not.
From: 29.244 8.2.222 -/
structure JitterSign where
  bits : Nat
  negative : Bool
deriving DecidableEq
/-- The words of `PfcpAct.meant` for it, for the lower and for the higher end. -/
def lowerJitterIsNegative : String := "the lower end of the downlink jitter is a negative number of milliseconds: early"
def higherJitterIsNegative : String := "the higher end of the downlink jitter is a negative number of milliseconds: early"
def jitterSignsTold (s : PfcpStep) : List JitterSign := match s.happens with
  | .acts n (.meant 327 f b) => ((elementsLastSentBy s n).flatMap jitterRangeOf).flatMap fun x =>
    if f == lowerJitterIsNegative then [⟨x.lower, b⟩] else if f == higherJitterIsNegative then [⟨x.higher, b⟩] else []
  | _ => []

/-- Each end of the range is written as a signed number of 32 bits: its first bit is set when the jitter is negative, and only then. -/
abbrev jitterIsSigned : Rule JitterSign where
  sources := [⟨"29.244", "8.2.222"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.bits < 4294967296
  demands x := x.negative = decide (signedOf32 x.bits < 0)
  respected := ⟨4294967293, true⟩
  broken := ⟨4294967293, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def jitterIsSigned.watch : Watch jitterIsSigned where read := observe jitterSignsTold

/-- A UPF reports a jitter between 3 ms early and 7 ms late, and says what it means. -/
def jitterCourse : List Event := course (pair "smf" "upf" .n4 1 ++ [
  establish 1 7 [group 1 [pdrId 1, ie 29 [0, 0, 0, 9], group 2 [fromSide 0], ie 95 [0], farId 1], far 1 2 [group 4 [towards 1]]], established 1 7 9 [],
  report 2 7 [ie 39 [2], ie 327 ([1] ++ octets 4 20 ++ octets 4 4294967293 ++ octets 4 7)],
  does "upf" (.meant 327 lowerJitterIsNegative true), does "upf" (.meant 327 higherJitterIsNegative false), reported 2 9])

def jitterSubject : Subject where
  title := "PFCP: the signs of an N6 jitter"
  members := [⟨jitterRangeIsInOrder.watch⟩, ⟨jitterIsSigned.watch⟩]
  scenario := jitterCourse
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
