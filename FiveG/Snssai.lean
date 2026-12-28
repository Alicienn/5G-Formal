import FiveG.Json
/-! Network slices. -/
namespace FiveG

/-- A network slice: its Slice/Service Type and, when there is one, its Slice Differentiator.
From: 23.003 28.4.2, 29.571 5.4.4.2
Also: S-NSSAI, SNSSAI -/
structure Snssai where
  sst : Nat
  sd : Option Nat := none
deriving DecidableEq

/-- The six hexadecimal digits of an `sd` attribute, as a number. -/
def Snssai.readSd : Json → Option Nat
  | .string s => if s.toList.length = 6 then hexNumber s.toList else none
  | _ => none

/-- The slice that a JSON value of type Snssai names. `none` if the value breaks the definition of the type:
`sst` once, an integer from 0 to 255; `sd` at most once, six hexadecimal digits. -/
def Snssai.ofJson (j : Json) : Option Snssai :=
  match j.values "sst", j.values "sd" with
  | [.integer sst], [] => if 0 ≤ sst ∧ sst ≤ 255 then some ⟨sst.toNat, none⟩ else none
  | [.integer sst], [sd] => if 0 ≤ sst ∧ sst ≤ 255 then (readSd sd).map fun d => ⟨sst.toNat, some d⟩ else none
  | _, _ => none

end FiveG
