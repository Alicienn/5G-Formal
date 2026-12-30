import FiveG.NrRrc.Reading

/-! How a course of events of NR RRC is written shortly. The scenarios of NR RRC start from this small file. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act Saying)

/-- Facts that hold.
Differs: FiveG.Nas.know, the same words, here without importing the NAS rules that its file imports -/
def knowing (l : List Act) : List (Saying × Act) := l.map (.fact, ·)
/-- Facts that cease.
Differs: FiveG.Nas.lack, the same words, here without importing the NAS rules that its file imports -/
def ceasing (l : List Act) : List (Saying × Act) := l.map (.noFact, ·)
/-- A cause with what the node does and does not do.
Differs: FiveG.Nas.on, the same words, here without importing the NAS rules that its file imports -/
def uponCause (cause : Act) (done : List Act) (omitted : List Act := []) : List (Saying × Act) := (.cause, cause) :: done.map (.deed, ·) ++ omitted.map (.omission, ·)
/-- The end.
Differs: FiveG.Nas.ends, the same words, here without importing the NAS rules that its file imports -/
def settling : List (Saying × Act) := [(.settled, { verb := "settles" })]
/-- A UE, or a network node, from the start of its course. -/
def aUe : List (Saying × Act) := [(.fact, FiveG.Nas.isUe)]
def aNetwork : List (Saying × Act) := [(.fact, FiveG.Nas.isNetwork)]

end FiveG.NrRrc
