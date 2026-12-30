import FiveG.Nas.Initiation
import FiveG.Nas.Completion
import FiveG.Nas.Abnormal
import FiveG.Nas.NetworkInitiation
import FiveG.Nas.NetworkCompletion
import FiveG.Nas.Messages
import FiveG.Nas.UeCompletion
import FiveG.Nas.Illegal
import FiveG.Nas.PlaceNotAllowed
import FiveG.Nas.SnpnNotAllowed
import FiveG.Nas.ServiceNotAllowed
import FiveG.Nas.CagNotAllowed
import FiveG.Nas.OtherCauses

/-! How a course of events of NAS is written. Every scenario of NAS starts from this small file, so that they are all built at the same time. -/
namespace FiveG.Nas

/-- To write courses of events shortly: facts that hold, facts that do not, a cause with what the node does and does not do, the end. -/
def know (l : List Act) : List (Saying × Act) := l.map (.fact, ·)
def lack (l : List Act) : List (Saying × Act) := l.map (.noFact, ·)
def on (cause : Act) (done : List Act) (omitted : List Act := []) : List (Saying × Act) := (.cause, cause) :: done.map (.deed, ·) ++ omitted.map (.omission, ·)
def ends : List (Saying × Act) := [(.settled, { verb := "settles" })]

end FiveG.Nas
