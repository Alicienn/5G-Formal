import FiveG.Security.Messages

/-! What the answers of the AUSF show of the protection of the steering of roaming and of the update of the UE parameters (33.501 6.14.2 and 6.15.2). The messages are those of 29.509, read as `FiveG/Ausf/Node.lean` reads them. -/
namespace FiveG.Security
open FiveG.Ausf FiveG.Sbi
open FiveG.Nrf (textAt)

/-- The names of the code and of the counter in an answer about the steering of roaming or the UE parameters. -/
def codeAndCounter {a : String} (x : AusfSent a) : List String := if x.opIn [.protectSor] then ["sorMacIausf", "counterSor"] else ["upuMacIausf", "counterUpu"]

/-- The AUSF that protects an information for the UE gives the code together with the counter with which it made it. -/
abbrev codeComesWithItsCounter : Rule (AusfSent "33.501: code and counter of the AUSF") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.protectSor, .protectUpu] 200 = true
  demands x := ∀ n ∈ codeAndCounter x, (textAt x.json n).isSome = true
  respected := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":false}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterSor\":\"0001\"}" }
  broken := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":false}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def codeComesWithItsCounter.watch : Watch codeComesWithItsCounter where read := ausfMessages "33.501: code and counter of the AUSF"

/-- The counter in the answer is not 0x0000, a value with which no code is made. -/
abbrev counterOfTheAusfIsNotZero : Rule (AusfSent "33.501: counter of the AUSF") where
  sources := [⟨"33.501", "6.14.2.3"⟩, ⟨"33.501", "6.15.2.2"⟩]
  strength := .must
  actors := ["AUSF"]
  applies x := x.givesStatus [.protectSor, .protectUpu] 200 = true ∧ ((codeAndCounter x).drop 1).any (fun n => (textAt x.json n).isSome) = true
  demands x := ∀ n ∈ (codeAndCounter x).drop 1, textAt x.json n ≠ some "0000"
  respected := { sent := codeComesWithItsCounter.respected.sent }
  broken := { sent := ausfAnswer (ausfAsk .protectSor "{\"ackInd\":false}") 200 "{\"sorMacIausf\":\"0123456789abcdef0123456789abcdef\",\"counterSor\":\"0000\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def counterOfTheAusfIsNotZero.watch : Watch counterOfTheAusfIsNotZero where read := ausfMessages "33.501: counter of the AUSF"

def homeUpdateMessagesSubject : Subject where
  title := "5G security: the answers of the AUSF that protect what the home network sends (33.501 6.14.2 and 6.15.2)"
  members := [⟨codeComesWithItsCounter.watch⟩, ⟨counterOfTheAusfIsNotZero.watch⟩]
  scenario := ausfCourseOfMessage 1 codeComesWithItsCounter.respected ++ ausfCourseOfMessage 2 counterOfTheAusfIsNotZero.respected
  together := Or.inr (by decide +kernel)

end FiveG.Security
