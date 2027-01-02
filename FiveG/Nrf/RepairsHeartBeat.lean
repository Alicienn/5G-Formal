import FiveG.Nrf.Requests

/-! What the first readings of 29.510 left open in 5.2.2.3.2: the resource to which a heart-beat goes. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-- A heart-beat goes to the resource of the NF instance that sends it: the last segment of its path is the NF instance ID of its sender, in any case of the letters. -/
abbrev heartBeatIsForTheSender : Rule (NrfSent "instance of a heart-beat") where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.asksFor [.heartBeat] = true ∧ x.sent.originates = true ∧ x.sent.sender.instanceId ≠ ""
  demands x := sameText x.resource x.sent.sender.instanceId = true
  respected := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"}]" (id := aConsumer.instanceId) }
  broken := { sent := nrfAsk .heartBeat "[{\"op\":\"replace\",\"path\":\"/nfStatus\",\"value\":\"REGISTERED\"}]" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartBeatIsForTheSender.watch : Watch heartBeatIsForTheSender where read := nrfMessages "instance of a heart-beat"

def heartBeatRepairSubject : Subject where
  title := "5G NRF: resource of a heart-beat"
  members := [⟨heartBeatIsForTheSender.watch⟩]
  scenario := nrfCourseOfMessage 1 heartBeatIsForTheSender.respected
  together := Or.inr (by decide +kernel)

end FiveG.Nrf
