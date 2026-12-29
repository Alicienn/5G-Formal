import FiveG.NrRlc.Events
open FiveG FiveG.NrRlc
def start : Event := say 1 0 "UE BCCH" (.configured { kind := .tmReceiving, channel := .bcch })
def cases : List Checkpoint.Case := [
  { id := "good", cites := ["38.322 5.2.1.2.1"]
    expected := [start, say 2 1 "UE BCCH" (.receives [1, 2]), say 3 2 "UE BCCH" (.delivers [1, 2])]
    forbidden := [⟨"nothing delivered", [start, say 2 1 "UE BCCH" (.receives [1, 2])]⟩, ⟨"not an error, so nothing must catch it", [start]⟩] },
  { id := "wrong", cites := ["38.322 5.2.1.2.1"], expected := [start, say 2 1 "UE BCCH" (.receives [1, 2])], forbidden := [] }]
