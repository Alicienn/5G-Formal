import FiveG.E1ap.Reporting

/-! The rules of E1AP reporting that hold together, each group with one course of events where all of them are at work. -/
namespace FiveG.E1ap

/-- E1 Setup, a request to measure and its answer, then the update. -/
def statusUpdateScenario : List Event := [
  .packet ⟨1, 1000, "e1ap", "gnb-cu-up", "gnb-cu-cp", [0, 3, 0, 3, 0, 0, 0], none⟩,
  .packet ⟨2, 2000, "e1ap", "gnb-cu-cp", "gnb-cu-up", [0, 22, 0, 21, 0, 0, 3, 0, 57, 0, 2, 0, 1, 0, 89, 0, 3, 0, 0, 0, 0, 91, 0, 1, 0], none⟩,
  .packet ⟨3, 3000, "e1ap", "gnb-cu-up", "gnb-cu-cp", [32, 22, 0, 23, 0, 0, 3, 0, 57, 0, 2, 0, 1, 0, 89, 0, 3, 0, 0, 0, 0, 90, 64, 3, 0, 15, 254], none⟩,
  .inside 4 4000 "gnb-cu-up" "sends RESOURCE STATUS UPDATE" [0, 23, 64, 46, 0, 0, 5, 0, 57, 0, 2, 0, 7, 0, 89, 0, 3, 0, 0, 0, 0, 90, 64, 3, 0, 15, 254, 0, 94, 64, 10, 16, 15, 66, 64, 60, 64, 7, 161, 32, 100, 0, 95, 64, 5, 16, 30, 132, 127, 0],
  .packet ⟨5, 5000, "e1ap", "gnb-cu-up", "gnb-cu-cp", [0, 23, 64, 46, 0, 0, 5, 0, 57, 0, 2, 0, 7, 0, 89, 0, 3, 0, 0, 0, 0, 90, 64, 3, 0, 15, 254, 0, 94, 64, 10, 16, 15, 66, 64, 60, 64, 7, 161, 32, 100, 0, 95, 64, 5, 16, 30, 132, 127, 0], none⟩]

def statusUpdate : Subject where
  title := "E1AP: RESOURCE STATUS UPDATE"
  members := [⟨updateMandatory.watch⟩, ⟨updateMayGiveTnlCapacity.watch⟩, ⟨updateMayGiveHwCapacity.watch⟩, ⟨updateTypes.watch⟩, ⟨updateCriticality.watch⟩,
    ⟨updateType.watch⟩, ⟨updateDirection.watch⟩, ⟨updateReportsRequested.watch⟩, ⟨updateCuCpId.watch⟩, ⟨updateCuUpId.watch⟩]
  scenario := statusUpdateScenario
  together := Or.inr (by decide +kernel)

/-- E1 Setup, a collection that starts, two reports 500 ms apart, then the request to stop it. -/
def dataCollectionScenario : List Event := [
  .packet ⟨1, 1000, "e1ap", "gnb-cu-cp", "gnb-cu-up", [0, 4, 0, 3, 0, 0, 0], none⟩,
  .inside 2 2000 "gnb-cu-cp" "aims to start information reporting" [0, 2],
  .inside 3 3000 "gnb-cu-cp" "sends DATA COLLECTION REQUEST" [0, 40, 0, 41, 0, 0, 6, 0, 57, 0, 2, 0, 8, 0, 89, 0, 3, 0, 0, 1, 0, 223, 0, 1, 0, 0, 224, 0, 4, 176, 0, 0, 0, 0, 225, 64, 1, 0, 0, 237, 64, 3, 0, 19, 135],
  .packet ⟨4, 4000, "e1ap", "gnb-cu-cp", "gnb-cu-up", [0, 40, 0, 41, 0, 0, 6, 0, 57, 0, 2, 0, 8, 0, 89, 0, 3, 0, 0, 1, 0, 223, 0, 1, 0, 0, 224, 0, 4, 176, 0, 0, 0, 0, 225, 64, 1, 0, 0, 237, 64, 3, 0, 19, 135], none⟩,
  .inside 5 5000 "gnb-cu-up" "supports averaging over the reporting periodicity" [],
  .packet ⟨6, 6000, "e1ap", "gnb-cu-up", "gnb-cu-cp", [32, 40, 0, 23, 0, 0, 3, 0, 57, 0, 2, 0, 8, 0, 89, 0, 3, 0, 0, 1, 0, 90, 64, 3, 0, 0, 8], none⟩,
  .inside 7 7000 "gnb-cu-up" "takes as requested" [0, 2, 1, 3],
  .inside 8 8000 "gnb-cu-up" "averages" [0, 2, 1, 1, 244],
  .inside 9 9000 "gnb-cu-up" "averages" [0, 2, 3, 1, 244],
  .packet ⟨10, 510000, "e1ap", "gnb-cu-up", "gnb-cu-cp", [0, 41, 64, 23, 0, 0, 3, 0, 57, 0, 2, 0, 3, 0, 89, 0, 3, 0, 0, 1, 0, 90, 64, 3, 0, 0, 8], none⟩,
  .packet ⟨11, 1010000, "e1ap", "gnb-cu-up", "gnb-cu-cp", [0, 41, 64, 23, 0, 0, 3, 0, 57, 0, 2, 0, 3, 0, 89, 0, 3, 0, 0, 1, 0, 90, 64, 3, 0, 0, 8], none⟩,
  .inside 12 1011000 "gnb-cu-cp" "aims to stop information reporting" [0, 2],
  .inside 13 1012000 "gnb-cu-cp" "sends DATA COLLECTION REQUEST" [0, 40, 0, 28, 0, 0, 4, 0, 57, 0, 2, 0, 9, 0, 89, 0, 3, 0, 0, 1, 0, 90, 64, 3, 0, 0, 8, 0, 223, 0, 1, 64],
  .packet ⟨14, 1013000, "e1ap", "gnb-cu-cp", "gnb-cu-up", [0, 40, 0, 28, 0, 0, 4, 0, 57, 0, 2, 0, 9, 0, 89, 0, 3, 0, 0, 1, 0, 90, 64, 3, 0, 0, 8, 0, 223, 0, 1, 64], none⟩]

def dataCollection : Subject where
  title := "E1AP: DATA COLLECTION REQUEST"
  members := [⟨collectionMandatory.watch⟩, ⟨collectionStopNeedsCuUpId.watch⟩, ⟨collectionCuUpIdOnlyToStop.watch⟩, ⟨collectionStartNeedsCharacteristics.watch⟩,
    ⟨collectionCharacteristicsOnlyToStart.watch⟩, ⟨collectionMayGivePeriodicity.watch⟩, ⟨collectionMayConfigureUePerformance.watch⟩,
    ⟨collectionTypes.watch⟩, ⟨collectionCriticality.watch⟩, ⟨collectionType.watch⟩, ⟨collectionDirection.watch⟩, ⟨collectionStartsReporting.watch⟩,
    ⟨collectionCuCpId.watch⟩, ⟨collectionCuUpId.watch⟩, ⟨collectionBitmap.watch⟩, ⟨collectionOtherBits.watch⟩, ⟨collectionReportsPeriodically.watch⟩,
    ⟨collectionAveragingWindow.watch⟩]
  scenario := dataCollectionScenario
  together := Or.inr (by decide +kernel)

end FiveG.E1ap
