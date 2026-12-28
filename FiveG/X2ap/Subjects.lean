import FiveG.X2ap.SgNBReleaseProcedure

/-! The rules of the MeNB initiated SgNB Release, and one course of events where all of them are at work. -/
namespace FiveG.X2ap

/-- EN-DC X2 Setup. A first UE is added and released with every element of the request, once a target MeNB has taken it over; a second one is released before the en-gNB has given an identifier. -/
def sgNBReleaseScenario : List Event := [
  .packet ⟨1, 1000, "x2ap", "menb", "en-gnb", [0, 36, 0, 3, 0, 0, 0], none⟩,
  .packet ⟨2, 2000, "x2ap", "menb", "en-gnb", [0, 27, 0, 43, 0, 0, 3, 0, 111, 0, 2, 0, 100, 0, 205, 0, 23, 1, 0, 209, 0, 7, 10, 32, 32, 0, 0, 0, 0, 0, 209, 0, 7, 12, 40, 128, 0, 0, 0, 0, 0, 157, 0, 3, 0, 0, 3], none⟩,
  .packet ⟨3, 3000, "x2ap", "en-gnb", "menb", [32, 27, 0, 24, 0, 0, 3, 0, 111, 0, 2, 0, 100, 0, 207, 0, 4, 128, 1, 17, 112, 0, 157, 0, 3, 0, 0, 3], none⟩,
  .inside 4 4000 "en-gnb" "hosts E-RAB" [0, 100, 5, 0],
  .inside 5 5000 "menb" "has a Conditional PSCell Change triggered" [0, 100],
  .inside 6 6000 "menb" "requests UL forwarding" [0, 100, 5],
  .inside 7 7000 "menb" "requests DL forwarding" [0, 100, 5],
  .packet ⟨8, 8000, "x2ap", "target-menb", "en-gnb", [0, 27, 0, 17, 0, 0, 2, 0, 111, 0, 2, 0, 200, 0, 207, 0, 4, 128, 1, 17, 112], none⟩,
  .inside 9 9000 "target-menb" "reconfigures E-RAB as MN-terminated" [0, 100, 5],
  .inside 10 10000 "menb" "encodes CG-ConfigInfo" [0, 64, 32],
  .inside 11 11000 "menb" "wants the release of the resources" [0, 100],
  .inside 12 12000 "menb" "sends SGNB RELEASE REQUEST" [0, 31, 64, 92, 0, 0, 8, 0, 111, 0, 2, 0, 100, 0, 207, 0, 4, 128, 1, 17, 112, 0, 5, 64, 2, 10, 128, 0, 231, 64, 34, 1, 0, 232, 64, 22, 10, 8, 48, 31, 10, 0, 0, 1, 0, 0, 0, 1, 3, 224, 10, 0, 0, 1, 0, 0, 0, 2, 0, 232, 64, 3, 12, 32, 128, 0, 154, 64, 1, 0, 0, 157, 0, 3, 0, 0, 3, 0, 206, 0, 4, 3, 0, 64, 32, 1, 83, 64, 7, 0, 0, 2, 64, 2, 10, 21],
  .packet ⟨13, 13000, "x2ap", "menb", "en-gnb", [0, 31, 64, 92, 0, 0, 8, 0, 111, 0, 2, 0, 100, 0, 207, 0, 4, 128, 1, 17, 112, 0, 5, 64, 2, 10, 128, 0, 231, 64, 34, 1, 0, 232, 64, 22, 10, 8, 48, 31, 10, 0, 0, 1, 0, 0, 0, 1, 3, 224, 10, 0, 0, 1, 0, 0, 0, 2, 0, 232, 64, 3, 12, 32, 128, 0, 154, 64, 1, 0, 0, 157, 0, 3, 0, 0, 3, 0, 206, 0, 4, 3, 0, 64, 32, 1, 83, 64, 7, 0, 0, 2, 64, 2, 10, 21], none⟩,
  .inside 14 14000 "en-gnb" "supports the UE Context Kept Indicator" [],
  .inside 15 15000 "en-gnb" "supports the status of transferred E-RABs" [],
  .inside 16 16000 "en-gnb" "supports the release after a Conditional PSCell Change" [],
  .inside 17 17000 "menb" "supports the SCG UE History Information" [],
  .inside 18 18000 "en-gnb" "stops providing user data to the UE" [0, 100],
  .inside 19 19000 "en-gnb" "considers the Conditional PSCell Change executed" [0, 100],
  .inside 20 20000 "en-gnb" "confirms the release" [0, 100],
  .inside 21 21000 "en-gnb" "initiates the release of" [0, 100, 0],
  .packet ⟨22, 22000, "x2ap", "en-gnb", "menb", [32, 31, 64, 42, 0, 0, 5, 0, 111, 64, 2, 0, 100, 0, 207, 64, 4, 128, 1, 17, 112, 0, 157, 0, 3, 0, 0, 3, 1, 62, 64, 7, 0, 1, 63, 64, 2, 10, 0, 1, 159, 64, 3, 0, 1, 0], none⟩,
  .inside 23 23000 "menb" "starts counting the time since the release" [0, 100],
  .inside 24 24000 "menb" "updates the UE History Information with the PSCell history" [0, 100],
  .packet ⟨25, 25000, "x2ap", "en-gnb", "menb", [0, 4, 64, 50, 0, 0, 5, 0, 10, 0, 2, 0, 0, 0, 9, 0, 2, 0, 100, 0, 18, 64, 16, 0, 0, 19, 64, 11, 10, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 155, 0, 3, 0, 0, 3, 0, 207, 64, 4, 128, 1, 17, 112], none⟩,
  .inside 26 26000 "en-gnb" "forwards UL packets" [0, 100, 5, 0, 0, 0, 1, 10, 0, 0, 1],
  .packet ⟨27, 27000, "gtpu", "en-gnb", "menb", [48, 255, 0, 4, 0, 0, 0, 1, 1, 2, 3, 4], none⟩,
  .inside 28 28000 "en-gnb" "forwards DL packets" [0, 100, 5, 0, 0, 0, 2, 10, 0, 0, 1],
  .packet ⟨29, 29000, "gtpu", "en-gnb", "menb", [48, 255, 0, 4, 0, 0, 0, 2, 1, 2, 3, 4], none⟩,
  .packet ⟨30, 30000, "s1ap", "menb", "mme", [32, 23, 0, 23, 0, 0, 3, 0, 0, 64, 2, 0, 5, 0, 8, 64, 2, 0, 5, 1, 41, 64, 4, 0, 0, 0, 7], none⟩,
  .packet ⟨31, 31000, "x2ap", "menb", "en-gnb", [0, 27, 0, 9, 0, 0, 1, 0, 111, 0, 2, 0, 101], none⟩,
  .packet ⟨32, 32000, "x2ap", "menb", "en-gnb", [0, 31, 64, 15, 0, 0, 2, 0, 111, 0, 2, 0, 101, 0, 5, 64, 2, 10, 128], none⟩,
  .inside 33 33000 "en-gnb" "stops providing user data to the UE" [0, 101],
  .packet ⟨34, 34000, "x2ap", "en-gnb", "menb", [32, 31, 64, 17, 0, 0, 2, 0, 111, 64, 2, 0, 101, 0, 207, 64, 4, 128, 1, 17, 113], none⟩,
  .inside 35 35000 "menb" "starts counting the time since the release" [0, 101]]

def sgNBRelease : Subject where
  title := "X2AP: MeNB initiated SgNB Release"
  members := [⟨releaseMandatory.watch⟩, ⟨releaseMayGiveSgNBId.watch⟩, ⟨releaseMayListERabs.watch⟩, ⟨releaseMayGiveUlEndpoint.watch⟩,
    ⟨releaseMayGiveDlEndpoint.watch⟩, ⟨releaseMayKeepContext.watch⟩, ⟨releaseMayExtendMeNBId.watch⟩, ⟨releaseMayCarryContainer.watch⟩,
    ⟨releaseMayListTransferred.watch⟩, ⟨releaseTypes.watch⟩, ⟨releaseRange.watch⟩, ⟨releaseCriticality.watch⟩, ⟨releaseChoiceTag.watch⟩,
    ⟨releaseType.watch⟩, ⟨releaseDirection.watch⟩, ⟨releaseAsksForRelease.watch⟩, ⟨releaseMeNBId.watch⟩, ⟨releaseSgNBId.watch⟩,
    ⟨releaseMeNBIdExtension.watch⟩, ⟨releaseShowsConfiguration.watch⟩, ⟨releaseUlEndpoint.watch⟩, ⟨releaseDlEndpoint.watch⟩, ⟨releaseContainer.watch⟩,
    ⟨releaseTransferredMeaning.watch⟩, ⟨releaseInitiation.watch⟩, ⟨releaseStopsUserData.watch⟩, ⟨releaseIncludesObtainedId.watch⟩,
    ⟨releaseGivesForwardingEndpoint.watch⟩, ⟨releaseForwards.watch⟩, ⟨releaseKeepsContext.watch⟩, ⟨releaseAcknowledged.watch⟩, ⟨releaseRlcMode.watch⟩,
    ⟨releaseIgnoresId.watch⟩, ⟨releaseCountsTime.watch⟩, ⟨releaseReportsTime.watch⟩, ⟨releaseUpdatesHistory.watch⟩, ⟨releaseSendsStatus.watch⟩,
    ⟨releaseAfterCpc.watch⟩]
  scenario := sgNBReleaseScenario
  together := Or.inr (by decide +kernel)

end FiveG.X2ap
