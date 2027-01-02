import FiveG.Smf.ProceduresAnchorReports

/-! The subjects of the rules of `FiveG/Smf/ProceduresAnchorReports.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresAnchorReportsSubject1 : Subject where
  title := "5G SMF procedures: local anchors that an I-SMF controls"
  members := [⟨localAnchorsAreNotForHomeRouting.watch⟩, ⟨localAnchorIsDescribed.watch⟩, ⟨changedAnchorIsDescribedTwice.watch⟩, ⟨classifierGivesItsTunnel.watch⟩,
    ⟨newPrefixComesFromTheLocalSide.watch⟩, ⟨usageIsReportedOverN4.watch⟩, ⟨usageTravelsInPfcp.watch⟩]
  scenario := courseOfAmfDeed 1 localAnchorsAreNotForHomeRouting.respected ++
    courseOfAmfMessage 2 localAnchorIsDescribed.respected ++
    courseOfAmfMessage 3 changedAnchorIsDescribedTwice.respected ++
    courseOfAmfMessage 4 classifierGivesItsTunnel.respected ++
    courseOfAmfDeed 5 newPrefixComesFromTheLocalSide.respected ++
    courseOfAmfMessage 6 usageIsReportedOverN4.respected ++
    courseOfAmfDeed 7 usageTravelsInPfcp.respected
  together := Or.inr (by decide +kernel)

def proceduresAnchorReportsSubject2 : Subject where
  title := "5G SMF procedures: report of a backhaul or of a service request"
  members := [⟨changedBackhaulIsReported.watch⟩, ⟨backhaulHasItsCategory.watch⟩, ⟨serviceRequestUpdatesTheAnchor.watch⟩, ⟨serviceRequestTellsTheState.watch⟩,
    ⟨serviceRequestIsFollowedAtTheAnchor.watch⟩, ⟨monitoredStateIsReported.watch⟩, ⟨monitoredStateIsNamed.watch⟩, ⟨monitoringMayFollowTheState.watch⟩]
  scenario := courseOfAmfDeed 1 changedBackhaulIsReported.respected ++
    courseOfAmfMessage 2 backhaulHasItsCategory.respected ++
    courseOfAmfDeed 3 serviceRequestUpdatesTheAnchor.respected ++
    courseOfAmfMessage 4 serviceRequestTellsTheState.respected ++
    courseOfAmfDeed 5 serviceRequestIsFollowedAtTheAnchor.respected ++
    courseOfAmfDeed 6 monitoredStateIsReported.respected ++
    courseOfAmfMessage 7 monitoredStateIsNamed.respected ++
    courseOfAmfDeed 8 monitoringMayFollowTheState.respected
  together := Or.inr (by decide +kernel)

def proceduresAnchorReportsSubject3 : Subject where
  title := "5G SMF procedures: other news for the anchor SMF"
  members := [⟨otherNewsReachTheAnchor.watch⟩, ⟨otherNewsAreUsedAtTheAnchor.watch⟩, ⟨anchorResynchronizesOnlyWhenPending.watch⟩]
  scenario := courseOfAmfMessage 1 otherNewsReachTheAnchor.respected ++
    courseOfAmfDeed 2 otherNewsAreUsedAtTheAnchor.respected ++
    courseOfAmfDeed 3 anchorResynchronizesOnlyWhenPending.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
