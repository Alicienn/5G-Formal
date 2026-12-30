import FiveG.UserPlane.HomeRoutedRestoration

/-! The rules of `HomeRoutedRestoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def homeRoutedRestorationCourse1 : List Event := [
  restoringSays 1 "v-smf" .setsPsetr [.establishingOrUpdating, .peerReselectionSupported] true,
  restoringSays 2 "v-smf" .setsDlset [.establishingOrUpdating, .otherInstanceCanTakeOver] true,
  restoringSays 3 "v-smf" .setsDlsetTowardsAmf [.messageToAmf, .otherInstanceCanTakeOver] true,
  restoringSays 4 "v-smf" .tellsAnchorSupport [.contextUpdateToNewAmf, .hSmfHasPsetr] true,
  restoringSays 5 "v-smf" .setsPsetr [.establishingOrUpdating, .peerReselectionNotSupported] false,
  restoringSays 6 "v-smf" .setsDlset [.establishingOrUpdating, .noInstanceCanTakeOver] false,
  restoringSays 7 "v-smf" .setsDlsetTowardsAmf [.messageToAmf, .noInstanceCanTakeOver] false,
  restoringSays 8 "v-smf" .tellsAnchorSupport [.contextUpdateToNewAmf, .hSmfLacksPsetr] false,
  restoringSays 9 "h-smf" .findsSessionsOfFailedSmf [.vSmfFailed] true,
  restoringSays 10 "h-smf" .hSmfKeepsSession [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset] true,
  restoringSays 11 "h-smf" .hSmfDeletesSession [.vSmfFailed, .hSmfHasPsetr, .vSmfLacksDlset] true,
  restoringSays 12 "h-smf" .hSmfDeletesSession [.vSmfFailed, .hSmfLacksPsetr] true,
  restoringSays 13 "h-smf" .hSmfReselects [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset] true,
  restoringSays 14 "amf" .findsSessionsOfFailedSmf [.vSmfFailed] true,
  restoringSays 15 "amf" .amfKeepsSession [.vSmfFailed, .vSmfHasDlset] true,
  restoringSays 16 "amf" .amfReselects [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset] true,
  restoringSays 17 "amf" .amfReselectsToDelete [.vSmfFailed, .hSmfLacksPsetr, .vSmfHasDlset] true,
  restoringSays 18 "amf" .amfReleasesSession [.vSmfFailed, .vSmfLacksDlset] true,
  restoringSays 19 "v-smf" .findsSessionsOfFailedSmf [.hSmfFailed] true,
  restoringSays 20 "v-smf" .vSmfKeepsSession [.hSmfFailed, .vSmfHasPsetr, .hSmfHasDlset] true,
  restoringSays 21 "v-smf" .vSmfReselects [.hSmfFailed, .vSmfHasPsetr, .hSmfHasDlset] true,
  restoringSays 22 "v-smf" .vSmfReleasesSession [.hSmfFailed, .vSmfLacksPsetr] true,
  restoringSays 23 "v-smf" .vSmfReleasesSession [.hSmfFailed, .vSmfHasPsetr, .hSmfLacksDlset] true,
  restoringSays 24 "v-smf" .asksUeToReactivate [.hSmfFailed, .vSmfLacksPsetr] true,
  restoringSays 25 "v-smf" .asksUeToReactivate [.hSmfFailed, .vSmfHasPsetr, .hSmfLacksDlset] true,
  restoringSays 26 "v-smf" .asksUeToReactivate [.askedToDelete] true
]

def homeRoutedRestorationSubject1 : Subject where
  title := "23.527: failure of a V-SMF or an H-SMF"
  members := [⟨smfTellsWhatCanBeRestored.watch⟩, ⟨smfClaimsNoMore.watch⟩, ⟨hSmfHandlesAFailedVSmf.watch⟩, ⟨hSmfShouldReselect.watch⟩, ⟨amfHandlesAFailedVSmf.watch⟩, ⟨amfShouldReselect.watch⟩, ⟨amfMayEndTheSession.watch⟩, ⟨vSmfHandlesAFailedHSmf.watch⟩, ⟨vSmfMayReselectOrRelease.watch⟩]
  scenario := homeRoutedRestorationCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
