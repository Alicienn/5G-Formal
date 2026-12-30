import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 6.8: the failure of an SMF of a home routed PDU session, or of one with an I-SMF. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfTellsWhatCanBeRestored.table : List (Line RestoringDeed RestoringCase) := [(.setsPsetr, [.establishingOrUpdating, .peerReselectionSupported], []), (.setsDlset, [.establishingOrUpdating, .otherInstanceCanTakeOver], []), (.setsDlsetTowardsAmf, [.messageToAmf, .otherInstanceCanTakeOver], []), (.tellsAnchorSupport, [.contextUpdateToNewAmf, .hSmfHasPsetr], [])]
/-- When a PDU session is established or updated, each SMF sets PSETR if it can select another peer SMF, and DLSET if another service instance can take over the session. The V-SMF or I-SMF also sets DLSET towards the AMF in this case, and tells a new AMF that the H-SMF or SMF supports PSETR. -/
abbrev smfTellsWhatCanBeRestored : Rule (Conduct RestoringDeed RestoringCase [.setsPsetr, .setsDlset, .setsDlsetTowardsAmf, .tellsAnchorSupport]) where
  sources := [⟨"23.527", "6.8.1"⟩]
  strength := .must
  actors := ["V-SMF", "I-SMF", "H-SMF", "SMF"]
  applies x := x.called smfTellsWhatCanBeRestored.table = true
  demands x := x.done = true
  respected := ⟨.setsPsetr, [.establishingOrUpdating, .peerReselectionSupported], true⟩
  broken := ⟨.setsPsetr, [.establishingOrUpdating, .peerReselectionSupported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTellsWhatCanBeRestored.watch : Watch smfTellsWhatCanBeRestored where read := restoringConducts [.setsPsetr, .setsDlset, .setsDlsetTowardsAmf, .tellsAnchorSupport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def smfClaimsNoMore.table : List (Line RestoringDeed RestoringCase) := [(.setsPsetr, [.establishingOrUpdating, .peerReselectionNotSupported], [.peerReselectionSupported]), (.setsDlset, [.establishingOrUpdating, .noInstanceCanTakeOver], [.otherInstanceCanTakeOver]), (.setsDlsetTowardsAmf, [.messageToAmf, .noInstanceCanTakeOver], [.otherInstanceCanTakeOver]), (.tellsAnchorSupport, [.contextUpdateToNewAmf, .hSmfLacksPsetr], [.hSmfHasPsetr])]
/-- It does not set these when that is not so. -/
abbrev smfClaimsNoMore : Rule (Conduct RestoringDeed RestoringCase [.setsPsetr, .setsDlset, .setsDlsetTowardsAmf, .tellsAnchorSupport]) where
  sources := [⟨"23.527", "6.8.1"⟩]
  strength := .must
  actors := ["V-SMF", "I-SMF", "H-SMF", "SMF"]
  applies x := x.called smfClaimsNoMore.table = true
  demands x := x.done = false
  respected := ⟨.setsPsetr, [.establishingOrUpdating, .peerReselectionNotSupported], false⟩
  broken := ⟨.setsPsetr, [.establishingOrUpdating, .peerReselectionNotSupported], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfClaimsNoMore.watch : Watch smfClaimsNoMore where read := restoringConducts [.setsPsetr, .setsDlset, .setsDlsetTowardsAmf, .tellsAnchorSupport]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def hSmfHandlesAFailedVSmf.table : List (Line RestoringDeed RestoringCase) := [(.findsSessionsOfFailedSmf, [.vSmfFailed], []), (.hSmfKeepsSession, [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset], [.hSmfLacksPsetr, .vSmfLacksDlset]), (.hSmfDeletesSession, [.vSmfFailed, .hSmfHasPsetr, .vSmfLacksDlset], [.vSmfHasDlset]), (.hSmfDeletesSession, [.vSmfFailed, .hSmfLacksPsetr], [.hSmfHasPsetr])]
/-- The H-SMF finds the PDU sessions of a V-SMF that failed. It keeps them if it supports PSETR and the V-SMF DLSET, and deletes them otherwise. For an I-SMF and SMF over N16a, the same holds with the I-SMF as V-SMF and the SMF as H-SMF. -/
abbrev hSmfHandlesAFailedVSmf : Rule (Conduct RestoringDeed RestoringCase [.findsSessionsOfFailedSmf, .hSmfKeepsSession, .hSmfDeletesSession]) where
  sources := [⟨"23.527", "6.8.2"⟩, ⟨"23.527", "6.8.1"⟩]
  strength := .must
  actors := ["H-SMF", "SMF"]
  applies x := x.called hSmfHandlesAFailedVSmf.table = true
  demands x := x.done = true
  respected := ⟨.findsSessionsOfFailedSmf, [.vSmfFailed], true⟩
  broken := ⟨.findsSessionsOfFailedSmf, [.vSmfFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hSmfHandlesAFailedVSmf.watch : Watch hSmfHandlesAFailedVSmf where read := restoringConducts [.findsSessionsOfFailedSmf, .hSmfKeepsSession, .hSmfDeletesSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def hSmfShouldReselect.table : List (Line RestoringDeed RestoringCase) := [(.hSmfReselects, [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset], [.hSmfLacksPsetr, .vSmfLacksDlset])]
/-- For the sessions that it keeps, the H-SMF reselects another V-SMF service instance. For an I-SMF and SMF over N16a, the same holds with the I-SMF as V-SMF and the SMF as H-SMF. -/
abbrev hSmfShouldReselect : Rule (Conduct RestoringDeed RestoringCase [.hSmfReselects]) where
  sources := [⟨"23.527", "6.8.2"⟩, ⟨"23.527", "6.8.1"⟩]
  strength := .should
  actors := ["H-SMF", "SMF"]
  applies x := x.called hSmfShouldReselect.table = true
  demands x := x.done = true
  respected := ⟨.hSmfReselects, [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset], true⟩
  broken := ⟨.hSmfReselects, [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hSmfShouldReselect.watch : Watch hSmfShouldReselect where read := restoringConducts [.hSmfReselects]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfHandlesAFailedVSmf.table : List (Line RestoringDeed RestoringCase) := [(.findsSessionsOfFailedSmf, [.vSmfFailed], []), (.amfKeepsSession, [.vSmfFailed, .vSmfHasDlset], [.vSmfLacksDlset])]
/-- The AMF finds the PDU sessions of a V-SMF that failed, and keeps them if the V-SMF supports DLSET. For an I-SMF and SMF over N16a, the same holds with the I-SMF as V-SMF and the SMF as H-SMF. -/
abbrev amfHandlesAFailedVSmf : Rule (Conduct RestoringDeed RestoringCase [.findsSessionsOfFailedSmf, .amfKeepsSession]) where
  sources := [⟨"23.527", "6.8.2"⟩, ⟨"23.527", "6.8.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.called amfHandlesAFailedVSmf.table = true
  demands x := x.done = true
  respected := ⟨.findsSessionsOfFailedSmf, [.vSmfFailed], true⟩
  broken := ⟨.findsSessionsOfFailedSmf, [.vSmfFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfHandlesAFailedVSmf.watch : Watch amfHandlesAFailedVSmf where read := restoringConducts [.findsSessionsOfFailedSmf, .amfKeepsSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfShouldReselect.table : List (Line RestoringDeed RestoringCase) := [(.amfReselects, [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset], [.hSmfLacksPsetr, .vSmfLacksDlset])]
/-- If the H-SMF also supports PSETR, the AMF reselects another V-SMF service instance. For an I-SMF and SMF over N16a, the same holds with the I-SMF as V-SMF and the SMF as H-SMF. -/
abbrev amfShouldReselect : Rule (Conduct RestoringDeed RestoringCase [.amfReselects]) where
  sources := [⟨"23.527", "6.8.2"⟩, ⟨"23.527", "6.8.1"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.called amfShouldReselect.table = true
  demands x := x.done = true
  respected := ⟨.amfReselects, [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset], true⟩
  broken := ⟨.amfReselects, [.vSmfFailed, .hSmfHasPsetr, .vSmfHasDlset], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfShouldReselect.watch : Watch amfShouldReselect where read := restoringConducts [.amfReselects]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def amfMayEndTheSession.table : List (Line RestoringDeed RestoringCase) := [(.amfReselectsToDelete, [.vSmfFailed, .hSmfLacksPsetr, .vSmfHasDlset], [.hSmfHasPsetr, .vSmfLacksDlset]), (.amfReleasesSession, [.vSmfFailed, .vSmfLacksDlset], [.vSmfHasDlset])]
/-- If the H-SMF does not support PSETR but the V-SMF supports DLSET, the AMF may reselect a V-SMF service instance to have it delete the session. If the V-SMF does not support DLSET, the AMF may release the session locally, tell the UE, or both. For an I-SMF and SMF over N16a, the same holds with the I-SMF as V-SMF and the SMF as H-SMF. -/
abbrev amfMayEndTheSession : Rule (Conduct RestoringDeed RestoringCase [.amfReselectsToDelete, .amfReleasesSession]) where
  sources := [⟨"23.527", "6.8.2"⟩, ⟨"23.527", "6.8.1"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.called amfMayEndTheSession.table = true
  demands x := x.done = true
  respected := ⟨.amfReselectsToDelete, [.vSmfFailed, .hSmfLacksPsetr, .vSmfHasDlset], true⟩
  broken := ⟨.amfReselectsToDelete, [.vSmfFailed, .hSmfLacksPsetr, .vSmfHasDlset], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayEndTheSession.watch : Watch amfMayEndTheSession where read := restoringConducts [.amfReselectsToDelete, .amfReleasesSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def vSmfHandlesAFailedHSmf.table : List (Line RestoringDeed RestoringCase) := [(.findsSessionsOfFailedSmf, [.hSmfFailed], []), (.vSmfKeepsSession, [.hSmfFailed, .vSmfHasPsetr, .hSmfHasDlset], [.vSmfLacksPsetr, .hSmfLacksDlset])]
/-- The V-SMF finds the PDU sessions of an H-SMF that failed, and keeps them if it supports PSETR and the H-SMF DLSET. For an I-SMF and SMF over N16a, the same holds with the I-SMF as V-SMF and the SMF as H-SMF. -/
abbrev vSmfHandlesAFailedHSmf : Rule (Conduct RestoringDeed RestoringCase [.findsSessionsOfFailedSmf, .vSmfKeepsSession]) where
  sources := [⟨"23.527", "6.8.3"⟩, ⟨"23.527", "6.8.1"⟩]
  strength := .must
  actors := ["V-SMF", "I-SMF"]
  applies x := x.called vSmfHandlesAFailedHSmf.table = true
  demands x := x.done = true
  respected := ⟨.findsSessionsOfFailedSmf, [.hSmfFailed], true⟩
  broken := ⟨.findsSessionsOfFailedSmf, [.hSmfFailed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vSmfHandlesAFailedHSmf.watch : Watch vSmfHandlesAFailedHSmf where read := restoringConducts [.findsSessionsOfFailedSmf, .vSmfKeepsSession]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def vSmfMayReselectOrRelease.table : List (Line RestoringDeed RestoringCase) := [(.vSmfReselects, [.hSmfFailed, .vSmfHasPsetr, .hSmfHasDlset], [.vSmfLacksPsetr, .hSmfLacksDlset]), (.vSmfReleasesSession, [.hSmfFailed, .vSmfLacksPsetr], [.vSmfHasPsetr]), (.vSmfReleasesSession, [.hSmfFailed, .vSmfHasPsetr, .hSmfLacksDlset], [.hSmfHasDlset]), (.asksUeToReactivate, [.hSmfFailed, .vSmfLacksPsetr], [.vSmfHasPsetr]), (.asksUeToReactivate, [.hSmfFailed, .vSmfHasPsetr, .hSmfLacksDlset], [.hSmfHasDlset]), (.asksUeToReactivate, [.askedToDelete], [])]
/-- For the sessions that it keeps, the V-SMF may reselect another H-SMF service instance. The others it may release towards the AMF and the UE, and ask the UE to reactivate; it may ask this also when the AMF has it delete a session. For an I-SMF and SMF over N16a, the same holds with the I-SMF as V-SMF and the SMF as H-SMF. -/
abbrev vSmfMayReselectOrRelease : Rule (Conduct RestoringDeed RestoringCase [.vSmfReselects, .vSmfReleasesSession, .asksUeToReactivate]) where
  sources := [⟨"23.527", "6.8.2"⟩, ⟨"23.527", "6.8.3"⟩, ⟨"23.527", "6.8.1"⟩]
  strength := .may
  actors := ["V-SMF", "I-SMF"]
  applies x := x.called vSmfMayReselectOrRelease.table = true
  demands x := x.done = true
  respected := ⟨.vSmfReselects, [.hSmfFailed, .vSmfHasPsetr, .hSmfHasDlset], true⟩
  broken := ⟨.vSmfReselects, [.hSmfFailed, .vSmfHasPsetr, .hSmfHasDlset], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vSmfMayReselectOrRelease.watch : Watch vSmfMayReselectOrRelease where read := restoringConducts [.vSmfReselects, .vSmfReleasesSession, .asksUeToReactivate]

end FiveG.UserPlane
