import FiveG.Amf.ProceduresNotices

/-! The notification of the N1 message with which a UE and an LMF set up their user plane connection for location services (29.518 5.2.2.3.5.8), beside the rules of `ProceduresNotices.lean` on the same clause: who is notified, and what the AMF does when the LMF tells the state of the connection. -/
namespace FiveG.Amf
open FiveG.Sbi
open FiveG.CommonData

/-- What this notification has. -/
def uppCmNoticeContents : List ProcedureContent := [
  ⟨"N1MessageNotify", 0, [["the notification passes on a UPP-CM message"]], [], [], ["n1MessageContainer", "n1MessageContent"], []⟩,
  ⟨"N1MessageNotify", 0, [["the notification passes on a UPP-CM message"]], [], [], ["n1MessageContainer", "n1MessageClass"], ["UPP-CM"]⟩]
/-- The notification with which the AMF passes on the UPP-CM message that it received from the UE has this message, with its class. -/
abbrev uppCmNoticeHasItsMessage : Rule (AmfSent "upp cm notice has its message") where
  sources := [⟨"29.518", "5.2.2.3.5.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.byAmf && !(x.contents uppCmNoticeContents).isEmpty
  demands x := (x.contents uppCmNoticeContents).all x.contains
  respected := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1},\"n1MessageClass\":\"UPP-CM\"}}", told := [("the notification passes on a UPP-CM message", true)] }
  broken := { sent := procedureAsk "N1MessageNotify" "{\"n1MessageContainer\":{\"n1MessageContent\":{\"x\":1},\"n1MessageClass\":\"LPP\"}}", told := [("the notification passes on a UPP-CM message", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uppCmNoticeHasItsMessage.watch : Watch uppCmNoticeHasItsMessage where read := amfMessages "upp cm notice has its message"

/-- What 5.2.2.3.5.1 asks of every N1MessageNotify applies to this one too. -/
abbrev uppCmNoticeFollowsTheGeneralClause : Rule (AmfDeed "upp cm notice follows the general clause") where
  sources := [⟨"29.518", "5.2.2.3.5.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.deed == "applies 5.2.2.3.5.1 to the notification of a UPP-CM message"
  demands x := x.done
  respected := { nfType := "AMF", deed := "applies 5.2.2.3.5.1 to the notification of a UPP-CM message", done := true }
  broken := { nfType := "AMF", deed := "applies 5.2.2.3.5.1 to the notification of a UPP-CM message", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uppCmNoticeFollowsTheGeneralClause.watch : Watch uppCmNoticeFollowsTheGeneralClause where read := amfDeeds "upp cm notice follows the general clause"

/-- What the other notification of the LMF asks, or none. -/
def userPlaneContextMisplaced : List CommonDuty := [
  ⟨"creates the LCS user plane context in the UE context", [["the LMF notified that the LCS user plane connection is released"]]⟩,
  ⟨"releases the LCS user plane context of this LMF from the UE context", [["the LMF notified that the LCS user plane connection is established"]]⟩]
/-- The AMF does not take one notification of the LMF for the other: a released connection makes it create no context, and an established one makes it release none. -/
abbrev userPlaneNoticesAreNotConfused : Rule (AmfDeed "user plane notices are not confused") where
  sources := [⟨"29.518", "5.2.2.3.5.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.isAmf && x.isDue userPlaneContextMisplaced
  demands x := x.done == false
  respected := { nfType := "AMF", deed := "releases the LCS user plane context of this LMF from the UE context", told := [("the LMF notified that the LCS user plane connection is established", true)], done := false }
  broken := { nfType := "AMF", deed := "releases the LCS user plane context of this LMF from the UE context", told := [("the LMF notified that the LCS user plane connection is established", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userPlaneNoticesAreNotConfused.watch : Watch userPlaneNoticesAreNotConfused where read := amfDeeds "user plane notices are not confused"

def userPlaneNoticeSubject : Subject where
  title := "5G AMF notifications: the user plane connection of a UE with an LMF"
  members := [⟨uppCmNoticeHasItsMessage.watch⟩, ⟨uppCmNoticeFollowsTheGeneralClause.watch⟩, ⟨userPlaneNoticesAreNotConfused.watch⟩]
  scenario := courseOfAmfMessage 1 uppCmNoticeHasItsMessage.respected ++ courseOfAmfDeed 2 uppCmNoticeFollowsTheGeneralClause.respected ++ courseOfAmfDeed 3 userPlaneNoticesAreNotConfused.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
