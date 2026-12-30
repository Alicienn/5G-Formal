import FiveG.UserPlane.DataLink

/-! The rules of `DataLink.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def dataLinkCourse1 : List Event := [
  annexSays 1 "ng-ran-node" .usesDataLinkProtocol [.meetsUpperLayer] true,
  annexSays 2 "ng-ran-node" .usesDataLinkProtocol [.failsUpperLayer] false
]

def dataLinkSubject1 : Subject where
  title := "38.414: data link layer"
  members := [⟨anyDataLinkMayBeUsed.watch⟩, ⟨dataLinkFitsTheUpperLayer.watch⟩]
  scenario := dataLinkCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
