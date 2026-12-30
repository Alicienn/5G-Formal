import FiveG.UserPlane.N4Values

/-! Pairs of rules of 23.502 that are about the same deeds or the same writings: they never concern the same one, or they can both be followed there. -/
namespace FiveG.UserPlane

def newSessionIdIsGiven_sliceIsInTheRequest : Agree newSessionIdIsGiven sliceIsInTheRequest := ⟨⟨.establishmentRequest, [.sessionNeeded, .establishingN4Session, .upfSupportsExposure], [(.n4SessionIdsInUse, [5013])], [(.n4SessionId, [11]), (.dnn, [27]), (.snssai, [29])], true⟩, by decide +kernel⟩

end FiveG.UserPlane
