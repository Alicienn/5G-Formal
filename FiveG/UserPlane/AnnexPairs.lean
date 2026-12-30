import FiveG.UserPlane.DataLink

/-! Pairs of rules of 29.244 that are about the same deeds: they never concern the same act. -/
namespace FiveG.UserPlane

theorem anyDataLinkMayBeUsed_dataLinkFitsTheUpperLayer : Apart anyDataLinkMayBeUsed dataLinkFitsTheUpperLayer := ⟨fun x ha hb => Conduct.apart (a := anyDataLinkMayBeUsed.table) (b := dataLinkFitsTheUpperLayer.table) (by decide +kernel) x ha hb⟩

end FiveG.UserPlane
