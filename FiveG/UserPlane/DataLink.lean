import FiveG.UserPlane.AnnexEvents

/-! The rules of 38.414 4: the data link layer under NG-U. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def anyDataLinkMayBeUsed.table : List (Line AnnexDeed AnnexCase) := [(.usesDataLinkProtocol, [.meetsUpperLayer], [])]
/-- Any data link protocol that fulfils the requirements towards the upper layer may be used. -/
abbrev anyDataLinkMayBeUsed : Rule (Conduct AnnexDeed AnnexCase [.usesDataLinkProtocol]) where
  sources := [⟨"38.414", "4"⟩]
  strength := .may
  actors := ["NG-RAN node", "UPF"]
  applies x := x.called anyDataLinkMayBeUsed.table = true
  demands x := x.done = true
  respected := ⟨.usesDataLinkProtocol, [.meetsUpperLayer], true⟩
  broken := ⟨.usesDataLinkProtocol, [.meetsUpperLayer], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anyDataLinkMayBeUsed.watch : Watch anyDataLinkMayBeUsed where read := annexConducts [.usesDataLinkProtocol]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def dataLinkFitsTheUpperLayer.table : List (Line AnnexDeed AnnexCase) := [(.usesDataLinkProtocol, [.failsUpperLayer], [.meetsUpperLayer])]
/-- One that does not fulfil them is not used. -/
abbrev dataLinkFitsTheUpperLayer : Rule (Conduct AnnexDeed AnnexCase [.usesDataLinkProtocol]) where
  sources := [⟨"38.414", "4"⟩]
  strength := .must
  actors := ["NG-RAN node", "UPF"]
  applies x := x.called dataLinkFitsTheUpperLayer.table = true
  demands x := x.done = false
  respected := ⟨.usesDataLinkProtocol, [.failsUpperLayer], false⟩
  broken := ⟨.usesDataLinkProtocol, [.failsUpperLayer], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataLinkFitsTheUpperLayer.watch : Watch dataLinkFitsTheUpperLayer where read := annexConducts [.usesDataLinkProtocol]

end FiveG.UserPlane
