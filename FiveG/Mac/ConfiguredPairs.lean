import FiveG.Mac.ConfiguredSubjects

/-! Pairs of rules about configured grants that never meet: each is about the grants of one procedure. The other pairs of `Configured.lean` meet in the example of one of the two. -/
namespace FiveG.Mac

theorem sdtGrantSsb_apart_ltmGrantSsb : Apart sdtGrantSsb ltmGrantSsb := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide)⟩
theorem sdtGrantSsb_apart_hoGrantSsb : Apart sdtGrantSsb hoGrantSsb := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide)⟩
theorem ltmGrantSsb_apart_hoGrantSsb : Apart ltmGrantSsb hoGrantSsb := ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide)⟩

def cgTypeOneStored_with_cgTimeReference : Agree cgTypeOneStored cgTimeReference := ⟨cgTimeReference.respected, by decide +kernel⟩
def cgPurposeTypes_with_cgTypesTogether : Agree cgPurposeTypes cgTypesTogether := ⟨cgTypesTogether.respected, by decide +kernel⟩
def cgAvailable_with_cgUnavailableLeftOut : Agree cgAvailable cgUnavailableLeftOut := ⟨cgUnavailableLeftOut.respected, by decide +kernel⟩
def utoIndicated_with_utoBasis : Agree utoIndicated utoBasis := ⟨utoBasis.respected, by decide +kernel⟩
def cgRetxWaits_with_cgRetxMeans : Agree cgRetxWaits cgRetxMeans := ⟨cgRetxWaits.respected, by decide +kernel⟩

end FiveG.Mac
