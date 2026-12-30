import FiveG.Pfcp.ElementSubjects

/-! Pairs of rules about the elements of 29.244 clause 8 that no example settles: a vendor-specific element has no figure in 8.2, nor a row in Table 8.1.2-1. -/
namespace FiveG.Pfcp

/-- Every figure of 8.2 is of a type that 3GPP allocates. -/
theorem layoutsAreOf3gppTypes : ∀ l ∈ ieLayouts, l.type < 32768 := by decide +kernel
theorem layoutOf_small (t : Nat) (f : String) (h : (layoutOf t f).isSome = true) : t < 32768 := by
  unfold layoutOf at h
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
  have hm := List.mem_of_find?_eq_some hl
  have he := List.find?_some hl
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact he.1 ▸ layoutsAreOf3gppTypes l hm
theorem read_small (x : IeSeen) (h : x.read.isSome = true) : x.type < 32768 := by
  unfold IeSeen.read at h
  cases hl : layoutOf x.type x.figure with
  | none => simp [hl] at h
  | some l => exact layoutOf_small x.type x.figure (by simp [hl])

theorem length_vendor : Apart lengthFollowsTheTypeTable vendorElementsNameTheirVendor := ⟨fun x h k => by dsimp only at h k; omega⟩
theorem vendor_figure : Apart vendorElementsNameTheirVendor elementsFollowTheirFigure := ⟨fun x h k => by dsimp only at h k; have := layoutOf_small _ _ k.1; omega⟩
theorem vendor_spare : Apart vendorElementsNameTheirVendor spareBitsOfElementsAreZero := ⟨fun x h k => by dsimp only at h k; have := read_small x k; omega⟩

end FiveG.Pfcp
