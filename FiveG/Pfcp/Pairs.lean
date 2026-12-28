import FiveG.Pfcp.Seid

/-! Pairs of rules of the PFCP header that no example settles: most never meet, two do and agree. -/
namespace FiveG.Pfcp

/-! ## Node related and session related messages -/

theorem node_not_session {m : Message} (h : m.nodeRelated = true) : ¬ m.sessionRelated = true := by
  simp only [Message.nodeRelated, Message.sessionRelated, Bool.and_eq_true, decide_eq_true_eq] at *; omega
theorem node_not_other {m : Message} (h : m.nodeRelated = true) : ¬ m.nodeRelated = false := by simp [h]

theorem nodeHeaderFields_sessionHeaderFields : Apart nodeHeaderFields sessionHeaderFields := ⟨fun _ h => node_not_session h⟩
theorem nodeHeaderFields_sessionTypeAndLengthOctets : Apart nodeHeaderFields sessionTypeAndLengthOctets := ⟨fun _ h => node_not_session h⟩
theorem nodeHeaderFields_sessionHeaderSFlag : Apart nodeHeaderFields sessionHeaderSFlag := ⟨fun _ h => node_not_session h⟩
theorem nodeHeaderFields_sessionSpareSentAsZero : Apart nodeHeaderFields sessionSpareSentAsZero := ⟨fun _ h => node_not_session h⟩
theorem nodeHeaderFields_sFlagUnlessNodeRelated : Apart nodeHeaderFields sFlagUnlessNodeRelated := ⟨fun _ h => node_not_other h⟩
theorem nodeHeaderFields_sequenceNumberOctets : Apart nodeHeaderFields sequenceNumberOctets := ⟨fun _ h => node_not_other h⟩
theorem nodeHeaderFlags_sessionHeaderFields : Apart nodeHeaderFlags sessionHeaderFields := ⟨fun _ h => node_not_session h⟩
theorem nodeHeaderFlags_sessionTypeAndLengthOctets : Apart nodeHeaderFlags sessionTypeAndLengthOctets := ⟨fun _ h => node_not_session h⟩
theorem nodeHeaderFlags_sessionHeaderSFlag : Apart nodeHeaderFlags sessionHeaderSFlag := ⟨fun _ h => node_not_session h⟩
theorem nodeHeaderFlags_sessionSpareSentAsZero : Apart nodeHeaderFlags sessionSpareSentAsZero := ⟨fun _ h => node_not_session h⟩
theorem nodeHeaderFlags_sFlagUnlessNodeRelated : Apart nodeHeaderFlags sFlagUnlessNodeRelated := ⟨fun _ h => node_not_other h⟩
theorem nodeHeaderFlags_sequenceNumberOctets : Apart nodeHeaderFlags sequenceNumberOctets := ⟨fun _ h => node_not_other h⟩
theorem nodeSpareSentAsZero_sessionHeaderFields : Apart nodeSpareSentAsZero sessionHeaderFields := ⟨fun _ h => node_not_session h⟩
theorem nodeSpareSentAsZero_sessionTypeAndLengthOctets : Apart nodeSpareSentAsZero sessionTypeAndLengthOctets := ⟨fun _ h => node_not_session h⟩
theorem nodeSpareSentAsZero_sessionHeaderSFlag : Apart nodeSpareSentAsZero sessionHeaderSFlag := ⟨fun _ h => node_not_session h⟩
theorem nodeSpareSentAsZero_sessionSpareSentAsZero : Apart nodeSpareSentAsZero sessionSpareSentAsZero := ⟨fun _ h => node_not_session h⟩
theorem nodeSpareSentAsZero_sFlagUnlessNodeRelated : Apart nodeSpareSentAsZero sFlagUnlessNodeRelated := ⟨fun _ h => node_not_other h⟩
theorem nodeSpareSentAsZero_sequenceNumberOctets : Apart nodeSpareSentAsZero sequenceNumberOctets := ⟨fun _ h => node_not_other h⟩

/-! ## What a receiver ignores -/

theorem octet_of_bits {x y : Nat} (hx : x < 256) (hy : y < 256) (h : ∀ j, j < 8 → x / 2 ^ j % 2 = y / 2 ^ j % 2) : x = y := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [Nat.reducePow] at *; omega

/-- Two messages cannot differ only in some bits, and only in other ones. -/
theorem differ_apart {a b : Message} {xs ys : List (Nat × Nat)} (no : ∀ z ∈ xs, z ∉ ys)
    (hx : differOnlyIn a b xs = true) : ¬ differOnlyIn a b ys = true := by
  intro hy
  simp only [differOnlyIn, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, bne_iff_ne] at hx hy
  obtain ⟨⟨ne, len⟩, hx⟩ := hx
  apply ne
  apply List.ext_getElem len
  intro i hi hi'
  apply UInt8.toNat_inj.mp
  apply octet_of_bits (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  intro j hj
  have same : a.bit (i + 1) (j + 1) = b.bit (i + 1) (j + 1) := by
    rcases hx i hi j hj with h | h
    · rcases hy.2 i hi j hj with k | k
      · exact absurd k (no _ h)
      · exact k
    · exact h
  simp only [Message.bit, Message.octet, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.getD_some] at same
  have r (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases r (a.octets[i].toNat / 2 ^ j) with h | h <;> rcases r (b.octets[i].toNat / 2 ^ j) with k | k <;> simp_all

theorem nodeSpareIgnored_sessionSpareIgnored : Apart nodeSpareIgnored sessionSpareIgnored := ⟨fun _ h k => node_not_session h.1 k.1⟩
theorem nodeSpareIgnored_versionNotSupported : Apart nodeSpareIgnored versionNotSupportedNumberIgnored := ⟨fun _ h k => differ_apart (by decide) h.2.2 k.2⟩
theorem spareBitsIgnored_versionNotSupported : Apart spareBitsIgnored versionNotSupportedNumberIgnored := ⟨fun _ h k => differ_apart (by decide) h k.2⟩
theorem sessionSpareIgnored_versionNotSupported : Apart sessionSpareIgnored versionNotSupportedNumberIgnored := ⟨fun _ h k => differ_apart (by decide) h.2.2 k.2⟩
/-- A session message with only the spare bits of octet 1 set. -/
def spareIgnored_agree : Agree sessionSpareIgnored spareBitsIgnored where
  situation := ⟨aDeletion, compose 0x39 54 (some [0, 0, 0, 0, 0, 0, 0, 9]) [0, 0, 2] 0, [0x21, 55], [0x21, 55]⟩
  ok := by decide

/-! ## The value of the SEID -/

theorem seidProvidedByPeer_notAvailable : Apart seidProvidedByPeer seidZeroWhenNotAvailable := ⟨fun _ h k => h.2 k.2⟩
theorem seidProvidedByPeer_establishment : Apart seidProvidedByPeer seidZeroInEstablishment := ⟨fun _ h k => h.2 k.2.2⟩
theorem seidProvidedByPeer_anotherSmf : Apart seidProvidedByPeer seidZeroTowardsAnotherSmf := ⟨fun _ h k => h.2 k.2.2.2⟩
theorem establishment_anotherSmf : Apart seidZeroInEstablishment seidZeroTowardsAnotherSmf :=
  ⟨fun _ h k => absurd (h.1.symm.trans k.1) (by decide)⟩

/-! ## Answers to requests that cannot be served -/

/-- A session that the node does not know, and a protocol error besides: looked up, not found. -/
def unknownAndFaulty : Answering := ⟨aDeletion, [], some 69, false, true, some (deleted 0 65)⟩
def unknownSession_lookUp : Agree unknownSessionAnswer protocolErrorLookUp := ⟨unknownAndFaulty, by decide⟩
def unknownSession_rejected : Agree unknownSessionAnswer protocolErrorRejected := ⟨unknownAndFaulty, by decide⟩
theorem option_not_both {a : Answering} (h : a.optionNoLookUp = false) : ¬ a.optionNoLookUp = true := by simp [h]
theorem unknownSession_noLookUp : Apart unknownSessionAnswer protocolErrorNoLookUp := ⟨fun _ h k => option_not_both (h.2 k.1) k.2.2⟩
theorem unknownSession_noLookUpCause : Apart unknownSessionAnswer noLookUpCause := ⟨fun _ h k => option_not_both (h.2 k.1) k.2.2.1⟩
theorem lookUp_noLookUp : Apart protocolErrorLookUp protocolErrorNoLookUp := ⟨fun _ h k => option_not_both h.2.2 k.2.2⟩
theorem lookUp_noLookUpCause : Apart protocolErrorLookUp noLookUpCause := ⟨fun _ h k => option_not_both h.2.2 k.2.2.1⟩

end FiveG.Pfcp
