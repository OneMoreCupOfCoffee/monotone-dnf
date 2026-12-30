import Expansion
import Pivotal
import Mathlib.Data.Nat.Choose.Bounds

/-!
A guard accepts when at least `2*r` selector bits and at least `7*r` payload
bits within one group are one. It uses the same two input cubes as the core.
-/

namespace Address
open Finset

/-- A positive DNF for the guarded function with explicit size and width. -/
theorem guard_expansion {r b : ℕ} (hr : 16 ≤ r) (hb : b ≤ 2^r)
    (F : Design r b) (G : Fin b → Finset (Bit r b)) (sz : ∀ i, (G i).card = 8*r) :
    ∃ T : Finset (Addr r × Finset (Bit r b)), T.card ≤ 2^(14*r) ∧
      (∀ t ∈ T, t.1.card + t.2.card ≤ 9*r) ∧
      ∀ S X, guarded F G S X ↔ ∃ t ∈ T, t.1 ⊆ S ∧ t.2 ⊆ X := by
  obtain ⟨T, nT, wT, core⟩ := expansion F
  let U := fun i : Fin b =>
    (univ : Addr r).powersetCard (2*r) ×ˢ (G i).powersetCard (7*r)
  let H := univ.biUnion U
  have bound (i) (_ : i ∈ univ) : (U i).card ≤ 2^(12*r) := by
    unfold U
    rw [card_product, card_powersetCard, card_powersetCard, card_univ,
        Fintype.card_fin, sz, show 12*r = 4*r + 8*r by omega, pow_add]
    exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
  have nH : H.card ≤ 2^(13*r) := by
    refine (card_biUnion_le_card_mul univ U _ bound).trans ?_
    rw [card_univ, Fintype.card_fin, show 13*r = r + 12*r by omega, pow_add]
    exact Nat.mul_le_mul_right _ hb
  refine ⟨T ∪ H, ?_, ?_, ?_⟩
  · have ht : T.card ≤ 2^(13*r) :=
      nT.trans (Nat.pow_le_pow_right (by decide) (by omega))
    refine (card_union_le _ _).trans ((Nat.add_le_add ht nH).trans ?_)
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro t ht
    rcases mem_union.mp ht with h | h
    · exact (wT t h).trans (by omega)
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      obtain ⟨ha, hx⟩ := mem_product.mp hi
      rw [mem_powersetCard_univ.mp ha, (mem_powersetCard.mp hx).2]
      omega
  · intro S X
    constructor
    · rintro (h | ⟨hs, i, hx⟩)
      · obtain ⟨t, ht, ha, hp⟩ := (core S X).mp h
        exact ⟨t, mem_union_left _ ht, ha, hp⟩
      · obtain ⟨a, ha, na⟩ := exists_subset_card_eq hs
        obtain ⟨Y, hY, nY⟩ := exists_subset_card_eq hx
        have hyG : Y ⊆ G i := hY.trans inter_subset_left
        have hyX : Y ⊆ X := hY.trans inter_subset_right
        refine ⟨(a, Y), mem_union_right _ ?_, ha, hyX⟩
        refine mem_biUnion.mpr ⟨i, mem_univ _, mem_product.mpr ?_⟩
        exact ⟨mem_powersetCard_univ.mpr na, mem_powersetCard.mpr ⟨hyG, nY⟩⟩
    · rintro ⟨t, ht, ha, hx⟩
      rcases mem_union.mp ht with h | h
      · exact Or.inl ((core S X).mpr ⟨t, h, ha, hx⟩)
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
        obtain ⟨hs, hG⟩ := mem_product.mp hi
        obtain ⟨hy, ny⟩ := mem_powersetCard.mp hG
        refine Or.inr ⟨?_, i, ?_⟩
        · exact (mem_powersetCard_univ.mp hs).symm.le.trans (card_le_card ha)
        · exact ny.symm.le.trans (card_le_card (subset_inter hy hx))

/-- Adding guards preserves acceptance of the all-one input and rejection
of the all-zero input. -/
theorem guarded_nonconstant {r b : ℕ} (hr : 16 ≤ r) (F : Design r b)
    (G : Fin b → Finset (Bit r b)) : guarded F G univ univ ∧ ¬ guarded F G ∅ ∅ := by
  obtain ⟨pos, neg⟩ := nonconstant hr F
  refine ⟨Or.inl pos, ?_⟩
  rintro (h | ⟨h, _⟩)
  · exact neg h
  · rw [card_empty] at h
    omega

end Address

#print axioms Address.guard_expansion
#print axioms Address.guarded_nonconstant
