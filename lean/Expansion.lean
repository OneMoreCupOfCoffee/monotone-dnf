import Model

/-!
A positive term is a pair of sets. All named selector and payload bits must be
one. Taking the image of the pairs (address, index subset) counts terms without
introducing any new variables.
-/

namespace Address
open Finset

/-- Expand every threshold into its subsets of exactly `2*r` successful entries. -/
theorem expansion {r b : ℕ} (F : Design r b) :
    ∃ T : Finset (Addr r × Finset (Bit r b)), T.card ≤ 2^(12*r) ∧
      (∀ t ∈ T, t.1.card + t.2.card ≤ 6*r) ∧
      ∀ S X, accepts F S X ↔ ∃ t ∈ T, t.1 ⊆ S ∧ t.2 ⊆ X := by
  let P := univ.filter fun p : Addr r × Finset (Idx r) =>
    2*r ≤ p.1.card ∧ p.2.card = 2*r
  let term := fun p : Addr r × Finset (Idx r) =>
    (p.1, p.2.image fun i => (i, F p.1 i))
  refine ⟨P.image term, ?_, ?_, ?_⟩
  · refine card_image_le.trans ((card_le_univ P).trans_eq ?_)
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, Fintype.card_fin,
        Fintype.card_fin, ← pow_add, show 4*r + 8*r = 12*r by omega]
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    have hs := card_le_univ p.1
    rw [Fintype.card_fin] at hs
    have hi : (term p).2.card ≤ p.2.card := card_image_le
    have he : p.2.card = 2*r := (mem_filter.mp hp).2.2
    exact (Nat.add_le_add hs hi).trans (by omega)
  · intro S X
    constructor
    · rintro ⟨a, ha, hS, hX⟩
      obtain ⟨J, hj, hjc⟩ := exists_subset_card_eq hX
      refine ⟨term (a, J), mem_image.mpr ⟨(a, J), ?_, rfl⟩, hS, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, ha, hjc⟩
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp (hj hi)).2
    · rintro ⟨t, ht, hS, hX⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      obtain ⟨ha, he⟩ := (mem_filter.mp hp).2
      refine ⟨p.1, ha, hS, ?_⟩
      rw [← he]
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ i, hX (mem_image_of_mem _ hi)⟩

/-- The all-one input is accepted and the all-zero input is rejected. -/
theorem nonconstant {r b : ℕ} (hr : 16 ≤ r) (F : Design r b) :
    accepts F univ univ ∧ ¬ accepts F ∅ ∅ := by
  constructor
  · refine ⟨univ, ?_, Subset.rfl, ?_⟩
    · rw [card_univ, Fintype.card_fin]
      omega
    · simp only [hits, mem_univ, filter_true, card_univ, Fintype.card_fin]
      omega
  · rintro ⟨a, ha, hS, _⟩
    have hz := card_le_card hS
    rw [card_empty] at hz
    omega

end Address

#print axioms Address.expansion
#print axioms Address.nonconstant
