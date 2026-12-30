import Paid

/-! Counting the charged positions of a prefix when an order may skip.
Split the positions into groups. Within each group charging is mandatory
until r positions have been accounted for, including the free set. -/

namespace Address
open Finset

private theorem split_card {r b : ℕ} (G : Fin b → Finset (Bit r b))
    (disj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (cover : ∀ x, ∃ i, x ∈ G i) (A : Finset (Bit r b)) :
    A.card = ∑ i, (G i ∩ A).card := by
  let H := fun i => G i ∩ A
  have hu : univ.biUnion H = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hi).2
    · intro hx
      obtain ⟨i, hi⟩ := cover x
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨hi, hx⟩⟩
  have hd : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint H := by
    intro i _ j _ hij
    exact (disj i j hij).mono inter_subset_left inter_subset_left
  exact (congrArg Finset.card hu.symm).trans (card_biUnion hd)

/-- At least one eighth of the prefix is paid or belongs to E. The count
holds for any E, including the exceptional positions allowed by the menu. -/
theorem early {r b : ℕ} (G : Fin b → Finset (Bit r b))
    (sz : ∀ i, (G i).card = 8*r)
    (disj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (cover : ∀ x, ∃ i, x ∈ G i)
    (o : ℕ → Bit r b) (t : ℕ) (inj : Set.InjOn o ↑(range t))
    (E : Finset (Bit r b)) (_hE : 2 * E.card ≤ r) (paid : Finset ℕ)
    (full : ∀ k < t, o k ∉ E → ∀ i, o k ∈ G i →
      (G i ∩ (front o k ∪ E)).card < r → k ∈ paid) :
    t ≤ 8 * (E.card + paid.card) := by
  let R := E ∪ paid.image o
  have each (i : Fin b) : (G i ∩ front o t).card ≤ 8 * (G i ∩ R).card := by
    by_cases h : r ≤ (G i ∩ R).card
    · exact ((card_le_card inter_subset_left).trans_eq (sz i)).trans
        (Nat.mul_le_mul_left 8 h)
    -- If the group charged fewer than r positions in all, its first
    -- unaccounted position would necessarily have been charged.
    have all (k : ℕ) (hk : k < t) (hi : o k ∈ G i) : o k ∈ R := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        by_cases he : o k ∈ E
        · exact mem_union_left _ he
        refine mem_union_right _ (mem_image.mpr ⟨k, full k hk he i hi ?_, rfl⟩)
        refine lt_of_le_of_lt (card_le_card ?_) (Nat.lt_of_not_ge h)
        intro x hx
        obtain ⟨hxi, hv⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨hxi, ?_⟩
        rcases mem_union.mp hv with hf | hE
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
          exact ih j (mem_range.mp hj) ((mem_range.mp hj).trans hk) hxi
        · exact mem_union_left _ hE
    have hs : G i ∩ front o t ⊆ G i ∩ R := by
      intro x hx
      obtain ⟨hi, hf⟩ := mem_inter.mp hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hf
      exact mem_inter.mpr ⟨hi, all k (mem_range.mp hk) hi⟩
    have count := card_le_card hs
    omega
  calc
    t = (front o t).card := by rw [front, card_image_of_injOn inj, card_range]
    _ = ∑ i, (G i ∩ front o t).card := split_card G disj cover _
    _ ≤ ∑ i, 8 * (G i ∩ R).card := sum_le_sum (fun i _ => each i)
    _ = 8 * R.card := by rw [← mul_sum, ← split_card G disj cover R]
    _ ≤ 8 * (E.card + paid.card) := Nat.mul_le_mul_left _
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

end Address

#print axioms Address.early
