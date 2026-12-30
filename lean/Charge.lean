import Model

/-! Counting bounds shared by the order comparisons. -/
namespace Address
open Finset
variable {r b : ℕ}

theorem hits_mono (f : Row r b) {U V : Finset (Bit r b)} (h : U ⊆ V) :
    hits f U ≤ hits f V := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hi).2⟩

theorem hits_card (f : Row r b) (U : Finset (Bit r b)) : hits f U ≤ U.card := by
  let I := univ.filter fun i => (i, f i) ∈ U
  let g := fun i => (i, f i)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  have he : I.image g ⊆ U := image_subset_iff.mpr fun _ h => (mem_filter.mp h).2
  exact (card_image_of_injective I hg).symm.trans_le (card_le_card he)

theorem hits_union (f : Row r b) (U V : Finset (Bit r b)) :
    hits f (U ∪ V) ≤ hits f U + hits f V := by
  unfold hits
  rw [show (univ.filter fun i => (i, f i) ∈ U ∪ V) =
      (univ.filter fun i => (i, f i) ∈ U) ∪ (univ.filter fun i => (i, f i) ∈ V) by
        ext; simp]
  exact card_union_le _ _

/-- Charge at least N/D on a quarter of the selector patterns and
at least half of the payloads for each of those patterns. -/
theorem charge {α β : Type} [Fintype α] [Fintype β]
    (C : α → β → ℕ) (S : Finset α) (P : α → Finset β) (N D : ℕ)
    (hs : Fintype.card α ≤ 4 * S.card)
    (hp : ∀ a ∈ S, Fintype.card β ≤ 2 * (P a).card)
    (h : ∀ a ∈ S, ∀ x ∈ P a, N ≤ D * C a x) :
    N * (Fintype.card α * Fintype.card β) ≤ 8 * D * (∑ a, ∑ x, C a x) := by
  have each (a) (ha : a ∈ S) :
      N * Fintype.card β ≤ 2 * D * ∑ x, C a x := by
    calc
      _ ≤ N * (2 * (P a).card) := Nat.mul_le_mul_left _ (hp a ha)
      _ = 2 * ∑ _x ∈ P a, N := by simp; ring
      _ ≤ 2 * ∑ x ∈ P a, D * C a x := Nat.mul_le_mul_left _ (sum_le_sum (h a ha))
      _ ≤ 2 * ∑ x, D * C a x := Nat.mul_le_mul_left _
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [← mul_sum, mul_assoc]
  calc
    _ ≤ N * (4 * S.card * Fintype.card β) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
    _ = 4 * ∑ _a ∈ S, N * Fintype.card β := by simp; ring
    _ ≤ 4 * ∑ a ∈ S, 2 * D * ∑ x, C a x := Nat.mul_le_mul_left _ (sum_le_sum each)
    _ ≤ 4 * ∑ a, 2 * D * ∑ x, C a x := Nat.mul_le_mul_left _
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [← mul_sum]; ring

end Address

#print axioms Address.hits_mono
#print axioms Address.hits_card
#print axioms Address.hits_union
#print axioms Address.charge
