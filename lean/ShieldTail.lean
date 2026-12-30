import Payload

/-!
Upper tail for a group of 8r payload bits. The union bound works for any
family of at most 2^r groups, without any independence assumptions between them.
-/
namespace Address
open Finset

variable {r b : ℕ}

/-- Weight each one in the group by two, interchanging zero and one in zero_weight. -/
theorem group_tail (G : Finset (Bit r b)) (hG : G.card = 8*r) :
    2^(2*r) * (univ.filter (fun X : Finset (Bit r b) => 7*r ≤ (G ∩ X).card)).card ≤
      Fintype.card (Finset (Bit r b)) := by
  have weight : (∑ X : Finset (Bit r b), 2 ^ (G ∩ X).card) = (3 : ℕ)^G.card * 2^Gᶜ.card := by
    rw [← zero_weight G]
    refine sum_bij' (fun X _ => Xᶜ) (fun X _ => Xᶜ)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun X _ => compl_compl X) (fun X _ => compl_compl X) ?_
    intro X _
    rw [sdiff_eq_inter_compl, compl_compl]
  let bad := univ.filter (fun X : Finset (Bit r b) => 7*r ≤ (G ∩ X).card)
  have bound : 2^(7*r) * bad.card ≤ (3 : ℕ)^G.card * 2^Gᶜ.card := by
    rw [← weight]
    calc
      2^(7*r) * bad.card = ∑ _X ∈ bad, (2 : ℕ)^(7*r) := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ ∑ X ∈ bad, (2 : ℕ) ^ (G ∩ X).card :=
        sum_le_sum fun _ hX => Nat.pow_le_pow_right (by decide) (mem_filter.mp hX).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have rate : (2 : ℕ)^(2*r) * 3^(8*r) ≤ 2^(7*r) * 2^(8*r) := by
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ)^(7*r) from Nat.pow_pos (by decide))
  rw [Fintype.card_finset, ← card_add_card_compl G, pow_add, hG]
  rw [hG] at bound
  calc
    2^(7*r) * (2^(2*r) * bad.card) = 2^(2*r) * (2^(7*r) * bad.card) := by rw [mul_left_comm]
    _ ≤ 2^(2*r) * (3^(8*r) * 2^Gᶜ.card) := Nat.mul_le_mul_left _ bound
    _ = 2^(2*r) * 3^(8*r) * 2^Gᶜ.card := by rw [mul_assoc]
    _ ≤ 2^(7*r) * 2^(8*r) * 2^Gᶜ.card := Nat.mul_le_mul_right _ rate
    _ = _ := by rw [mul_assoc]

/-- At most one quarter of fair inputs trigger any group. -/
theorem shield_tail (r b : ℕ) (hr : 16 ≤ r) (hb : b ≤ 2^r)
    (G : Fin b → Finset (Bit r b)) (hG : ∀ i, (G i).card = 8*r) :
    4 * (univ.filter (fun X : Finset (Bit r b) => ∃ i, 7*r ≤ (G i ∩ X).card)).card ≤
      Fintype.card (Finset (Bit r b)) := by
  let bad (i : Fin b) := univ.filter (fun X : Finset (Bit r b) => 7*r ≤ (G i ∩ X).card)
  have eq : (univ.filter (fun X : Finset (Bit r b) => ∃ i, 7*r ≤ (G i ∩ X).card)) =
      univ.biUnion bad := by ext X; simp [bad]
  have rate : b * 4 ≤ 2^(2*r) := by
    have h : (2 : ℕ)^2 ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul hb h
  have estimate : 2^(2*r) * (univ.biUnion bad).card ≤ b * Fintype.card (Finset (Bit r b)) := by
    calc
      2^(2*r) * (univ.biUnion bad).card ≤ 2^(2*r) * ∑ i, (bad i).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i, 2^(2*r) * (bad i).card := mul_sum _ _ _
      _ ≤ ∑ _i : Fin b, Fintype.card (Finset (Bit r b)) :=
        sum_le_sum fun i _ => group_tail (G i) (hG i)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fin]
  rw [eq]
  by_cases h : b = 0
  · subst b
    simp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ rate).trans estimate

end Address

#print axioms Address.group_tail
#print axioms Address.shield_tail
