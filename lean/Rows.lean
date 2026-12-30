import Common
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators

/-! A single randomly drawn row chooses one uniformly random entry per block.
We count rows directly. In particular no regularity of a fixed prefix across
the blocks is assumed. -/

namespace Address
open Finset

/-- Integer form of AM-GM, applied to the weights of the blocks. -/
private theorem integer_amgm {ι : Type*} [Fintype ι] (z : ι → ℕ) (b : ℕ)
    (hn : 0 < Fintype.card ι) (hs : ∑ i, z i ≤ b * Fintype.card ι) :
    ∏ i, z i ≤ b ^ Fintype.card ι := by
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean univ (fun _ : ι => (1 : ℝ)) (fun i => (z i : ℝ))
    (fun _ _ => zero_le_one) (by simpa using hp) (fun _ _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hb : (∑ i, (z i : ℝ)) / (Fintype.card ι : ℝ) ≤ (b : ℝ) :=
    (div_le_iff₀ hp).mpr (by exact_mod_cast hs)
  have hprod : 0 ≤ ∏ i, (z i : ℝ) := prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) (h.trans hb) (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow hprod hn.ne'] at hpow
  exact_mod_cast hpow

/-- Weight each position of the prefix by 2^16, all other positions by one.
The product over a row then records its number of hits. -/
private theorem moment (r b : ℕ) (hr : 16 ≤ r) (Q : Finset (Bit r b))
    (hQ : 65536 * Q.card ≤ 8*r*b) :
    (∑ f : Row r b, 65536 ^ hits f Q) ≤ 2^(8*r) * Fintype.card (Row r b) := by
  let w (x : Bit r b) : ℕ := if x ∈ Q then 65536 else 1
  have total : ∑ x, w x = 8*r*b + 65535 * Q.card := by
    calc
      ∑ x, w x = ∑ x : Bit r b, (1 + 65535 * (if x ∈ Q then 1 else 0)) := by
        refine sum_congr rfl (fun x _ => ?_)
        unfold w
        split <;> rfl
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_ite (subset_univ Q)]
        simp [Bit, Idx, Col, Fintype.card_prod]
  let z (i : Idx r) := ∑ j : Col b, w (i,j)
  have bound : ∑ i, z i ≤ (2 * b) * Fintype.card (Idx r) := by
    change (∑ i, ∑ j, w (i,j)) ≤ _
    rw [← Fintype.sum_prod_type w, total]
    have hc : Fintype.card (Idx r) = 8*r := Fintype.card_fin _
    rw [hc, show 2*b*(8*r) = 2*(8*r*b) by ring]
    omega
  calc
    (∑ f : Row r b, 65536 ^ hits f Q) = ∑ f : Row r b, ∏ i, w (i, f i) := by
      refine sum_congr rfl (fun f _ => ?_)
      unfold hits
      rw [← prod_const, prod_filter]
    _ = ∏ i, z i := (Fintype.prod_sum (fun (i : Idx r) (j : Col b) => w (i,j))).symm
    _ ≤ (2 * b) ^ Fintype.card (Idx r) :=
      integer_amgm z _ (by rw [Fintype.card_fin]; omega) bound
    _ = _ := by
      simp only [Row, Idx, Col, mul_pow, Fintype.card_fun, Fintype.card_fin]

/-- Fix a prefix occupying at most a 2^(-16) fraction of the payload.
At most a 2^(-8r) fraction of rows meet this prefix in at least r positions. -/
theorem row_tail (r b : ℕ) (hr : 16 ≤ r) (_hb : 1 ≤ b) (Q : Finset (Bit r b))
    (hQ : 65536 * Q.card ≤ 8*r*b) :
    2^(8*r) * (univ.filter (fun f : Row r b => r ≤ hits f Q)).card ≤ Fintype.card (Row r b) := by
  let S := univ.filter (fun f : Row r b => r ≤ hits f Q)
  have eq : 2^(8*r) * 2^(8*r) = (65536 : ℕ)^r := by
    rw [← pow_add, show 8*r + 8*r = 16*r by omega, pow_mul]
    rfl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(8*r) by positivity)
  calc
    2^(8*r) * (2^(8*r) * S.card) = ∑ _f ∈ S, 65536 ^ r := by
      rw [← mul_assoc, eq, sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ f ∈ S, 65536 ^ hits f Q := by
      refine sum_le_sum (fun f hf => ?_)
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hf).2
    _ ≤ ∑ f : Row r b, 65536 ^ hits f Q := sum_le_sum_of_subset (subset_univ S)
    _ ≤ 2^(8*r) * Fintype.card (Row r b) := moment r b hr Q hQ

end Address

#print axioms Address.row_tail
