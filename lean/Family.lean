import Separation

/-! An explicit infinite family for the single-order question.
Here b = 2^r and n = 4r + 8r·2^r. The comparison factor is proportional
to 2^r, hence to n / log n. The logarithmic translation is in the paper. -/
namespace Address

theorem scale (r : ℕ) (hr : 16 ≤ r) : 32*r ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem single_order (r : ℕ) (hr : 16 ≤ r) :
    ∃ (f : Addr r → Finset (Bit r (2^r)) → Prop) (P : Plan r (2^r)),
      represented f (2^(12*r)) (6*r) ∧ P.Valid f ∧ total P.cost ≤ 20*r * mass r (2^r) ∧
      ∀ o : ℕ → Bit r (2^r), ∀ C, certifies f (fun _ : Fin 1 => o) C →
      8*r*2^r * mass r (2^r) ≤ 8 * 65536 * total C ∧
      2^r * total P.cost ≤ 20 * 65536 * total C := by
  obtain ⟨f,P,dnf,ok,cheap,hard⟩ :=
    paid_separation r (2^r) hr (Nat.pow_pos (by decide)) (le_refl _)
  have h : 4 * 1 * (8*r*2^r) ≤ 2^(2*r) := by
    rw [two_mul, pow_add]
    exact le_trans (by apply le_of_eq; ring) (Nat.mul_le_mul_right (2^r) (scale r hr))
  exact ⟨f,P,dnf,ok,cheap,fun o C hc => hard 1 h (fun _ => o) C hc⟩

end Address

#print axioms Address.scale
#print axioms Address.single_order
