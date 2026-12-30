import Adaptive
import Rows
import Design
import Expansion
import Skipping
import Groups
import GuardExpansion

/-! Finite comparisons on a common uniform sample space. -/
namespace Address
open Finset

def represented {r b : ℕ} (f : Addr r → Finset (Bit r b) → Prop) (M w : ℕ) : Prop :=
  f univ univ ∧ ¬ f ∅ ∅ ∧
  ∃ T : Finset (Addr r × Finset (Bit r b)), T.card ≤ M ∧
    (∀ t ∈ T, t.1.card + t.2.card ≤ w) ∧
      ∀ S X, f S X ↔ ∃ t ∈ T, t.1 ⊆ S ∧ t.2 ⊆ X

theorem compare_totals {r b A C D : ℕ} (hr : 16 ≤ r)
    (ha : A ≤ 20*r * mass r b) (hc : 8*r*b * mass r b ≤ 8 * D * C) :
    b * A ≤ 20 * D * C := by
  have pos : 0 < 8*r := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 8*r * (b * (20*r * mass r b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
    _ = 20*r * (8*r*b * mass r b) := by ring
    _ ≤ 20*r * (8 * D * C) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- One DNF and one exact plan beat all admissible menus at once, even
granting the selector values and up to r exceptional positions for free. -/
theorem paid_separation (r b : ℕ) (hr : 16 ≤ r) (hb : 1 ≤ b) (hcap : b ≤ 2^r) :
    ∃ (f : Addr r → Finset (Bit r b) → Prop) (P : Plan r b),
      represented f (2^(12*r)) (6*r) ∧ P.Valid f ∧ total P.cost ≤ 20*r * mass r b ∧
      ∀ m, 4 * m * (8*r*b) ≤ 2^(2*r) → ∀ o : Fin m → ℕ → Bit r b,
      ∀ C, certifies f o C →
      8*r*b * mass r b ≤ 8 * 65536 * total C ∧
      b * total P.cost ≤ 20 * 65536 * total C := by
  obtain ⟨F, hg⟩ := design_exists r b hr hb (row_tail r b hr hb)
  obtain ⟨yes, no⟩ := nonconstant hr F
  have ha := adaptive_bound r b hr hcap F
  refine ⟨accepts F, adaptivePlan F, ⟨yes, no, expansion F⟩, adaptive_valid F, ha, ?_⟩
  intro m hm o C hc
  have low := menu_bound F hr hg hm o C hc
  exact ⟨low, compare_totals hr ha low⟩

/-- A second family keeps the separation for relevance-based skipping.
Here the exceptional queries are paid, and there can be at most r/2 of them. -/
theorem skipping_separation (r b : ℕ) (hr : 16 ≤ r) (hb : 16 ≤ b) (hcap : b ≤ 2^r)
    (dr : 16 ∣ r) (db : 16 ∣ b) (hn : 65536 ≤ 8*r*b) :
    ∃ (f : Addr r → Finset (Bit r b) → Prop) (P : Plan r b),
      represented f (2^(14*r)) (9*r) ∧ P.Valid f ∧ total P.cost ≤ 20*r * mass r b ∧
      ∀ m, 4 * m * (8*r*b) ≤ 2^(2*r) → ∀ o : Fin m → ℕ → Bit r b,
      ∀ C, scans f o C →
      8*r*b * mass r b ≤ 8 * (16 * 65536) * total C ∧
      b * total P.cost ≤ 20 * (16 * 65536) * total C := by
  have pos : 1 ≤ b := by omega
  obtain ⟨F, hg⟩ := design_exists r b hr pos (row_tail r b hr pos)
  obtain ⟨G, sz, disj, cover, sparse⟩ := groups_exist r b hr hb dr db
  obtain ⟨yes, no⟩ := guarded_nonconstant hr F G
  have ha := adaptive_bound r b hr hcap F
  refine ⟨guarded F G, adaptivePlan F, ⟨yes, no, guard_expansion hr hcap F G sz⟩,
    guarded_valid F G, ha, ?_⟩
  intro m hm o C hc
  have low := scan_bound F G hr hcap hn hg sz disj cover sparse hm o C hc
  exact ⟨low, compare_totals hr ha low⟩

end Address

#print axioms Address.compare_totals
#print axioms Address.paid_separation
#print axioms Address.skipping_separation
