import Payload
import Model

/-!
An exact strategy with two opportunities to adapt. Read the selector bits and
ask the prescribed batch of payload queries. A definite answer terminates the
run. On a deferral, read the whole payload and evaluate the given function.
The cost convention charges the entire last batch, even for repeated probes.
-/
namespace Address
open Finset

structure Plan (r b : ℕ) where
  probe : Addr r → Finset (Bit r b)
  answer : Addr r → Finset (Bit r b) → Option Bool

variable {r b : ℕ}

/-- Only the observations on the indicated probe set are passed to the answer rule.
A deferment needs no constraint since all remaining bits are then observed. -/
def Plan.Valid (P : Plan r b) (f : Addr r → Finset (Bit r b) → Prop) : Prop :=
  ∀ S X y, P.answer S (X ∩ P.probe S) = some y → (y = true ↔ f S X)

def Plan.cost (P : Plan r b) (S : Addr r) (X : Finset (Bit r b)) : ℕ :=
  4*r + (P.probe S).card + (if P.answer S (X ∩ P.probe S) = none then 8*r*b else 0)

/-- The selector input itself indexes the row to query. -/
def adaptivePlan (F : Design r b) : Plan r b where
  probe S := univ.image (fun i => (i, F S i))
  answer S Y := if S.card < 2*r then some false
    else if 2*r ≤ hits (F S) Y then some true else none

def adaptiveCost (F : Design r b) : Addr r → Finset (Bit r b) → ℕ :=
  (adaptivePlan F).cost

theorem probe_hits (F : Design r b) (S : Addr r) (X : Finset (Bit r b)) :
    hits (F S) (X ∩ (adaptivePlan F).probe S) = hits (F S) X := by
  have inc (i : Idx r) : (i, F S i) ∈ (adaptivePlan F).probe S :=
    mem_image.mpr ⟨i, mem_univ _, rfl⟩
  simp only [hits, mem_inter, inc, and_true]

/-- If the address is too short the function must reject. On a long address
whose own row passes, the function must accept. Only these two facts are needed. -/
theorem adaptive_valid_of (F : Design r b) (f : Addr r → Finset (Bit r b) → Prop)
    (reject : ∀ S X, S.card < 2*r → ¬ f S X)
    (accept : ∀ S X, 2*r ≤ S.card → 2*r ≤ hits (F S) X → f S X) :
    (adaptivePlan F).Valid f := by
  intro S X y h
  change (if S.card < 2*r then some false else if
      2*r ≤ hits (F S) (X ∩ (adaptivePlan F).probe S) then some true else none) = some y at h
  rw [probe_hits] at h
  by_cases hs : S.card < 2*r
  · rw [ite_eq_left hs] at h
    cases Option.some.inj h
    simp [reject S X hs]
  rw [ite_eq_right hs] at h
  split at h
  · rename_i hh
    cases Option.some.inj h
    simp [accept S X (Nat.le_of_not_gt hs) hh]
  · contradiction

theorem adaptive_valid (F : Design r b) : (adaptivePlan F).Valid (accepts F) := by
  refine adaptive_valid_of F _ ?_ ?_
  · rintro S X hs ⟨a, ha, hsub, _⟩
    exact Nat.not_le_of_lt hs (ha.trans (card_le_card hsub))
  · exact fun S X hs hh => ⟨S, hs, Subset.rfl, hh⟩

theorem adaptive_pointwise (F : Design r b) (S : Addr r) (X : Finset (Bit r b)) :
    adaptiveCost F S X ≤ 12*r + (if hits (F S) X < 2*r then 8*r*b else 0) := by
  have c : ((adaptivePlan F).probe S).card ≤ 8*r := by
    apply card_image_le.trans
    rw [card_univ, Fintype.card_fin]
  change 4*r + ((adaptivePlan F).probe S).card +
    (if (if S.card < 2*r then some false else if
      2*r ≤ hits (F S) (X ∩ (adaptivePlan F).probe S) then some true else none) = none
        then 8*r*b else 0) ≤ _
  rw [probe_hits]
  by_cases h : hits (F S) X < 2*r
  · by_cases hs : S.card < 2*r <;> simp [hs, h, Nat.not_le_of_lt h] <;> omega
  · simp only [ite_eq_right h, ite_eq_left (Nat.le_of_not_gt h)]
    by_cases hs : S.card < 2*r <;> simp [hs] <;> omega

theorem adaptive_bound (r b : ℕ) (hr : 16 ≤ r) (hb : b ≤ 2^r) (F : Design r b) :
    total (adaptiveCost F) ≤ 20*r * mass r b := by
  have per (S : Addr r) :
      (∑ X, adaptiveCost F S X) ≤ 20*r * Fintype.card (Finset (Bit r b)) := by
    let bad := univ.filter fun X : Finset (Bit r b) => hits (F S) X < 2*r
    have t : b * bad.card ≤ Fintype.card (Finset (Bit r b)) :=
      (Nat.mul_le_mul_right _ hb).trans (payload_tail r b hr (F S))
    calc
      (∑ X, adaptiveCost F S X) ≤
          ∑ X, (12*r + (if hits (F S) X < 2*r then 8*r*b else 0)) :=
        sum_le_sum fun X _ => adaptive_pointwise F S X
      _ = 12*r * Fintype.card (Finset (Bit r b)) + 8*r * (b * bad.card) := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
          nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id]
        unfold bad
        ring
      _ ≤ 12*r * Fintype.card (Finset (Bit r b)) + 8*r * Fintype.card (Finset (Bit r b)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ t) _
      _ = _ := by ring
  unfold total mass
  refine (sum_le_sum fun S _ => per S).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  exact (mul_left_comm _ _ _).le

end Address

#print axioms Address.probe_hits
#print axioms Address.adaptive_valid_of
#print axioms Address.adaptive_valid
#print axioms Address.adaptive_pointwise
#print axioms Address.adaptive_bound
