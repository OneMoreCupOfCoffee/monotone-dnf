import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Ring

/-!
Finite conditional packing and blocking for monotone disjunctions.

Identify an input with the set of true bits. A route is a finite set of bits
that must be true together. We condition on the actual input X. The weights on
the finite family W of good trials can be *subprobability* weights. No
independence across trial queries is needed. The final sampling argument uses
only the containment moments of an independent subset draw.
-/

namespace RoutePacking
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α Ω : Type*} [DecidableEq α]

/-- A positive DNF evaluated on true bits X. -/
def wins (routes : Finset (Finset α)) (X : Finset α) : Prop :=
  ∃ R ∈ routes, R ⊆ X

/-- A subprobability union bound. Hitting U is compulsory on every good trial. -/
theorem hit_bound (W : Finset Ω) (w : Ω → K) (probe : Ω → Finset α)
    (hw : ∀ a ∈ W, 0 ≤ w a) (U : Finset α) (τ : K)
    (hm : ∀ i ∈ U, (∑ a ∈ W, if i ∈ probe a then w a else 0) ≤ τ)
    (hit : ∀ a ∈ W, ∃ i ∈ U, i ∈ probe a) :
    (∑ a ∈ W, w a) ≤ (U.card : K) * τ := by
  calc
    _ ≤ ∑ a ∈ W, ∑ i ∈ U, if i ∈ probe a then w a else 0 := by
      refine sum_le_sum ?_
      intro a ha
      obtain ⟨i, hi, hit_i⟩ := hit a ha
      have h := single_le_sum (f := fun j => if j ∈ probe a then w a else 0)
        (fun j _ => by split <;> first | exact hw a ha | exact le_rfl) hi
      simpa only [ite_eq_left hit_i] using h
    _ = ∑ i ∈ U, ∑ a ∈ W, if i ∈ probe a then w a else 0 := sum_comm
    _ ≤ ∑ _i ∈ U, τ := sum_le_sum hm
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- For an upward perturbation, a correct rejection by partial observation
must see a zero of each route. If the route survived H, that zero lies in
its light part. All completions below range over finite sets of true bits. -/
theorem false_hit (routes : Finset (Finset α)) (X H Y S R : Finset α)
    (up : X ⊆ Y)
    (reject : ∀ Z : Finset α, (∀ i ∈ H ∪ S, i ∈ Z ↔ i ∈ Y) → ¬wins routes Z)
    (hr : R ∈ routes) (survives : ∀ i ∈ R, i ∈ H → i ∈ X) :
    ∃ i ∈ R \ H, i ∈ S := by
  by_contra noHit
  apply reject (Y ∪ R) _ ⟨R, hr, subset_union_right⟩
  intro i hi
  refine ⟨fun h => ?_, fun h => mem_union.mpr (.inl h)⟩
  rcases mem_union.mp h with hY | hR
  · exact hY
  by_cases hH : i ∈ H
  · exact up (survives i hR hH)
  exact False.elim (noHit ⟨i, mem_sdiff.mpr ⟨hR, hH⟩, (mem_union.mp hi).resolve_left hH⟩)

/-- No route with fewer than total good mass divided by τ light bits
can survive the heavy observations on the upper-rejection side. -/
theorem false_bound (routes : Finset (Finset α)) (X H R : Finset α)
    (W : Finset Ω) (w : Ω → K) (probe Y : Ω → Finset α) (τ : K)
    (hw : ∀ a ∈ W, 0 ≤ w a)
    (hm : ∀ i ∉ H, (∑ a ∈ W, if i ∈ probe a then w a else 0) ≤ τ)
    (up : ∀ a ∈ W, X ⊆ Y a)
    (reject : ∀ a ∈ W, ∀ Z : Finset α, (∀ i ∈ H ∪ probe a, i ∈ Z ↔ i ∈ Y a) →
      ¬wins routes Z)
    (hr : R ∈ routes) (survives : ∀ i ∈ R, i ∈ H → i ∈ X) :
    (∑ a ∈ W, w a) ≤ ((R \ H).card : K) * τ :=
  hit_bound W w probe hw (R \ H) τ (fun i hi => hm i (mem_sdiff.mp hi).2)
    (fun a ha => false_hit routes X H (Y a) (probe a) R (up a ha) (reject a ha) hr survives)

variable {J : Type*} [DecidableEq J]

/-- Each chosen label has some common light probe whenever it is selected.
Different labels may use the same light probe. No disjointness hypothesis. -/
theorem term_count (W : Finset Ω) (w : Ω → K) (probe : Ω → Finset α)
    (H : Finset α) (choose : Ω → J) (τ : K)
    (hw : ∀ a ∈ W, 0 ≤ w a)
    (hm : ∀ i ∉ H, (∑ a ∈ W, if i ∈ probe a then w a else 0) ≤ τ)
    (light : ∀ j ∈ W.image choose, ∃ i ∉ H, ∀ a ∈ W, choose a = j → i ∈ probe a) :
    (∑ a ∈ W, w a) ≤ ((W.image choose).card : K) * τ := by
  refine hit_bound W w (fun a => {choose a}) hw (W.image choose) τ ?_ ?_
  · intro j hj
    obtain ⟨i, hi, req⟩ := light j hj
    refine le_trans (sum_le_sum ?_) (hm i hi)
    intro a ha
    by_cases h : choose a = j
    · rw [ite_eq_left (mem_singleton.mpr h.symm), ite_eq_left (req a ha h)]
    · rw [ite_eq_right (mt mem_singleton.mp (Ne.symm h))]
      split
      · exact hw a ha
      · exact le_rfl
  · intro a ha
    exact ⟨choose a, mem_image_of_mem choose ha, mem_singleton_self _⟩

/-- On downward perturbed true outcomes, the chosen term is certified
by the observed bits. Unless H already certifies success, there are many
distinct chosen labels, and inspecting any chosen route certifies X. -/
theorem true_terms (routes : Finset (Finset α)) (X H : Finset α)
    (W : Finset Ω) (w : Ω → K) (probe Y : Ω → Finset α)
    (choose : Ω → J) (term : J → Finset α) (τ : K)
    (hw : ∀ a ∈ W, 0 ≤ w a)
    (hm : ∀ i ∉ H, (∑ a ∈ W, if i ∈ probe a then w a else 0) ≤ τ)
    (down : ∀ a ∈ W, Y a ⊆ X)
    (hr : ∀ a ∈ W, term (choose a) ∈ routes)
    (cert : ∀ a ∈ W, term (choose a) ⊆ Y a ∩ (H ∪ probe a))
    (openX : ¬wins routes (X ∩ H)) :
    (∑ a ∈ W, w a) ≤ ((W.image choose).card : K) * τ ∧
    ∀ j ∈ W.image choose, wins routes (X ∩ term j) := by
  have good : ∀ j ∈ W.image choose, term j ∈ routes ∧ term j ⊆ X := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    exact ⟨hr a ha, fun _ h => down a ha (mem_inter.mp (cert a ha h)).1⟩
  constructor
  · apply term_count W w probe H choose τ hw hm
    intro j hj
    obtain ⟨hR, hX⟩ := good j hj
    have ex : ∃ i ∈ term j, i ∉ H := by
      by_contra no
      apply openX
      refine ⟨term j, hR, ?_⟩
      intro i hi
      refine mem_inter.mpr ⟨hX hi, ?_⟩
      by_contra hout
      exact no ⟨i, hi, hout⟩
    obtain ⟨i, hi, hout⟩ := ex
    refine ⟨i, hout, ?_⟩
    intro a ha hj'
    rw [← hj'] at hi
    exact (mem_union.mp (mem_inter.mp (cert a ha hi)).2).resolve_left hout
  · intro j hj
    obtain ⟨hR, hX⟩ := good j hj
    exact ⟨term j, hR, fun _ hi => mem_inter.mpr ⟨hX hi, hi⟩⟩

variable {Sample : Type*}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Inclusion probabilities determine exact mixed probabilities. We require
the containment moments only on subsets of the chosen labels, so J itself
need not be finite. -/
theorem mixed_moment (draws : Finset Sample) (q : Sample → K) (Q : Sample → Finset J)
    (P : Finset J) (p : K)
    (mom : ∀ B ⊆ P, (∑ a ∈ draws, if B ⊆ Q a then q a else 0) = p ^ B.card)
    (S : Finset J) (hs : S ⊆ P) (B : Finset J) (hb : B ⊆ P) (sep : Disjoint S B) :
    (∑ a ∈ draws, if B ⊆ Q a ∧ Disjoint S (Q a) then q a else 0) =
      p ^ B.card * (1 - p) ^ S.card := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    simpa only [disjoint_empty_left, and_true, card_empty, pow_zero, mul_one] using mom B hb
  | @insert j S hj ih =>
    obtain ⟨hjP, hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨hjb, sep'⟩ := disjoint_insert_left.mp sep
    have sep'' : Disjoint S (insert j B) :=
      (disjoint_insert_left.mpr ⟨hj, sep'.symm⟩).symm
    calc
      _ = (∑ a ∈ draws, if B ⊆ Q a ∧ Disjoint S (Q a) then q a else 0) -
          (∑ a ∈ draws, if insert j B ⊆ Q a ∧ Disjoint S (Q a) then q a else 0) := by
            rw [← sum_sub_distrib]
            refine sum_congr rfl ?_
            intro a _
            by_cases h : j ∈ Q a <;> simp [disjoint_insert_left, insert_subset_iff, h]
      _ = _ := by
            rw [ih hs' B hb sep', ih hs' _ (insert_subset hjP hb) sep'',
              card_insert_of_notMem hjb, card_insert_of_notMem hj, pow_succ, pow_succ]
            ring

/-- If probing the union of sampled routes fails to certify the true input,
no label in P could have been sampled. The miss bound is valid even for
overlapping or coincident routes. -/
theorem sample_failure (routes : Finset (Finset α)) (X H : Finset α)
    (term : J → Finset α) (P : Finset J)
    (good : ∀ j ∈ P, wins routes (X ∩ term j))
    (draws : Finset Sample) (q : Sample → K) (Q : Sample → Finset J) (p : K)
    (hq : ∀ a ∈ draws, 0 ≤ q a)
    (mom : ∀ B ⊆ P, (∑ a ∈ draws, if B ⊆ Q a then q a else 0) = p ^ B.card)
    (F : Finset Sample) (sub : F ⊆ draws)
    (fails : ∀ a ∈ F, ¬wins routes (X ∩ (H ∪ (Q a).biUnion term))) :
    (∑ a ∈ F, q a) ≤ (1 - p) ^ P.card := by
  have hit : ∀ a ∈ F, Disjoint P (Q a) := by
    intro a ha
    refine disjoint_left.mpr ?_
    intro j hj hqj
    obtain ⟨R, hr, hx⟩ := good j hj
    apply fails a ha
    refine ⟨R, hr, ?_⟩
    intro i hi
    obtain ⟨ix, ij⟩ := mem_inter.mp (hx hi)
    exact mem_inter.mpr ⟨ix, mem_union.mpr (.inr (mem_biUnion.mpr ⟨j, hqj, ij⟩))⟩
  have mass := mixed_moment draws q Q P p mom P (Subset.refl _) ∅
    (empty_subset _) (disjoint_empty_right _)
  simp only [empty_subset, true_and, card_empty, pow_zero, one_mul] at mass
  rw [← mass, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun a h => mem_filter.mpr ⟨sub h, hit a h⟩)
    (fun a h _ => hq a (mem_filter.mp h).1)

#print axioms hit_bound
#print axioms false_hit
#print axioms false_bound
#print axioms term_count
#print axioms true_terms
#print axioms mixed_moment
#print axioms sample_failure
end RoutePacking
