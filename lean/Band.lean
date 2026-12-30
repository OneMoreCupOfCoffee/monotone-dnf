import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite selector layers and a fixed payload prefix in the disjoint-block construction.

Selector and payload outcomes have separate weights. The selector distribution
may correlate the labels arbitrarily. On a layer we need only their common
marginal and a lower bound on the mass of the typical activation counts.
Payload fairness is specified by joint containment probabilities. The theorem
applies to every fixed prefix of the allowed size, even with all selectors free.

The final result fixed_order derives all layer and payload identities from
uniform finite cubes and sums over any chosen band of selector weights. Its
lower bound depends on the design and prefix length, never on the order.
Obtaining designs with many typical inputs and taking asymptotic limits
are separate steps.
-/

namespace RouteBand
open Finset
variable {J α Ω Ξ : Type*} [DecidableEq J] [DecidableEq α]

/-- Joint containment probabilities characterize independent fair payload bits.
Only sets contained in the payload universe U are used. -/
def Fair (Y : Finset Ξ) (p : Ξ → ℝ) (X : Ξ → Finset α) (U : Finset α) : Prop :=
  (∀ y ∈ Y, 0 ≤ p y) ∧
  ∀ V ⊆ U, (∑ y ∈ Y, if V ⊆ X y then p y else 0) = (1/2 : ℝ)^V.card

theorem Fair.total {Y : Finset Ξ} {p : Ξ → ℝ} {X : Ξ → Finset α} {U : Finset α}
    (hf : Fair Y p X U) : ∑ y ∈ Y, p y = 1 := by
  simpa using hf.2 ∅ (empty_subset U)

/-- Pairwise disjoint payload tests are independent, even if some tests
inspect no bits. The identity retains positive as well as negative events. -/
theorem exclude {Y : Finset Ξ} {p : Ξ → ℝ} {X : Ξ → Finset α} {U : Finset α}
    (hf : Fair Y p X U) (L : Finset J) (D : J → Finset α)
    (hd : (L : Set J).PairwiseDisjoint D)
    (hu : ∀ i ∈ L, D i ⊆ U)
    (S P : Finset J) (hs : S ⊆ L) (hp : P ⊆ L) (sep : Disjoint S P) :
    (∑ y ∈ Y, if (∀ i ∈ S, ¬ D i ⊆ X y) ∧ (∀ i ∈ P, D i ⊆ X y) then p y else 0)
      = (∏ i ∈ S, (1 - (1/2 : ℝ)^(D i).card)) * ∏ i ∈ P, (1/2 : ℝ)^(D i).card := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have hp' : (P : Set J).PairwiseDisjoint D := by
      intro i hi j hj hij
      exact hd (hp hi) (hp hj) hij
    have m := hf.2 (P.biUnion D) (biUnion_subset.mpr (fun i hi => hu i (hp hi)))
    rw [card_biUnion hp', ← prod_pow_eq_pow_sum] at m
    simpa [biUnion_subset] using m
  | @insert i S hi ih =>
    obtain ⟨hiL, hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨hiP, sep'⟩ := disjoint_insert_left.mp sep
    have sep'' : Disjoint S (insert i P) :=
      (disjoint_insert_left.mpr ⟨hi, sep'.symm⟩).symm
    calc
      _ = (∑ y ∈ Y, if (∀ j ∈ S, ¬ D j ⊆ X y) ∧ (∀ j ∈ P, D j ⊆ X y)
              then p y else 0) -
          (∑ y ∈ Y, if (∀ j ∈ S, ¬ D j ⊆ X y) ∧ (∀ j ∈ insert i P, D j ⊆ X y)
              then p y else 0) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl ?_
        intro y _
        by_cases h : D i ⊆ X y <;> simp [h]
      _ = _ := by
        rw [ih _ hs' hp sep', ih _ hs' (insert_subset hiL hp) sep'',
          prod_insert hiP, prod_insert hi]
        ring

/-- At least μ/4 lightly inspected active labels make it unlikely that every
one of them has already shown a zero. -/
theorem all_killed {Y : Finset Ξ} {p : Ξ → ℝ} {X : Ξ → Finset α} {U : Finset α}
    (hf : Fair Y p X U) (S : Finset J) (D : J → Finset α)
    (hd : (S : Set J).PairwiseDisjoint D)
    (hu : ∀ i ∈ S, D i ⊆ U) {k : ℕ} (hs : ∀ i ∈ S, (D i).card ≤ k / 32)
    {μ : ℝ} (hm : μ / 4 ≤ S.card) :
    (∑ y ∈ Y, if ∀ i ∈ S, ¬ D i ⊆ X y then p y else 0)
      ≤ Real.exp (-(μ/4) * (1/2 : ℝ)^(k/32)) := by
  have obs := exclude hf S D hd hu S ∅ (Subset.refl _) (empty_subset _) (disjoint_empty_right _)
  simp only [notMem_empty, false_implies, implies_true, and_true, prod_empty, mul_one] at obs
  rw [obs]
  let b : ℝ := (1/2 : ℝ)^(k/32)
  calc
    _ ≤ ∏ _i ∈ S, Real.exp (-b) := by
      apply prod_le_prod₀
      · exact fun _ _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      · intro i hi
        have hi' : b ≤ (1/2 : ℝ)^(D i).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (hs i hi)
        linarith [Real.add_one_le_exp (-b)]
    _ = Real.exp (S.card * (-b)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp only [b]
      linarith only [mul_le_mul_of_nonneg_right hm
        (show 0 ≤ (1/2 : ℝ)^(k/32) by positivity)]

/-- At least one of the active labels A passes its block test. -/
def wins (B : J → Finset α) (A : Finset J) (X : Finset α) : Prop :=
  ∃ i ∈ A, B i ⊆ X

/-- A strategy with the selectors free must either pay for the prefix or
already have the same answer on every completion of that prefix. -/
def ExactPrefix (U Q : Finset α) (B : J → Finset α) (A : Finset J)
    (X : Finset α) (cost : ℝ) : Prop :=
  Q.card ≤ cost ∨ ∀ Z ⊆ U, (∀ i ∈ Q, i ∈ Z ↔ i ∈ X) → (wins B A Z ↔ wins B A X)

omit [DecidableEq J] in
/-- An unsuccessful input needs the full prefix if a block still survives.
Complete that block without changing any prefix answer. -/
theorem pay_if_surviving {U Q : Finset α} {B : J → Finset α} {A : Finset J}
    {X : Finset α} {cost : ℝ} (hx : X ⊆ U)
    (exactQ : ExactPrefix U Q B A X cost) (fail : ¬wins B A X) {j : J}
    (hj : j ∈ A) (hu : B j ⊆ U) (survives : B j ∩ Q ⊆ X) :
    Q.card ≤ cost := by
  rcases exactQ with paid | forced
  · exact paid
  have matchQ : ∀ i ∈ Q, i ∈ X ∪ B j ↔ i ∈ X := by
    intro i hi
    exact ⟨fun hi' => (mem_union.mp hi').elim id
      (fun hij => survives (mem_inter.mpr ⟨hij, hi⟩)), fun h => mem_union.mpr (.inl h)⟩
  exact False.elim (fail ((forced _ (union_subset hx hu) matchQ).mp
    ⟨j, hj, subset_union_right⟩))

omit [DecidableEq J] in
/-- Total success count in expectation. Using the count for the upper bound
does not require that different labels succeed independently. -/
theorem expected_successes {Y : Finset Ξ} {p : Ξ → ℝ} {X : Ξ → Finset α} {U : Finset α}
    (hf : Fair Y p X U) (A : Finset J) (B : J → Finset α)
    (hu : ∀ i ∈ A, B i ⊆ U) {k : ℕ} (hk : ∀ i ∈ A, (B i).card = k) :
    (∑ y ∈ Y, ∑ i ∈ A, if B i ⊆ X y then p y else 0) =
      (A.card : ℝ) * (1/2 : ℝ)^k := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro i hi
  rw [hf.2 (B i) (hu _ hi), hk i hi]

/-- Conditional lower bound after fixing a selector outcome. -/
theorem payload_cost {Y : Finset Ξ} {p : Ξ → ℝ} {X : Ξ → Finset α} {U : Finset α}
    (hf : Fair Y p X U) (hx : ∀ y ∈ Y, X y ⊆ U)
    (Q : Finset α) (B : J → Finset α) (A S : Finset J) (hs : S ⊆ A)
    (hu : ∀ i ∈ A, B i ⊆ U) {k : ℕ} (hk : ∀ i ∈ A, (B i).card = k)
    (hd : (S : Set J).PairwiseDisjoint (fun i => B i ∩ Q))
    (hsmall : ∀ i ∈ S, (B i ∩ Q).card ≤ k / 32)
    {μ : ℝ} (hlo : μ / 4 ≤ S.card) (hhi : (A.card : ℝ) ≤ 2*μ)
    (cost : Ξ → ℝ) (hc : ∀ y ∈ Y, 0 ≤ cost y)
    (he : ∀ y ∈ Y, ExactPrefix U Q B A (X y) (cost y)) :
    Q.card * (1 - Real.exp (-(μ/4) * (1/2 : ℝ)^(k/32)) - 2*μ*(1/2 : ℝ)^k) ≤
      ∑ y ∈ Y, p y * cost y := by
  let dead (y : Ξ) := if ∀ i ∈ S, ¬ B i ∩ Q ⊆ X y then p y else 0
  let actual (y : Ξ) := ∑ i ∈ A, if B i ⊆ X y then p y else 0
  have bound : (Q.card : ℝ) * ((∑ y ∈ Y, p y) - (∑ y ∈ Y, dead y) -
      (∑ y ∈ Y, actual y)) ≤ ∑ y ∈ Y, p y * cost y := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro y hy
    have hy0 := hf.1 y hy
    have hp0 := mul_nonneg hy0 (hc y hy)
    have hd0 : 0 ≤ dead y := by unfold dead; split <;> simp [hy0]
    have hterm (i : J) (_ : i ∈ A) : 0 ≤ if B i ⊆ X y then p y else 0 := by
      split <;> simp [hy0]
    have ha0 : 0 ≤ actual y := sum_nonneg hterm
    have hq0 : (0:ℝ) ≤ Q.card := by positivity
    by_cases win : wins B A (X y)
    · obtain ⟨j, hj, hpass⟩ := win
      have hact : p y ≤ actual y := by
        simpa only [ite_eq_left hpass] using single_le_sum hterm hj
      exact (mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)).trans hp0
    by_cases hdead : ∀ i ∈ S, ¬ B i ∩ Q ⊆ X y
    · have de : dead y = p y := ite_eq_left hdead
      exact (mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)).trans hp0
    push Not at hdead
    obtain ⟨i, hi, survive⟩ := hdead
    have pay := pay_if_surviving (hx y hy) (he y hy) win (hs hi) (hu i (hs hi)) survive
    rw [mul_comm (p y)]
    exact (mul_le_mul_of_nonneg_left (show p y - dead y - actual y ≤ p y by linarith)
      hq0).trans (mul_le_mul_of_nonneg_right pay hy0)
  rw [hf.total] at bound
  have killed : ∑ y ∈ Y, dead y ≤ Real.exp (-(μ/4)*(1/2 : ℝ)^(k/32)) :=
    all_killed hf S (fun i => B i ∩ Q) hd
      (fun i hi => Subset.trans inter_subset_left (hu i (hs hi))) hsmall hlo
  have successes : ∑ y ∈ Y, actual y ≤ 2*μ*(1/2 : ℝ)^k :=
    (expected_successes hf A B hu hk).le.trans (mul_le_mul_of_nonneg_right hhi (by positivity))
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [killed, successes])
    (Nat.cast_nonneg _)) bound

/-- Heavily inspected blocks have at least k/32 prefix positions. -/
def heavy (L : Finset J) (B : J → Finset α) (Q : Finset α) (k : ℕ) : Finset J :=
  L.filter (fun i => k ≤ 32 * (B i ∩ Q).card)

omit [DecidableEq J] in
theorem inspected_disjoint {L S : Finset J} {B : J → Finset α}
    (hd : (L : Set J).PairwiseDisjoint B) (hs : S ⊆ L) (Q : Finset α) :
    (S : Set J).PairwiseDisjoint (fun i => B i ∩ Q) := by
  intro i hi j hj hij
  exact Disjoint.mono inter_subset_left inter_subset_left (hd (hs hi) (hs hj) hij)

omit [DecidableEq J] in
/-- The prefix-size restriction is deterministic and independent of the
selector layer. Pairwise disjointness converts paid positions to a count. -/
theorem heavy_count (L : Finset J) (B : J → Finset α) (Q : Finset α)
    (hd : (L : Set J).PairwiseDisjoint B)
    {k : ℕ} (hk : 0 < k) (hq : 1024 * Q.card ≤ L.card * k) :
    32 * (heavy L B Q k).card ≤ L.card := by
  let H := heavy L B Q k
  have sub : H ⊆ L := filter_subset _ _
  have budget : (∑ i ∈ H, (B i ∩ Q).card) ≤ Q.card := by
    rw [← card_biUnion (inspected_disjoint hd sub Q)]
    exact card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_right))
  have count : H.card * k ≤ 32 * Q.card := by
    calc
      _ = ∑ _i ∈ H, k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ H, 32 * (B i ∩ Q).card := sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ budget
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 32 count).trans (by rw [← mul_assoc]; exact hq)

/-- First moment of the number of active labels among H. We allow arbitrary
correlation across labels and arbitrary selector outcome weights. -/
theorem active_heavy (W : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset J) (H : Finset J)
    {q : ℝ} (hm : ∀ i ∈ H, (∑ x ∈ W, if i ∈ A x then w x else 0) = q) :
    (∑ x ∈ W, w x * ((A x ∩ H).card : ℝ)) = H.card * q := by
  calc
    _ = ∑ x ∈ W, ∑ i ∈ H, if i ∈ A x then w x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have same : H.filter (fun i => i ∈ A x) = A x ∩ H := by
        ext i
        simp [and_comm]
      rw [same]
    _ = ∑ i ∈ H, ∑ x ∈ W, if i ∈ A x then w x else 0 := sum_comm
    _ = ∑ _i ∈ H, q := sum_congr rfl hm
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Good selector mass lost on removing outcomes with too many heavy
activations is at most 1/8. No independence hypothesis enters this step. -/
theorem retain (W G : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset J) (L H : Finset J)
    (hw : ∀ x ∈ W, 0 ≤ w x) (hg : G ⊆ W) (hs : H ⊆ L)
    (hh : 32 * H.card ≤ L.card) {q μ : ℝ} (hq : 0 ≤ q)
    (hμ : μ = L.card * q) (hpos : 0 < μ)
    (hm : ∀ i ∈ L, (∑ x ∈ W, if i ∈ A x then w x else 0) = q) :
    (∑ x ∈ G, w x) - 1/8 ≤
      ∑ x ∈ G with ((A x ∩ H).card : ℝ) ≤ μ/4, w x := by
  let t (x : Ω) : ℝ := (A x ∩ H).card
  have moment : ∑ x ∈ G, w x * t x ≤ μ/32 := by
    calc
      _ ≤ ∑ x ∈ W, w x * t x :=
        sum_le_sum_of_subset_of_nonneg hg (fun x hx _ =>
          mul_nonneg (hw x hx) (Nat.cast_nonneg _))
      _ = H.card * q := active_heavy W w A H (fun i hi => hm i (hs hi))
      _ ≤ _ := by
        have hcount : 32 * (H.card : ℝ) ≤ L.card := by exact_mod_cast hh
        linarith only [hμ, mul_le_mul_of_nonneg_right hcount hq]
  have penalty : ((∑ x ∈ G, w x) - (∑ x ∈ G with t x ≤ μ/4, w x)) * (μ/4)
      ≤ ∑ x ∈ G, w x * t x := by
    rw [sum_filter, ← sum_sub_distrib, sum_mul]
    apply sum_le_sum
    intro x hx
    by_cases ht : t x ≤ μ/4
    · rw [ite_eq_left ht, sub_self, zero_mul]
      exact mul_nonneg (hw _ (hg hx)) (Nat.cast_nonneg _)
    · rw [ite_eq_right ht, sub_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge ht) (hw _ (hg hx))
  have r := le_of_mul_le_mul_right
    (show ((∑ x ∈ G, w x) - (∑ x ∈ G with t x ≤ μ/4, w x)) * (μ/4)
      ≤ 1/8 * (μ/4) by linarith only [moment, penalty]) (show 0 < μ/4 by positivity)
  exact sub_le_comm.mp r

/-- Finite lower bound on a selector layer, for *every* prefix Q meeting the
budget. If G has mass at least 1 - ε then the first factor is at least
7/8 - ε. All terms after the prefix length in the second factor are explicit.
The expression uses integer division for floor(k/32) in the survival estimate. -/
theorem layer (W G : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset J) (L : Finset J)
    (hw : ∀ x ∈ W, 0 ≤ w x) (hg : G ⊆ W)
    {q μ : ℝ} (hq : 0 ≤ q) (hμ : μ = L.card * q) (hpos : 0 < μ)
    (hm : ∀ i ∈ L, (∑ x ∈ W, if i ∈ A x then w x else 0) = q)
    (ha : ∀ x ∈ G, A x ⊆ L)
    (typical : ∀ x ∈ G, μ/2 ≤ (A x).card ∧ ((A x).card : ℝ) ≤ 2*μ)
    {Y : Finset Ξ} {p : Ξ → ℝ} {X : Ξ → Finset α} {U : Finset α}
    (hf : Fair Y p X U) (hx : ∀ y ∈ Y, X y ⊆ U)
    (B : J → Finset α) (hu : ∀ i ∈ L, B i ⊆ U)
    (hd : (L : Set J).PairwiseDisjoint B)
    {k : ℕ} (hk : 0 < k) (width : ∀ i ∈ L, (B i).card = k)
    (Q : Finset α) (budget : 1024 * Q.card ≤ L.card * k)
    (cost : Ω → Ξ → ℝ) (hc : ∀ x ∈ W, ∀ y ∈ Y, 0 ≤ cost x y)
    (he : ∀ x ∈ W, ∀ y ∈ Y, ExactPrefix U Q B (A x) (X y) (cost x y)) :
    max 0 ((∑ x ∈ G, w x) - 1/8) *
      max 0 (Q.card * (1 - Real.exp (-(μ/4) * (1/2 : ℝ)^(k/32)) - 2*μ*(1/2 : ℝ)^k)) ≤
      ∑ x ∈ W, w x * ∑ y ∈ Y, p y * cost x y := by
  let H := heavy L B Q k
  let R := G.filter (fun x => ((A x ∩ H).card : ℝ) ≤ μ/4)
  have sub : R ⊆ W := Subset.trans (filter_subset _ _) hg
  have act : max 0 ((∑ x ∈ G, w x) - 1/8) ≤ ∑ x ∈ R, w x := by
    exact max_le (sum_nonneg (fun x hx => hw x (sub hx)))
      (retain W G w A L H hw hg (filter_subset _ _) (heavy_count L B Q hd hk budget)
        hq hμ hpos hm)
  have cn (x : Ω) (hxw : x ∈ W) : 0 ≤ ∑ y ∈ Y, p y * cost x y :=
    sum_nonneg (fun y hy => mul_nonneg (hf.1 _ hy) (hc x hxw y hy))
  refine le_trans (mul_le_mul_of_nonneg_right act (le_max_left _ _)) ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun x hxw _ => mul_nonneg (hw x hxw) (cn x hxw)))
  rw [sum_mul]
  apply sum_le_sum
  intro x hxr
  have hxw := sub hxr
  obtain ⟨hxg, hheav⟩ := mem_filter.mp hxr
  obtain ⟨htlo, hthi⟩ := typical x hxg
  let S := A x \ H
  have hs : S ⊆ A x := sdiff_subset
  have hl : S ⊆ L := Subset.trans hs (ha _ hxg)
  have hlo : μ/4 ≤ S.card := by
    have hpart : (S.card : ℝ) + ((A x ∩ H).card : ℝ) = (A x).card := by
      exact_mod_cast card_sdiff_add_card_inter (A x) H
    linarith only [hpart, htlo, hheav]
  have hsmall (i : J) (hi : i ∈ S) : (B i ∩ Q).card ≤ k/32 := by
    have hlt : 32 * (B i ∩ Q).card < k :=
      lt_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hl hi, h⟩))
    rw [Nat.le_div_iff_mul_le (by decide), mul_comm]
    exact hlt.le
  apply mul_le_mul_of_nonneg_left _ (hw _ hxw)
  exact max_le (cn x hxw) (payload_cost hf hx Q B (A x) S hs
    (fun i hi => hu i (ha x hxg hi)) (fun i hi => width i (ha x hxg hi))
    (inspected_disjoint hd hl Q) hsmall hlo hthi (cost x) (hc x hxw) (he x hxw))

/-- Uniform powerset weights satisfy all the required fair-bit identities. -/
theorem fair_cube (U : Finset α) :
    Fair U.powerset (fun _ => (1/2 : ℝ)^U.card) id U := by
  refine ⟨fun _ _ => by positivity, ?_⟩
  intro V hv
  have count : (U.powerset.filter (fun x => V ⊆ x)).card = (U \ V).powerset.card := by
    apply card_bij' (fun x _ => x \ V) (fun z _ => z ∪ V)
    · intro x hx
      exact mem_powerset.mpr
        (sdiff_subset_sdiff_left V (mem_powerset.mp (mem_filter.mp hx).1))
    · intro z hz
      have hs := (subset_sdiff.mp (mem_powerset.mp hz)).1
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hs hv), subset_union_right⟩
    · intro x hx
      exact sdiff_union_of_subset (mem_filter.mp hx).2
    · intro z hz
      have hd := (subset_sdiff.mp (mem_powerset.mp hz)).2
      simp [union_sdiff_distrib, sdiff_eq_self_of_disjoint hd]
  simp only [id_eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, count, card_powerset, card_sdiff_of_subset hv]
  push_cast
  rw [pow_sub₀ _ (by norm_num) (card_le_card hv), div_pow, div_pow, one_pow, one_pow]
  field_simp

variable {β : Type*} [DecidableEq β]

/-- Active labels for the selector ones x. -/
def active (L : Finset J) (selectors : J → Finset β) (x : Finset β) :=
  L.filter (fun i => selectors i ⊆ x)

/-- Given any fixed design and a layer of weight z, every a-selector
label has the same activation probability, regardless of overlaps. -/
theorem activation (V : Finset β) (L : Finset J) (selectors : J → Finset β)
    {z a : ℕ} (haz : a ≤ z) (hz : z ≤ V.card)
    {i : J} (hi : i ∈ L) (hs : selectors i ⊆ V) (ha : (selectors i).card = a) :
    (∑ x ∈ V.powersetCard z, if i ∈ active L selectors x
      then 1 / (V.card.choose z : ℝ) else 0) = (z.choose a : ℝ) / V.card.choose a := by
  simp only [active, mem_filter, hi, true_and]
  rw [← sum_filter, sum_const, nsmul_eq_mul,
      card_filter_powersetCard_subset _ _ _ hs (ha.trans_le haz), ha]
  have hcz : 0 < (V.card.choose z : ℝ) := by exact_mod_cast Nat.choose_pos hz
  have hca : 0 < (V.card.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (haz.trans hz)
  have hmul : (V.card.choose z : ℝ) * z.choose a =
      V.card.choose a * ((V.card - a).choose (z-a) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := V.card) haz
  field_simp
  linarith only [hmul]

/-- Mean active count at selector weight z, under the uniform layer law. -/
noncomputable def countMean (V : Finset β) (L : Finset J) (a z : ℕ) : ℝ :=
  (L.card : ℝ) * ((z.choose a : ℝ) / V.card.choose a)

/-- The typical selector outcomes in a fixed design. -/
noncomputable def typicalLayer (V : Finset β) (L : Finset J)
    (selectors : J → Finset β) (a z : ℕ) :=
  (V.powersetCard z).filter (fun x =>
    countMean V L a z / 2 ≤ (active L selectors x).card ∧
      ((active L selectors x).card : ℝ) ≤ 2 * countMean V L a z)

/-- Computable from the typical-layer size, mean, width, and prefix size,
up to evaluating real exponentials. -/
noncomputable def layerFloor (V : Finset β) (L : Finset J)
    (selectors : J → Finset β) (a k z s : ℕ) : ℝ :=
  let μ := countMean V L a z
  let typicalMass := ((typicalLayer V L selectors a z).card : ℝ) / V.card.choose z
  max 0 (typicalMass - 1/8) *
    max 0 (s * (1 - Real.exp (-(μ/4) * (1/2 : ℝ)^(k/32)) - 2*μ*(1/2 : ℝ)^k))

/-- Uniform finite selector layer with all fair payloads. Both probability
laws and the typical subset are explicit. -/
theorem finite_layer (V : Finset β) (L : Finset J) (hl : L.Nonempty)
    (selectors : J → Finset β) {a z : ℕ}
    (hs : ∀ i ∈ L, selectors i ⊆ V) (ha : ∀ i ∈ L, (selectors i).card = a)
    (haz : a ≤ z) (hz : z ≤ V.card)
    (U : Finset α) (B : J → Finset α) (hu : ∀ i ∈ L, B i ⊆ U)
    (hd : (L : Set J).PairwiseDisjoint B)
    {k : ℕ} (hk : 0 < k) (width : ∀ i ∈ L, (B i).card = k)
    (Q : Finset α) (budget : 1024 * Q.card ≤ L.card * k)
    (cost : Finset β → Finset α → ℝ) (hc : ∀ x ⊆ V, ∀ y ⊆ U, 0 ≤ cost x y)
    (he : ∀ x ⊆ V, ∀ y ⊆ U, ExactPrefix U Q B (active L selectors x) y (cost x y)) :
    layerFloor V L selectors a k z Q.card ≤
      ∑ x ∈ V.powersetCard z, (1 / (V.card.choose z : ℝ)) *
        ∑ y ∈ U.powerset, (1/2 : ℝ)^U.card * cost x y := by
  let G := typicalLayer V L selectors a z
  have hq : 0 < (z.choose a : ℝ) / V.card.choose a :=
    div_pos (by exact_mod_cast Nat.choose_pos haz)
      (by exact_mod_cast Nat.choose_pos (haz.trans hz))
  have hμ : 0 < countMean V L a z := mul_pos (by exact_mod_cast card_pos.mpr hl) hq
  have bound := layer (V.powersetCard z) G (fun _ => 1 / (V.card.choose z : ℝ))
    (active L selectors) L (fun _ _ => by positivity) (filter_subset _ _) hq.le rfl hμ
    (fun i hi => activation V L selectors haz hz hi (hs i hi) (ha i hi))
    (fun _ _ => filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
    (fair_cube U) (fun _ hy => mem_powerset.mp hy) B hu hd hk width Q budget cost
    (fun x hx y hy => hc x (mem_powersetCard.mp hx).1 y (mem_powerset.mp hy))
    (fun x hx y hy => he x (mem_powersetCard.mp hx).1 y (mem_powerset.mp hy))
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at bound
  exact bound

/-- Unconditional fair-input lower bound for an arbitrary set of selector
weights. One fixed design and one arbitrary prefix are used across the band. -/
theorem finite_band (V : Finset β) (L : Finset J) (hl : L.Nonempty)
    (selectors : J → Finset β) {a : ℕ}
    (hs : ∀ i ∈ L, selectors i ⊆ V) (ha : ∀ i ∈ L, (selectors i).card = a)
    (Z : Finset ℕ) (hz : ∀ z ∈ Z, a ≤ z ∧ z ≤ V.card)
    (U : Finset α) (B : J → Finset α) (hu : ∀ i ∈ L, B i ⊆ U)
    (hd : (L : Set J).PairwiseDisjoint B)
    {k : ℕ} (hk : 0 < k) (width : ∀ i ∈ L, (B i).card = k)
    (Q : Finset α) (budget : 1024 * Q.card ≤ L.card * k)
    (cost : Finset β → Finset α → ℝ) (hc : ∀ x ⊆ V, ∀ y ⊆ U, 0 ≤ cost x y)
    (he : ∀ x ⊆ V, ∀ y ⊆ U, ExactPrefix U Q B (active L selectors x) y (cost x y)) :
    (∑ z ∈ Z, (V.card.choose z : ℝ) * (1/2 : ℝ)^V.card *
      layerFloor V L selectors a k z Q.card) ≤
      ∑ x ∈ V.powerset, (1/2 : ℝ)^V.card *
        ∑ y ∈ U.powerset, (1/2 : ℝ)^U.card * cost x y := by
  let D (z : ℕ) := V.powersetCard z
  have pair : (Z : Set ℕ).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact disjoint_left.mpr (fun _ hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2))
  have sub : Z.biUnion D ⊆ V.powerset :=
    biUnion_subset.mpr (fun _ _ _ hx => mem_powerset.mpr (mem_powersetCard.mp hx).1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · rw [sum_biUnion pair]
    apply sum_le_sum
    intro z hZ
    obtain ⟨haz, hzv⟩ := hz z hZ
    have hcz : 0 < (V.card.choose z : ℝ) := by exact_mod_cast Nat.choose_pos hzv
    have lower := finite_layer V L hl selectors hs ha haz hzv U B hu hd hk width
      Q budget cost hc he
    refine le_trans (mul_le_mul_of_nonneg_left lower (by positivity)) ?_
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc]
    congr 1
    field_simp
  · intro x hx _
    apply mul_nonneg (by positivity)
    exact sum_nonneg (fun y hy => mul_nonneg (by positivity)
      (hc x (mem_powerset.mp hx) y (mem_powerset.mp hy)))

/-- A fixed payload order, with an input-dependent stopping time. All
selectors are free. Exactness is required only at the actual stopping
position. The order may be extended arbitrarily past the last payload bit
because the proof only examines its first s positions. -/
theorem fixed_order (V : Finset β) (L : Finset J) (hl : L.Nonempty)
    (selectors : J → Finset β) {a : ℕ}
    (hs : ∀ i ∈ L, selectors i ⊆ V) (ha : ∀ i ∈ L, (selectors i).card = a)
    (Z : Finset ℕ) (hz : ∀ z ∈ Z, a ≤ z ∧ z ≤ V.card)
    (U : Finset α) (B : J → Finset α) (hu : ∀ i ∈ L, B i ⊆ U)
    (hd : (L : Set J).PairwiseDisjoint B)
    {k : ℕ} (hk : 0 < k) (width : ∀ i ∈ L, (B i).card = k)
    (order : ℕ → α) (s : ℕ) (hinj : Set.InjOn order (↑(range s)))
    (budget : 1024 * s ≤ L.card * k)
    (steps : Finset β → Finset α → ℕ)
    (he : ∀ x ⊆ V, ∀ y ⊆ U, ∀ y' ⊆ U,
      (∀ t < steps x y, order t ∈ y' ↔ order t ∈ y) →
      (wins B (active L selectors x) y' ↔ wins B (active L selectors x) y)) :
    (∑ z ∈ Z, (V.card.choose z : ℝ) * (1/2 : ℝ)^V.card *
      layerFloor V L selectors a k z s) ≤
      ∑ x ∈ V.powerset, (1/2 : ℝ)^V.card *
        ∑ y ∈ U.powerset, (1/2 : ℝ)^U.card * (steps x y : ℝ) := by
  let Q := (range s).image order
  have hcard : Q.card = s := (card_image_of_injOn hinj).trans (card_range _)
  have eq : (∑ z ∈ Z, (V.card.choose z : ℝ) * (1/2 : ℝ)^V.card *
      layerFloor V L selectors a k z s) =
      ∑ z ∈ Z, (V.card.choose z : ℝ) * (1/2 : ℝ)^V.card *
      layerFloor V L selectors a k z Q.card := by rw [hcard]
  rw [eq]
  refine finite_band V L hl selectors hs ha Z hz U B hu hd hk width Q
    (by rw [hcard]; exact budget) (fun x y => steps x y)
    (fun _ _ _ _ => Nat.cast_nonneg _) ?_
  intro x hx y hy
  rcases le_or_gt s (steps x y) with after | before
  · left
    rw [hcard]
    exact_mod_cast after
  · right
    intro y' hy' same
    refine he x hx y hy y' hy' ?_
    intro t ht
    exact same _ (mem_image_of_mem order (mem_range.mpr (ht.trans before)))

#print axioms exclude
#print axioms pay_if_surviving
#print axioms payload_cost
#print axioms heavy_count
#print axioms retain
#print axioms layer
#print axioms fair_cube
#print axioms activation
#print axioms finite_layer
#print axioms finite_band
#print axioms fixed_order

end RouteBand
