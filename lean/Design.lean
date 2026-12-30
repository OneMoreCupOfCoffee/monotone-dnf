import Common
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-!
An integer union bound for independent row assignments. For each small prefix,
at most a tiny fraction of row choices have too many exposed positions. A single
assignment must work against all the prefixes, including those chosen after the
assignment is revealed.
-/

namespace Address
open Finset

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Forcing all entries in a given set of coordinates to lie in a sparse set
of rows costs a factor of at least `b` for each coordinate. -/
theorem restriction_bound (J : Finset α) (B : Finset β) (b : ℕ)
    (h : b * B.card ≤ Fintype.card β) :
    b ^ J.card * (univ.filter fun f : α → β => ∀ a ∈ J, f a ∈ B).card ≤
      Fintype.card (α → β) := by
  let E := univ.filter fun f : α → β => ∀ a ∈ J, f a ∈ B
  let res : ↥E → (↥J → ↥B) × (↥(Jᶜ) → β) := fun f =>
    (fun a => ⟨f.val a.val, (mem_filter.mp f.property).2 a.val a.property⟩,
     fun a => f.val a.val)
  have inj : Function.Injective res := by
    intro f g heq
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ J
    · exact congrArg Subtype.val (congrFun (congrArg Prod.fst heq) ⟨a, ha⟩)
    · exact congrFun (congrArg Prod.snd heq) ⟨a, mem_compl.mpr ha⟩
  have hsize := Fintype.card_le_of_injective res inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hsize
  calc
    b ^ J.card * E.card ≤ b ^ J.card *
        (B.card ^ J.card * Fintype.card β ^ Jᶜ.card) := Nat.mul_le_mul_left _ hsize
    _ = (b * B.card) ^ J.card * Fintype.card β ^ Jᶜ.card := by
      rw [mul_pow, mul_assoc]
    _ ≤ Fintype.card β ^ J.card * Fintype.card β ^ Jᶜ.card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = Fintype.card (α → β) := by
      rw [← pow_add, card_add_card_compl, Fintype.card_fun]

private theorem scaled_union {δ : Type*} [DecidableEq δ]
    (s : Finset γ) (t : γ → Finset δ) (b c : ℕ)
    (h : ∀ q ∈ s, b * (t q).card ≤ c) :
    b * (s.biUnion t).card ≤ s.card * c := by
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  simpa only [nsmul_eq_mul, Nat.cast_id] using sum_le_card_nsmul s (fun q => b * (t q).card) c h

/-- Simultaneous avoidance on a finite product. Under the stated counting
condition one assignment has fewer than `k` bad coordinates for each test. -/
theorem avoid_many [Nonempty β] (S : Finset γ) (B : γ → Finset β) (b k : ℕ)
    (tail : ∀ q ∈ S, b * (B q).card ≤ Fintype.card β)
    (budget : S.card * Fintype.card α ^ k < b ^ k) :
    ∃ f : α → β, ∀ q ∈ S, (univ.filter fun a => f a ∈ B q).card < k := by
  let T := (univ : Finset α).powersetCard k
  let E := fun q (J : Finset α) => univ.filter fun f : α → β => ∀ a ∈ J, f a ∈ B q
  let U := fun q => T.biUnion (E q)
  have inner (q) (hq : q ∈ S) :
      b ^ k * (U q).card ≤ T.card * Fintype.card (α → β) := by
    apply scaled_union
    intro J hJ
    have hcard : J.card = k := mem_powersetCard_univ.mp hJ
    rw [← hcard]
    exact restriction_bound J (B q) b (tail q hq)
  have ht : T.card ≤ Fintype.card α ^ k := by
    unfold T
    rw [card_powersetCard, card_univ]
    exact Nat.choose_le_pow _ _
  have small : (S.biUnion U).card < (univ : Finset (α → β)).card := by
    rw [card_univ]
    apply Nat.lt_of_mul_lt_mul_left
    refine lt_of_le_of_lt (scaled_union S U (b ^ k) _ inner) ?_
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) budget) Fintype.card_pos
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨f, ?_⟩
  intro q hq
  apply lt_of_not_ge
  intro many
  obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq many
  apply hf
  refine mem_biUnion.mpr ⟨q, hq, mem_biUnion.mpr ⟨J, mem_powersetCard_univ.mpr hcard, ?_⟩⟩
  exact mem_filter.mpr ⟨mem_univ f, fun a ha => (mem_filter.mp (hJ ha)).2⟩

/-- There is a design for which every short payload prefix exposes at least
`r` positions in at most `8*r*b` rows. -/
theorem design_exists (r b : ℕ) (hr : 16 ≤ r) (hb : 1 ≤ b)
    (tail : ∀ Q : Finset (Bit r b), 65536 * Q.card ≤ 8*r*b →
      2^(8*r) * (univ.filter (fun f : Row r b => r ≤ hits f Q)).card ≤ Fintype.card (Row r b)) :
    ∃ F : Design r b, Good F := by
  let N := 8*r*b
  let S := univ.filter fun Q : Finset (Bit r b) => 65536 * Q.card ≤ N
  let B := fun Q : Finset (Bit r b) => univ.filter fun f : Row r b => r ≤ hits f Q
  have count : S.card ≤ 2 ^ N := by
    refine (card_le_univ S).trans_eq ?_
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hN : 0 < N := Nat.mul_pos (by omega) hb
  have budget : S.card * Fintype.card (Addr r) ^ N < (2^(8*r))^N := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ count) ?_
    rw [Fintype.card_finset, Fintype.card_fin, ← mul_pow]
    apply Nat.pow_lt_pow_left _ hN.ne'
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  let : Nonempty (Row r b) := ⟨fun _ => ⟨0, hb⟩⟩
  obtain ⟨F, hF⟩ := avoid_many S B (2^(8*r)) N
    (fun Q h => tail Q (mem_filter.mp h).2) budget
  refine ⟨F, ?_⟩
  intro Q hQ
  have h := (hF Q (mem_filter.mpr ⟨mem_univ Q, hQ⟩)).le
  simpa only [B, mem_filter, mem_univ, true_and] using h

end Address

#print axioms Address.restriction_bound
#print axioms Address.avoid_many
#print axioms Address.design_exists
