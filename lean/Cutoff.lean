import Common

/-!
A finite decision tree may ask any binary variable at each internal node.
Each occurrence costs one, including repetitions. A single fixed prefix, or
a menu of prefixes with the choice allowed to depend on the whole input,
can cover all paths of depth at most k. The estimates below count inputs
and tests before dividing by the size of the input cube.
-/

namespace Address.Cutoff
open Finset

inductive Tree (α : Type) where
  | leaf : Bool → Tree α
  | test : α → Tree α → Tree α → Tree α

variable {α : Type} [DecidableEq α]

def eval : Tree α → Finset α → Bool
  | .leaf v, _ => v
  | .test x l h, X => if x ∈ X then eval h X else eval l X

def depth : Tree α → Finset α → ℕ
  | .leaf _, _ => 0
  | .test x l h, X => (if x ∈ X then depth h X else depth l X) + 1

def probes : Tree α → Finset α → Finset α
  | .leaf _, _ => ∅
  | .test x l h, X => insert x (if x ∈ X then probes h X else probes l X)

/-- All completions agreeing on the probes of the original run return
the same value. Extra queries are harmless. -/
theorem certify (T : Tree α) {X Y P : Finset α}
    (covered : probes T X ⊆ P) (agree : ∀ a ∈ P, a ∈ X ↔ a ∈ Y) :
    eval T X = eval T Y := by
  induction T with
  | leaf v => rfl
  | test x l h left right =>
    rw [probes, insert_subset_iff] at covered
    have eq := agree x covered.1
    by_cases hx : x ∈ X
    · rw [ite_eq_left hx] at covered
      simp only [eval, ite_eq_left hx, ite_eq_left (eq.mp hx)]
      exact right covered.2
    · have hy := mt eq.mpr hx
      rw [ite_eq_right hx] at covered
      simp only [eval, ite_eq_right hx, ite_eq_right hy]
      exact left covered.2

theorem probes_card (T : Tree α) (X : Finset α) :
    (probes T X).card ≤ depth T X := by
  induction T with
  | leaf v => simp [probes, depth]
  | test x l h left right =>
    rw [probes, depth]
    refine (card_insert_le _ _).trans ?_
    by_cases hx : x ∈ X
    · rw [ite_eq_left hx, ite_eq_left hx]
      exact Nat.succ_le_succ right
    · rw [ite_eq_right hx, ite_eq_right hx]
      exact Nat.succ_le_succ left

/-- Collect every variable occurring at an internal node of depth less than k. -/
def fixedSet : Tree α → ℕ → Finset α
  | .leaf _, _ => ∅
  | .test _ _ _, 0 => ∅
  | .test x l h, k+1 => insert x (fixedSet l k ∪ fixedSet h k)

theorem fixed_size (T : Tree α) (k : ℕ) : (fixedSet T k).card + 1 ≤ 2^k := by
  induction T generalizing k with
  | leaf v =>
    simp only [fixedSet, card_empty]
    exact Nat.one_le_pow _ _ (by decide)
  | test x l h left right =>
    cases k with
    | zero => simp [fixedSet]
    | succ k =>
      rw [fixedSet, pow_succ]
      have a := card_insert_le x (fixedSet l k ∪ fixedSet h k)
      have b := card_union_le (fixedSet l k) (fixedSet h k)
      have c := left k
      have d := right k
      omega

theorem fixed_covers (T : Tree α) (X : Finset α) (k : ℕ) (short : depth T X ≤ k) :
    probes T X ⊆ fixedSet T k := by
  induction T generalizing k with
  | leaf v => exact empty_subset _
  | test x l h left right =>
    rw [depth] at short
    cases k with
    | zero => omega
    | succ k =>
      rw [probes, fixedSet]
      apply insert_subset_insert
      by_cases hx : x ∈ X
      · rw [ite_eq_left hx] at short ⊢
        exact (right k (Nat.le_of_succ_le_succ short)).trans subset_union_right
      · rw [ite_eq_right hx] at short ⊢
        exact (left k (Nat.le_of_succ_le_succ short)).trans subset_union_left

/-- Each root-to-leaf path through depth k gives one candidate set.
Branches truncated at k may supply additional candidates. -/
def menu : Tree α → ℕ → Finset (Finset α)
  | .leaf _, _ => {∅}
  | .test _ _ _, 0 => {∅}
  | .test x l h, k+1 => ((menu l k) ∪ (menu h k)).image (insert x)

theorem menu_size (T : Tree α) (k : ℕ) : (menu T k).card ≤ 2^k := by
  induction T generalizing k with
  | leaf v =>
    simp only [menu, card_singleton]
    exact Nat.one_le_pow _ _ (by decide)
  | test x l h left right =>
    cases k with
    | zero => simp [menu]
    | succ k =>
      rw [menu, pow_succ]
      refine card_image_le.trans ((card_union_le _ _).trans ?_)
      have c := left k
      have d := right k
      omega

theorem menu_nonempty (T : Tree α) (k : ℕ) : (menu T k).Nonempty := by
  induction T generalizing k with
  | leaf v => simp [menu]
  | test x l h left _ =>
    cases k with
    | zero => simp [menu]
    | succ k =>
      obtain ⟨P, hp⟩ := left k
      rw [menu]
      exact ⟨_, mem_image_of_mem _ (mem_union_left _ hp)⟩

theorem menu_covers (T : Tree α) (X : Finset α) (k : ℕ) (short : depth T X ≤ k) :
    probes T X ∈ menu T k ∧ (probes T X).card ≤ depth T X := by
  refine ⟨?_, probes_card T X⟩
  induction T generalizing k with
  | leaf v => simp [probes, menu]
  | test x l h left right =>
    rw [depth] at short
    cases k with
    | zero => omega
    | succ k =>
      rw [probes, menu]
      apply mem_image_of_mem
      by_cases hx : x ∈ X
      · rw [ite_eq_left hx] at short ⊢
        exact mem_union_right _ (right k (Nat.le_of_succ_le_succ short))
      · rw [ite_eq_right hx] at short ⊢
        exact mem_union_left _ (left k (Nat.le_of_succ_le_succ short))

variable [Fintype α]

/-- For each input a menu member can go first, with the remaining variables
placed afterwards in any order. Either that prefix or the whole list suffices.
The choice of menu member here can depend on the input. -/
def serves (T : Tree α) (L : Finset (Finset α)) (C : Finset α → ℕ) : Prop :=
  ∀ X, ∃ P ∈ L, ∃ R : Finset α, (R = P ∨ R = univ) ∧ R.card ≤ C X ∧
    ∀ Y : Finset α, (∀ a ∈ R, a ∈ X ↔ a ∈ Y) → eval T X = eval T Y

def fixedCost (T : Tree α) (k : ℕ) (X : Finset α) : ℕ :=
  if depth T X ≤ k then (fixedSet T k).card else Fintype.card α

def menuCost (T : Tree α) (k : ℕ) (X : Finset α) : ℕ :=
  if depth T X ≤ k then (probes T X).card else Fintype.card α

theorem fixed_serves (T : Tree α) (k : ℕ) :
    serves T {fixedSet T k} (fixedCost T k) := by
  intro X
  refine ⟨_, mem_singleton_self _, ?_⟩
  unfold fixedCost
  by_cases short : depth T X ≤ k
  · rw [ite_eq_left short]
    exact ⟨_, Or.inl rfl, le_rfl, fun _ => certify T (fixed_covers T X k short)⟩
  · rw [ite_eq_right short]
    exact ⟨univ, Or.inr rfl, card_univ.le, fun _ => certify T (subset_univ _)⟩

theorem menu_serves (T : Tree α) (k : ℕ) : serves T (menu T k) (menuCost T k) := by
  intro X
  unfold menuCost
  by_cases short : depth T X ≤ k
  · rw [ite_eq_left short]
    exact ⟨_, (menu_covers T X k short).1, _, Or.inl rfl, le_rfl, fun _ => certify T Subset.rfl⟩
  · rw [ite_eq_right short]
    obtain ⟨P, hp⟩ := menu_nonempty T k
    exact ⟨P, hp, univ, Or.inr rfl, card_univ.le, fun _ => certify T (subset_univ _)⟩

/-- Count of inputs that require more than k tests in the given tree. -/
def longCount (T : Tree α) (k : ℕ) := (univ.filter fun X => k < depth T X).card

private theorem cost_split (T : Tree α) (k : ℕ) (C A : Finset α → ℕ)
    (short : ∀ X, depth T X ≤ k → C X ≤ A X)
    (long : ∀ X, k < depth T X → C X ≤ Fintype.card α) :
    (∑ X, C X) ≤ (∑ X, A X) + Fintype.card α * longCount T k := by
  calc
    (∑ X, C X) ≤ ∑ X, (A X + if k < depth T X then Fintype.card α else 0) := by
      apply sum_le_sum
      intro X _
      split
      · rename_i h
        exact (long X h).trans (Nat.le_add_left _ _)
      · rename_i h
        exact short X (Nat.le_of_not_gt h)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id,
        Nat.mul_comm, longCount]

/-- The fixed prefix costs at most 2^k on short inputs. -/
theorem fixed_bound (T : Tree α) (k : ℕ) :
    (∑ X, fixedCost T k X) ≤
      2^k * Fintype.card (Finset α) + Fintype.card α * longCount T k := by
  have a : ∀ X, depth T X ≤ k → fixedCost T k X ≤ 2^k := by
    intro X h
    rw [fixedCost, ite_eq_left h]
    have sz := fixed_size T k
    omega
  have z : ∀ X, k < depth T X → fixedCost T k X ≤ Fintype.card α := by
    intro X h
    rw [fixedCost, ite_eq_right (Nat.not_le_of_lt h)]
  have e := cost_split T k _ (fun _ => 2^k) a z
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at e
  exact e

/-- With at most 2^k candidate prefixes the short-input cost is at most
the original number of tests on that input. -/
theorem menu_bound (T : Tree α) (k : ℕ) :
    (∑ X, menuCost T k X) ≤ (∑ X, depth T X) + Fintype.card α * longCount T k := by
  refine cost_split T k _ _ ?_ ?_
  · intro X h
    rw [menuCost, ite_eq_left h]
    exact probes_card T X
  · intro X h
    rw [menuCost, ite_eq_right (Nat.not_le_of_lt h)]

theorem long_bound (T : Tree α) (k : ℕ) :
    (k+1) * longCount T k ≤ ∑ X, depth T X := by
  let L := univ.filter fun X => k < depth T X
  calc
    (k+1) * longCount T k = ∑ _X ∈ L, (k+1) := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]; rfl
    _ ≤ ∑ X ∈ L, depth T X := sum_le_sum fun _ h => Nat.succ_le_of_lt (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

end Address.Cutoff

#print axioms Address.Cutoff.certify
#print axioms Address.Cutoff.probes_card
#print axioms Address.Cutoff.fixed_size
#print axioms Address.Cutoff.fixed_covers
#print axioms Address.Cutoff.menu_size
#print axioms Address.Cutoff.menu_nonempty
#print axioms Address.Cutoff.menu_covers
#print axioms Address.Cutoff.fixed_serves
#print axioms Address.Cutoff.menu_serves
#print axioms Address.Cutoff.fixed_bound
#print axioms Address.Cutoff.menu_bound
#print axioms Address.Cutoff.long_bound
