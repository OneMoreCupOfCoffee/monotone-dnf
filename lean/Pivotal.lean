import Selectors
import Charge

/-!
A bit of a lightly exposed group remains relevant. Two completions of the
observed answers disagree on the function and differ only at that bit.
-/
namespace Address
open Finset
variable {r b m : ℕ}

def guarded (F : Design r b) (G : Fin b → Finset (Bit r b)) (S : Addr r)
    (X : Finset (Bit r b)) : Prop :=
  accepts F S X ∨ (2*r ≤ S.card ∧ ∃ i, 7*r ≤ (G i ∩ X).card)

def pivotal (f : Addr r → Finset (Bit r b) → Prop) (S : Addr r)
    (X U : Finset (Bit r b)) (x : Bit r b) : Prop :=
  ∃ Y : Finset (Bit r b), (∀ y ∈ U, y ∈ X ↔ y ∈ Y) ∧
    x ∉ Y ∧ ¬ f S Y ∧ f S (insert x Y)

/-- Keep the observed ones, then add unexposed ones in D up to one short of
the threshold. The distinguished bit remains zero. -/
private theorem complete_group {α : Type} [DecidableEq α] {D U X : Finset α}
    {x : α} (_hr : 16 ≤ r) (sz : D.card = 8*r) (little : (D ∩ U).card < r)
    (xD : x ∈ D) (xU : x ∉ U) :
    ∃ Y : Finset α, (∀ y ∈ U, y ∈ X ↔ y ∈ Y) ∧ x ∉ Y ∧
      Y ⊆ (X ∩ U) ∪ D ∧ (D ∩ Y).card + 1 = 7*r := by
  let B := X ∩ U
  have room : 7*r - 1 - (D ∩ B).card ≤ (D \ insert x U).card := by
    have e := card_sdiff_add_card_inter D (insert x U)
    have hx : x ∉ D ∩ U := fun h => xU (mem_inter.mp h).2
    rw [inter_insert_of_mem xD, card_insert_of_notMem hx] at e
    omega
  obtain ⟨L, hL, nL⟩ := exists_subset_card_eq room
  have inside : L ⊆ D := hL.trans sdiff_subset
  have fresh {y} (hy : y ∈ L) : y ∉ insert x U := (mem_sdiff.mp (hL hy)).2
  refine ⟨B ∪ L, ?_, ?_, union_subset_union Subset.rfl inside, ?_⟩
  · intro y hy
    have no : y ∉ L := fun h => fresh h (mem_insert_of_mem hy)
    simp [B, hy, no]
  · have no : x ∉ L := fun h => fresh h (mem_insert_self _ _)
    simp [B, xU, no]
  · have sep : Disjoint (D ∩ B) L := by
      refine disjoint_left.mpr fun y hy h => fresh h (mem_insert_of_mem ?_)
      exact (mem_inter.mp (mem_inter.mp hy).2).2
    have c : (D ∩ B).card ≤ (D ∩ U).card :=
      card_le_card (inter_subset_inter Subset.rfl inter_subset_right)
    rw [inter_union_distrib_left, inter_eq_right.mpr inside, card_union_of_disjoint sep]
    omega

/-- The distinguishing completion fits the observed answers. It cannot
satisfy any core row, and all other groups remain below threshold. -/
theorem pivot {F : Design r b} {G : Fin b → Finset (Bit r b)}
    {S : Addr r} {X U E : Finset (Bit r b)} {Q : Fin m → Finset (Bit r b)}
    (hr : 16 ≤ r) (sz : ∀ i, (G i).card = 8*r)
    (disj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (sparse : ∀ f : Row r b, ∀ i, 2 * hits f (G i) ≤ r)
    (hs : clean F Q S) (hx : ∀ i, (G i ∩ X).card < 7*r)
    (j : Fin m) (hU : U ⊆ Q j ∪ E) (hE : 2 * E.card ≤ r)
    (i : Fin b) (little : (G i ∩ U).card < r)
    (x : Bit r b) (xG : x ∈ G i) (xU : x ∉ U) :
    pivotal (guarded F G) S X U x := by
  obtain ⟨Y, agree, xY, hY, near⟩ :=
    complete_group (X := X) hr (sz i) little xG xU
  refine ⟨Y, agree, xY, ?_, Or.inr ⟨hs.1, i, ?_⟩⟩
  · rintro (⟨a, ha, sub, hit⟩ | ⟨_, k, hk⟩)
    · have cap : Y ⊆ Q j ∪ E ∪ G i :=
        hY.trans (union_subset_union (inter_subset_right.trans hU) Subset.rfl)
      have h₁ := hs.2 a ha sub j
      have h₂ := hits_card (F a) E
      have h₃ := sparse (F a) i
      have h₄ := hits_union (F a) (Q j) E
      have h₅ := hit.trans ((hits_mono _ cap).trans (hits_union _ _ _))
      omega
    · by_cases eq : k = i
      · subst k
        omega
      have h : G k ∩ Y ⊆ G k ∩ X := by
        intro y hy
        obtain ⟨hyk, hyY⟩ := mem_inter.mp hy
        refine mem_inter.mpr ⟨hyk, ?_⟩
        rcases mem_union.mp (hY hyY) with hyB | hyi
        · exact (mem_inter.mp hyB).1
        · exact False.elim (disjoint_left.mp (disj k i eq) hyk hyi)
      exact (Nat.not_le_of_lt (hx k)) (hk.trans (card_le_card h))
  · have no : x ∉ G i ∩ Y := fun h => xY (mem_inter.mp h).2
    rw [inter_insert_of_mem xG, card_insert_of_notMem no, near]

end Address

#print axioms Address.pivot
