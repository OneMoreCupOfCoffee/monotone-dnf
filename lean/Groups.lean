import Model

/-!
Partition the payload positions into rectangles. Each rectangle uses only
`r/2` of the row indices, so a row has at most `r/2` entries inside it even
if the column choices are adversarial.
-/

namespace Address
open Finset

private theorem chunks (α : Type*) [Fintype α] [DecidableEq α] (p q : ℕ)
    (h : Fintype.card α = p*q) :
    ∃ A : Fin p → Finset α, (∀ i, (A i).card = q) ∧ (∀ x, ∃! i, x ∈ A i) := by
  let e : α ≃ Fin p × Fin q := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h])
  let A := fun i : Fin p => univ.image fun j : Fin q => e.symm (i, j)
  refine ⟨A, ?_, ?_⟩
  · intro i
    have hinj : Function.Injective (fun j : Fin q => e.symm (i, j)) :=
      fun _ _ he => congrArg Prod.snd (e.symm.injective he)
    unfold A
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro x
    refine ⟨(e x).1, mem_image.mpr ⟨(e x).2, mem_univ _, ?_⟩, ?_⟩
    · exact e.symm_apply_apply x
    · intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      rw [e.apply_symm_apply]

/-- There are `b` disjoint groups of `8*r` payload positions. Every group
consists of `r/2` complete blocks of sixteen columns, one block per index. -/
theorem groups_exist (r b : ℕ) (_hr : 16 ≤ r) (_hb : 16 ≤ b)
    (dr : 16 ∣ r) (db : 16 ∣ b) :
    ∃ G : Fin b → Finset (Bit r b), (∀ i, (G i).card = 8*r) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧ (∀ x, ∃ i, x ∈ G i) ∧
      ∀ (f : Row r b) i, 2 * hits f (G i) ≤ r := by
  -- The two divisibility hypotheses suffice for the partition itself.
  obtain ⟨I, hI, uI⟩ := chunks (Idx r) 16 (r/2) (by rw [Fintype.card_fin]; omega)
  obtain ⟨C, hC, uC⟩ := chunks (Col b) (b/16) 16 (by rw [Fintype.card_fin]; omega)
  let e : Fin b ≃ Fin 16 × Fin (b/16) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega)
  let G := fun i : Fin b => I (e i).1 ×ˢ C (e i).2
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold G
    rw [card_product, hI, hC]
    omega
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hi, ci⟩ := mem_product.mp hxi
    obtain ⟨hj, cj⟩ := mem_product.mp hxj
    exact hij (e.injective (Prod.ext ((uI x.1).unique hi hj) ((uC x.2).unique ci cj)))
  · intro x
    obtain ⟨a, ha, _⟩ := uI x.1
    obtain ⟨c, hc, _⟩ := uC x.2
    refine ⟨e.symm (a, c), ?_⟩
    unfold G
    rw [e.apply_symm_apply]
    exact mem_product.mpr ⟨ha, hc⟩
  · intro f i
    have h : hits f (G i) ≤ (I (e i).1).card := by
      apply card_le_card
      intro j hj
      exact (mem_product.mp (mem_filter.mp hj).2).1
    rw [hI] at h
    omega

end Address

#print axioms Address.groups_exist
