import Common

/-!
Exact counting on the two fair cubes. For the payload estimate, a zero in a
specified row gets weight two, and every other bit value gets weight one.
-/
namespace Address
open Finset

/-- The number of fair inputs containing a prescribed set of ones. -/
theorem supersets {α : Type} [DecidableEq α] [Fintype α] (S : Finset α) :
    2^S.card * (univ.filter (fun X : Finset α => S ⊆ X)).card =
      Fintype.card (Finset α) := by
  have c : (univ.filter (fun X : Finset α => S ⊆ X)).card = Sᶜ.powerset.card := by
    refine card_bij' (fun X _ => Xᶜ) (fun Y _ => Yᶜ) ?_ ?_ ?_ ?_
    · intro X hX
      exact mem_powerset.mpr (compl_subset_compl.mpr (mem_filter.mp hX).2)
    · intro Y hY
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa using compl_subset_compl.mpr (mem_powerset.mp hY)
    · intro X _
      exact compl_compl X
    · intro Y _
      exact compl_compl Y
  rw [c, card_powerset, ← pow_add, card_add_card_compl, Fintype.card_finset]

/-- The generating function of the number of zeros on the chosen coordinates. -/
theorem zero_weight {α : Type} [DecidableEq α] [Fintype α] (S : Finset α) :
    (∑ X : Finset α, 2 ^ (S \ X).card) = (3 : ℕ)^S.card * 2^Sᶜ.card := by
  let w : α → ℕ := fun x => if x ∈ S then 2 else 1
  have W (X : Finset α) :
      (∏ x ∈ univ \ X, w x) = 2 ^ (S \ X).card := by
    have eq : ((univ \ X).filter fun x => x ∈ S) = S \ X := by
      ext x
      simp [and_comm]
    unfold w
    rw [prod_ite, eq, prod_const, prod_const_one, mul_one]
  have P : (∏ x, (1 + w x)) = 3^S.card * 2^Sᶜ.card := by
    have val (x : α) : 1 + w x = if x ∈ S then 3 else 2 := by
      unfold w
      split <;> rfl
    have eq : (univ.filter fun x => x ∉ S) = Sᶜ := by ext; simp
    simp_rw [val]
    rw [prod_ite, eq, prod_const, prod_const]
    simp
  rw [← P, prod_add (fun _ => 1) w univ, powerset_univ]
  simp only [prod_const_one, one_mul, W]

/-- Each row uses one distinct payload position in each of 8r blocks. The
proportion of inputs with fewer than 2r ones in these positions is at most
2^(-r), independently of the choice of row and the number of columns. -/
theorem payload_tail (r b : ℕ) (_hr : 16 ≤ r) (f : Row r b) :
    2^r * (univ.filter (fun X : Finset (Bit r b) => hits f X < 2*r)).card ≤
      Fintype.card (Finset (Bit r b)) := by
  let g : Idx r → Bit r b := fun i => (i, f i)
  have inj : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  let S := univ.image g
  have cS : S.card = 8*r := by
    rw [show S = univ.image g from rfl, card_image_of_injective _ inj, card_univ,
      Fintype.card_fin]
  have inter (X : Finset (Bit r b)) : (S ∩ X).card = hits f X := by
    have eq : S ∩ X = (univ.filter (fun i => g i ∈ X)).image g := by
      ext x
      simp only [S, mem_inter, mem_image, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨⟨i, hi⟩, hx⟩ => ⟨i, hi.symm ▸ hx, hi⟩,
        fun ⟨i, hx, hi⟩ => ⟨⟨i, hi⟩, hi ▸ hx⟩⟩
    rw [eq, card_image_of_injective _ inj]
    rfl
  let bad := univ.filter (fun X : Finset (Bit r b) => hits f X < 2*r)
  have bound : 2^(6*r) * bad.card ≤ (3 : ℕ)^S.card * 2^Sᶜ.card := by
    rw [← zero_weight]
    calc
      2^(6*r) * bad.card = ∑ _X ∈ bad, (2 : ℕ)^(6*r) := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ ∑ X ∈ bad, (2 : ℕ) ^ (S \ X).card := by
        refine sum_le_sum fun X hX => Nat.pow_le_pow_right (by decide) ?_
        have h := (mem_filter.mp hX).2
        have e := card_sdiff_add_card_inter S X
        rw [inter, cS] at e
        omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have rate : (2 : ℕ)^r * 3^(8*r) ≤ 2^(6*r) * 2^(8*r) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ)^(6*r) by exact Nat.pow_pos (by decide))
  rw [Fintype.card_finset, ← card_add_card_compl S, pow_add, cS]
  rw [cS] at bound
  calc
    2^(6*r) * (2^r * bad.card) = 2^r * (2^(6*r) * bad.card) := by rw [mul_left_comm]
    _ ≤ 2^r * (3^(8*r) * 2^Sᶜ.card) := Nat.mul_le_mul_left _ bound
    _ = 2^r * 3^(8*r) * 2^Sᶜ.card := by rw [mul_assoc]
    _ ≤ 2^(6*r) * 2^(8*r) * 2^Sᶜ.card := Nat.mul_le_mul_right _ rate
    _ = _ := by rw [mul_assoc]

end Address

#print axioms Address.supersets
#print axioms Address.zero_weight
#print axioms Address.payload_tail
