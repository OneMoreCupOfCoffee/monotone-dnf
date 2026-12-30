import Payload

/-! A single menu of prefixes has to serve every selector input. At least
one fourth of those inputs activate a label but leave *all* active labels
with fewer than r positions exposed in each member of the menu. -/

namespace Address
open Finset

def clean {r b m : ℕ} (F : Design r b) (Q : Fin m → Finset (Bit r b)) (S : Addr r) : Prop :=
  2*r ≤ S.card ∧ ∀ a : Addr r, 2*r ≤ a.card → a ⊆ S → ∀ j : Fin m, hits (F a) (Q j) < r

instance cleanDecidable {r b m : ℕ} (F : Design r b) (Q : Fin m → Finset (Bit r b)) :
    DecidablePred (clean F Q) := by
  intro S
  unfold clean
  infer_instance

/-- Pairing each selector input with its complement counts the upper half. -/
private theorem upper_half (r : ℕ) :
    Fintype.card (Addr r) ≤ 2 * (univ.filter fun S : Addr r => 2*r ≤ S.card).card := by
  let T := univ.filter fun S : Addr r => 2*r ≤ S.card
  have cover : univ ⊆ T ∪ T.image (fun S : Addr r => Sᶜ) := by
    intro S _
    by_cases hs : 2*r ≤ S.card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ S, hs⟩)
    have hc := card_add_card_compl S
    rw [Fintype.card_fin] at hc
    exact mem_union_right _ (mem_image.mpr
      ⟨Sᶜ, mem_filter.mpr ⟨mem_univ _, by omega⟩, compl_compl S⟩)
  rw [← card_univ, two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

private theorem address_count (r : ℕ) :
    Fintype.card (Addr r) = 2^(2*r) * 2^(2*r) := by
  rw [Fintype.card_finset, Fintype.card_fin, ← pow_add, show 2*r+2*r = 4*r by omega]

/-- Each label with at least 2r selector requirements is active on at most
2^(2r) selector inputs. -/
private theorem active_count {r : ℕ} (a : Addr r) (ha : 2*r ≤ a.card) :
    (univ.filter (fun S : Addr r => a ⊆ S)).card ≤ 2^(2*r) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ)^(2*r) by exact Nat.pow_pos (by decide))
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)).trans_eq
    ((supersets a).trans (address_count r))

/-- The quantifier over prefixes is inside the property of a single selector
input. Thus even choosing the menu index after learning the selectors cannot
escape this lower bound. -/
theorem clean_count {r b m : ℕ} (F : Design r b) (Q : Fin m → Finset (Bit r b))
    (hg : Good F) (hq : ∀ j, 65536 * (Q j).card ≤ 8*r*b)
    (hm : 4 * m * (8*r*b) ≤ 2^(2*r)) :
    Fintype.card (Addr r) ≤ 4 * (univ.filter (clean F Q)).card := by
  let T := univ.filter fun S : Addr r => 2*r ≤ S.card
  let E := fun j => univ.filter fun a : Addr r => r ≤ hits (F a) (Q j)
  let B := (univ.biUnion E) ∩ T
  let U := fun a : Addr r => univ.filter fun S : Addr r => a ⊆ S
  have size : B.card ≤ m * (8*r*b) := by
    calc
      B.card ≤ (univ.biUnion E).card := card_le_card inter_subset_left
      _ ≤ ∑ j, (E j).card := card_biUnion_le
      _ ≤ ∑ _j : Fin m, 8*r*b := sum_le_sum fun j _ => hg _ (hq j)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have lost : 4 * (B.biUnion U).card ≤ Fintype.card (Addr r) := by
    have count : (B.biUnion U).card ≤ B.card * 2^(2*r) := by
      refine card_biUnion_le.trans ?_
      have h : ∑ a ∈ B, (U a).card ≤ ∑ _a ∈ B, 2^(2*r) := by
        exact sum_le_sum fun a ha => active_count a (mem_filter.mp (mem_inter.mp ha).2).2
      rwa [sum_const, nsmul_eq_mul, Nat.cast_id] at h
    rw [address_count]
    refine (Nat.mul_le_mul_left 4 count).trans ?_
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [mul_assoc] at hm
    exact (Nat.mul_le_mul_left _ size).trans hm
  have cover : T ⊆ univ.filter (clean F Q) ∪ B.biUnion U := by
    intro S hS
    apply mem_union.mpr
    by_cases hs : S ∈ B.biUnion U
    · exact Or.inr hs
    left
    refine mem_filter.mpr ⟨mem_univ S, (mem_filter.mp hS).2, ?_⟩
    intro a ha has j
    apply lt_of_not_ge
    intro h
    have he : a ∈ E j := mem_filter.mpr ⟨mem_univ _, h⟩
    have hb : a ∈ B := mem_inter.mpr ⟨mem_biUnion.mpr ⟨j, mem_univ _, he⟩,
      mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    exact hs (mem_biUnion.mpr ⟨a, hb, mem_filter.mpr ⟨mem_univ _, has⟩⟩)
  have h1 : Fintype.card (Addr r) ≤ 2 * T.card := upper_half r
  have h2 := (card_le_card cover).trans (card_union_le _ _)
  omega

end Address

#print axioms Address.clean_count
