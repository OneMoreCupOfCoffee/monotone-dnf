import Model
import Selectors
import Charge

/-! Lower bound for paid prefixes from a menu. Each input may choose a
different order and up to r additional positions. The choice may use the
entire input, but the chosen answers must certify the verdict. -/

namespace Address
open Finset

/-- Payload positions inspected by a prefix of length t, allowing repetitions. -/
def front {r b : ℕ} (o : ℕ → Bit r b) (t : ℕ) := (range t).image o

/-- The full selector input is given. For each payload, some paid prefix
together with at most r further positions must determine the answer. -/
def certifies {r b m : ℕ} (f : Addr r → Finset (Bit r b) → Prop)
    (o : Fin m → ℕ → Bit r b) (C : Addr r → Finset (Bit r b) → ℕ) : Prop :=
  ∀ S X, ∃ j : Fin m, ∃ E : Finset (Bit r b), E.card ≤ r ∧
    ∀ Y : Finset (Bit r b), (∀ i ∈ front (o j) (C S X) ∪ E, i ∈ X ↔ i ∈ Y) →
      (f S X ↔ f S Y)

private theorem front_small {r b : ℕ} (o : ℕ → Bit r b) (t : ℕ) :
    (front o t).card ≤ t := card_image_le.trans_eq (card_range t)

private theorem front_mono {r b : ℕ} (o : ℕ → Bit r b) {s t : ℕ} (hst : s ≤ t) :
    front o s ⊆ front o t := image_mono o (range_mono hst)

/-- On a selector input escaping the menu, setting every unobserved bit to
zero rules out all active labels. If the input's own label passes, that
completion must be excluded by the observed positions. -/
theorem required_length {r b m : ℕ} (F : Design r b)
    (o : Fin m → ℕ → Bit r b) (C : Addr r → Finset (Bit r b) → ℕ)
    (hc : certifies (accepts F) o C)
    (t : ℕ) (S : Addr r) (X : Finset (Bit r b))
    (hs : clean F (fun j => front (o j) t) S) (hx : 2*r ≤ hits (F S) X) :
    t < C S X := by
  obtain ⟨j, E, he, hd⟩ := hc S X
  let U := front (o j) (C S X) ∪ E
  have y : accepts F S (X ∩ U) := by
    have agree : ∀ i ∈ U, i ∈ X ↔ i ∈ X ∩ U := by
      intro i hi
      simp only [mem_inter, hi, and_true]
    exact (hd _ agree).mp ⟨S, hs.1, Subset.rfl, hx⟩
  obtain ⟨a, ha, hsub, hy⟩ := y
  apply lt_of_not_ge
  intro short
  have small : hits (F a) (front (o j) (C S X)) < r :=
    lt_of_le_of_lt (hits_mono (F a) (front_mono _ short)) (hs.2 a ha hsub j)
  have extra : hits (F a) E ≤ r := (hits_card _ _).trans he
  have need : 2*r ≤ hits (F a) (front (o j) (C S X)) + hits (F a) E :=
    (hy.trans (hits_mono (F a) inter_subset_right)).trans (hits_union _ _ _)
  omega

/-- The addressed row passes on at least half of the payload cube. -/
theorem passing_half {r b : ℕ} (hr : 16 ≤ r) (f : Row r b) :
    Fintype.card (Finset (Bit r b)) ≤
      2 * (univ.filter (fun X : Finset (Bit r b) => 2*r ≤ hits f X)).card := by
  have scale : 2 ≤ (2 : ℕ)^r :=
    (pow_one (2 : ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have small := (Nat.mul_le_mul_right _ scale).trans (payload_tail r b hr f)
  have whole := card_filter_add_card_filter_not
    (s := univ) (fun X : Finset (Bit r b) => hits f X < 2*r)
  simp only [not_lt, card_univ] at whole
  omega

/-- The menu lower bound counts selector inputs simultaneously for all m
prefixes. For each such input it counts the passing payloads. -/
theorem menu_bound {r b m : ℕ} (F : Design r b) (hr : 16 ≤ r) (hg : Good F)
    (hm : 4 * m * (8*r*b) ≤ 2^(2*r)) (o : Fin m → ℕ → Bit r b)
    (C : Addr r → Finset (Bit r b) → ℕ) (hc : certifies (accepts F) o C) :
    8*r*b * mass r b ≤ 8 * 65536 * total C := by
  let t := 8*r*b / 65536
  let Q := fun j => front (o j) t
  let P := fun S => univ.filter (fun X : Finset (Bit r b) => 2*r ≤ hits (F S) X)
  have hq (j : Fin m) : 65536 * (Q j).card ≤ 8*r*b := by
    refine (Nat.mul_le_mul_left 65536 (front_small (o j) t)).trans ?_
    unfold t
    omega
  refine charge C _ P _ _ (clean_count F Q hg hq hm) (fun S _ => passing_half hr (F S)) ?_
  intro S hs X hx
  have h := required_length F o C hc t S X (mem_filter.mp hs).2 (mem_filter.mp hx).2
  unfold t at h
  omega

end Address

#print axioms Address.required_length
#print axioms Address.passing_half
#print axioms Address.menu_bound
