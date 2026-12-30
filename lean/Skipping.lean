import Early
import Pivotal
import ShieldTail
import Adaptive

/-!
An order scans each payload position once. A position must be paid for
whenever two completions of the earlier observations can differ only there
and have different answers. The set of exceptions is paid for once up front.
The selector bits are free. The order and exceptions may depend on the input.
-/
namespace Address
open Finset
variable {r b m : ℕ}

def scans (f : Addr r → Finset (Bit r b) → Prop)
    (o : Fin m → ℕ → Bit r b) (C : Addr r → Finset (Bit r b) → ℕ) : Prop :=
  (∀ j, Set.InjOn (o j) ↑(range (8*r*b))) ∧
  ∀ S X, ∃ j : Fin m, ∃ E : Finset (Bit r b), ∃ paid : Finset ℕ,
    2 * E.card ≤ r ∧ E.card + paid.card ≤ C S X ∧
    ∀ k < 8*r*b, o j k ∉ E →
      pivotal f S X (front (o j) k ∪ E) (o j k) → k ∈ paid

theorem guarded_valid (F : Design r b) (G : Fin b → Finset (Bit r b)) :
    (adaptivePlan F).Valid (guarded F G) := by
  refine adaptive_valid_of F _ ?_ ?_
  · rintro S X hs (⟨a, ha, hsub, _⟩ | ⟨hS, _⟩)
    · exact Nat.not_le_of_lt hs (ha.trans (card_le_card hsub))
    · omega
  · exact fun S X hs hh => Or.inl ⟨S, hs, Subset.rfl, hh⟩

theorem scan_bound (F : Design r b) (G : Fin b → Finset (Bit r b))
    (hr : 16 ≤ r) (hb : b ≤ 2^r) (hn : 65536 ≤ 8*r*b)
    (hg : Good F) (sz : ∀ i, (G i).card = 8*r)
    (disj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (cover : ∀ x, ∃ i, x ∈ G i) (sparse : ∀ f : Row r b, ∀ i, 2 * hits f (G i) ≤ r)
    (hm : 4 * m * (8*r*b) ≤ 2^(2*r)) (o : Fin m → ℕ → Bit r b)
    (C : Addr r → Finset (Bit r b) → ℕ) (hc : scans (guarded F G) o C) :
    8*r*b * mass r b ≤ 8 * (16 * 65536) * total C := by
  let t := 8*r*b / 65536
  let Q := fun j => front (o j) t
  let P := univ.filter fun X : Finset (Bit r b) => ¬ ∃ i, 7*r ≤ (G i ∩ X).card
  have hq (j : Fin m) : 65536 * (Q j).card ≤ 8*r*b := by
    have small : (Q j).card ≤ t := card_image_le.trans_eq (card_range t)
    unfold t at small
    omega
  have hp : Fintype.card (Finset (Bit r b)) ≤ 2 * P.card := by
    have bd := shield_tail r b hr hb G sz
    have split := card_filter_add_card_filter_not (s := univ)
        (fun X : Finset (Bit r b) => ∃ i, 7*r ≤ (G i ∩ X).card)
    rw [card_univ] at split
    unfold P
    omega
  refine charge C _ (fun _ => P) _ _ (clean_count F Q hg hq hm) (fun _ _ => hp) ?_
  intro S hS X hX
  have hs := (mem_filter.mp hS).2
  have hx : ∀ i, (G i ∩ X).card < 7*r := by
    intro i
    exact Nat.lt_of_not_ge fun hh => (mem_filter.mp hX).2 ⟨i, hh⟩
  obtain ⟨j,E,B,he,bc,full⟩ := hc.2 S X
  have ht : t ≤ 8*r*b := Nat.div_le_self _ _
  have inj : Set.InjOn (o j) ↑(range t) :=
    (hc.1 j).mono (by intro k hk; exact range_mono ht hk)
  have low : t ≤ 8 * (E.card + B.card) := by
    refine early G sz disj cover (o j) t inj E he B ?_
    intro k hk hE i hi hl
    have sub : front (o j) k ∪ E ⊆ Q j ∪ E :=
      union_subset_union (image_mono _ (range_mono hk.le)) Subset.rfl
    have fresh : o j k ∉ front (o j) k ∪ E := by
      intro h
      obtain ⟨p,hp,eq⟩ := mem_image.mp ((mem_union.mp h).resolve_right hE)
      have lt := mem_range.mp hp
      exact lt.ne (inj (mem_range.mpr (lt.trans hk)) (mem_range.mpr hk) eq)
    exact full k (hk.trans_le ht) hE (pivot hr sz disj sparse hs hx j sub he i hl _ hi fresh)
  unfold t at low
  omega

end Address

#print axioms Address.guarded_valid
#print axioms Address.scan_bound
