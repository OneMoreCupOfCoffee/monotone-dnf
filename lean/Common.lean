import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Finite address and payload spaces. The entries of a row are in distinct blocks. -/
namespace Address
open Finset

abbrev Idx (r : ℕ) := Fin (8*r)
abbrev Col (b : ℕ) := Fin b
abbrev Bit (r b : ℕ) := Idx r × Col b
abbrev Row (r b : ℕ) := Idx r → Col b
abbrev Addr (r : ℕ) := Finset (Fin (4*r))
abbrev Design (r b : ℕ) := Addr r → Row r b

def hits {r b : ℕ} (f : Row r b) (Q : Finset (Bit r b)) :=
  (Finset.univ.filter fun i => (i, f i) ∈ Q).card

def Good {r b : ℕ} (F : Design r b) : Prop :=
  ∀ Q : Finset (Bit r b), 65536 * Q.card ≤ 8*r*b →
    (Finset.univ.filter (fun a : Addr r => r ≤ hits (F a) Q)).card ≤ 8*r*b

end Address
