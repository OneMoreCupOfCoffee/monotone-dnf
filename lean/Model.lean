import Common

/-! Two independent uniform cubes. A bit is one exactly when its index belongs
to the corresponding set. Costs are summed before dividing by the common mass. -/
namespace Address
open Finset

def accepts {r b : ℕ} (F : Design r b) (S : Addr r) (X : Finset (Bit r b)) : Prop :=
  ∃ a : Addr r, 2*r ≤ a.card ∧ a ⊆ S ∧ 2*r ≤ hits (F a) X

def total {r b : ℕ} (C : Addr r → Finset (Bit r b) → ℕ) := ∑ S, ∑ X, C S X

def mass (r b : ℕ) := Fintype.card (Addr r) * Fintype.card (Finset (Bit r b))

end Address
