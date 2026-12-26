module

public import Mathlib

@[expose] public section

open Filter MeasureTheory
open scoped Pointwise

noncomputable def distToNearestInt (x : ℝ) : ℝ := |x - round x|

namespace Set

variable {M : Type*} [CommMonoid M] {A : Set M} {m n : ℕ}

@[to_additive]
def IsAsymptoticMulBasisOfOrder (A : Set M) (n : ℕ) : Prop :=
  ∀ᶠ a in cofinite, a ∈ A ^ n

end Set

namespace Erdos1147

def recurrenceSet (α : ℝ) (ε : ℕ → ℝ) : Set ℕ :=
  {n | 1 ≤ n ∧ distToNearestInt (α * n ^ 2) < ε n}

theorem erdos_1147.variants.almost_every : ∀ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) →
    ∀ᵐ α : ℝ, 0 < α → ¬ (recurrenceSet α ε).IsAsymptoticAddBasisOfOrder 2 := by
  sorry

end Erdos1147
