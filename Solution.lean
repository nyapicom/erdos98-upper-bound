module

public import Erdos98UpperBound

/-!
# Proof of the statement in `Challenge.lean`
-/

public section

namespace Erdos98UpperBound

/-- Erdős Problem 98 (`variants.upper_bound`): `h(n) < n * exp(c * √(log n))` eventually for some
`c > 0` (proved with `c = 10`). -/
theorem erdos_98_upper_bound :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (h n : ℝ) < (n : ℝ) * Real.exp (c * Real.sqrt (Real.log (n : ℝ))) :=
  erdos_98_upper_bound_proof

end Erdos98UpperBound
