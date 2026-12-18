module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Erdős Problem 98 (`variants.upper_bound`): upper bound on distinct distances in general position

Let `h(n)` be the minimum number of distinct distances determined by `n` points in `ℝ²` in general
position (no three collinear, no four concyclic). There exists a constant `c > 0` such that
eventually `h(n) < n * exp(c * √(log n))`.

The statement is `Erdos98.erdos_98.variants.upper_bound` of google-deepmind/formal-conjectures,
with that repository's `Set.Triplewise`, `NonTrilinear`, `NoFourConcyclic`, `InGeneralPosition`,
`distanceSet`, `distinctDistances`, `h`, and notation `ℝ²` repeated below so that it depends on
Mathlib only.
-/

@[expose] public section

/-- The plane `ℝ²` (notation of formal-conjectures, `FormalConjecturesForMathlib/Geometry/2d.lean`). -/
scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos98UpperBound

open scoped EuclideanGeometry

/-- A ternary relation `r` holds triplewise on a set `s` (from
`FormalConjecturesForMathlib/Data/Set/Triplewise.lean`, `Set.Triplewise`). -/
def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

/-- We say a subset `A` of points in the plane is non-trilinear if it contains no three points
that lie on the same line (from `FormalConjecturesForMathlib/Geometry/2d.lean`). -/
def NonTrilinear {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A : Set P) : Prop :=
  Triplewise A (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

/-- `NoFourConcyclic X` means that no four distinct points of `X` lie on a common circle
(from `FormalConjecturesForMathlib/Geometry/2d.lean`). -/
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬ EuclideanGeometry.Cospherical T

/-- A collection of points in `ℝ²` is in general position if no three are collinear and no four
lie on a circle (from `FormalConjecturesForMathlib/Geometry/2d.lean`). -/
def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

/-- The set of distances determined by a finite set of points in a metric space
(from `FormalConjecturesForMathlib/Geometry/Metric.lean`). -/
noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/-- The number of distinct distances determined by a finite set of points in a metric space
(from `FormalConjecturesForMathlib/Geometry/Metric.lean`). -/
noncomputable def distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  (distanceSet points).card

/-- `h(n)` is the minimum number of distinct distances determined by any `n`-point set in `ℝ²`
in general position (no three collinear, no four cocyclic), from
`FormalConjectures/ErdosProblems/98.lean`. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ points : Finset ℝ², points.card = n ∧
    InGeneralPosition points ∧ k = distinctDistances points}

/--
Erdős, Füredi, Pach, and Ruzsa [EFPR93] proved that `h(n) < n * exp(c * √(log n))` for some
constant `c > 0` and all sufficiently large `n`.

[EFPR93] Erdős, P., Füredi, Z., Pach, J., and Ruzsa, I. Z., _The grid revisited_.
Discrete Math. 111 (1993), 189–196.
-/
theorem erdos_98_upper_bound :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (h n : ℝ) < (n : ℝ) * Real.exp (c * Real.sqrt (Real.log (n : ℝ))) := by
  sorry

end Erdos98UpperBound
