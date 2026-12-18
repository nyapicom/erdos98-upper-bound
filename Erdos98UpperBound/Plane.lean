module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Planar geometry helpers

Coordinate squared Euclidean distance, 2D orientation determinant `planeOrient` (vanishing on
collinear triples), and the 3×3 lifted paraboloid determinant `det3` (vanishing on cospherical
quadruples) in `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

namespace Erdos98UpperBound.PlaneGeom

/-- Squared Euclidean distance in `ℝ²` written in coordinates. -/
theorem dist_sq_plane_eq (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Signed area determinant `(b - a) × (c - a)` for three points in `ℝ²`. -/
def planeOrient (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Three collinear points in `ℝ²` have zero orientation determinant `planeOrient`. -/
theorem planeOrient_eq_zero_of_collinear {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    planeOrient a b c = 0 := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)] at h
  rcases h with ⟨v, hv⟩
  rcases hv b (by simp) with ⟨rb, rfl⟩
  rcases hv c (by simp) with ⟨rc, rfl⟩
  simp [planeOrient, vadd_eq_add]
  ring

/-- The 3×3 determinant of rows `(x1, y1, z1)`, `(x2, y2, z2)`, `(x3, y3, z3)`. -/
def det3 (x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℝ) : ℝ :=
  x1 * (y2 * z3 - y3 * z2) - y1 * (x2 * z3 - x3 * z2) + z1 * (x2 * y3 - x3 * y2)

/-- Four cospherical points in `ℝ²` have zero lifted paraboloid 3×3 determinant `det3`. -/
theorem det3_eq_zero_of_cospherical {a b c e : EuclideanSpace ℝ (Fin 2)}
    (h : EuclideanGeometry.Cospherical ({a, b, c, e} : Set (EuclideanSpace ℝ (Fin 2)))) :
    det3
      (b.ofLp 0 - a.ofLp 0) (b.ofLp 1 - a.ofLp 1)
        ((b.ofLp 0 - a.ofLp 0) ^ 2 + (b.ofLp 1 - a.ofLp 1) ^ 2)
      (c.ofLp 0 - a.ofLp 0) (c.ofLp 1 - a.ofLp 1)
        ((c.ofLp 0 - a.ofLp 0) ^ 2 + (c.ofLp 1 - a.ofLp 1) ^ 2)
      (e.ofLp 0 - a.ofLp 0) (e.ofLp 1 - a.ofLp 1)
        ((e.ofLp 0 - a.ofLp 0) ^ 2 + (e.ofLp 1 - a.ofLp 1) ^ 2) = 0 := by
  rw [EuclideanGeometry.cospherical_def] at h
  rcases h with ⟨o, r, ho⟩
  have hsq (p : EuclideanSpace ℝ (Fin 2))
      (hp : p ∈ ({a, b, c, e} : Set (EuclideanSpace ℝ (Fin 2)))) :
      (p.ofLp 0 - a.ofLp 0) ^ 2 + (p.ofLp 1 - a.ofLp 1) ^ 2 =
        2 * (o.ofLp 0 - a.ofLp 0) * (p.ofLp 0 - a.ofLp 0) +
          2 * (o.ofLp 1 - a.ofLp 1) * (p.ofLp 1 - a.ofLp 1) := by
    have hpa : dist p o ^ 2 = dist a o ^ 2 := by
      rw [ho p hp, ho a (by simp)]
    rw [dist_sq_plane_eq, dist_sq_plane_eq] at hpa
    linear_combination hpa
  rw [hsq b (by simp), hsq c (by simp), hsq e (by simp)]
  simp only [det3]
  ring

end Erdos98UpperBound.PlaneGeom
