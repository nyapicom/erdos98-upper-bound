module

public import Erdos98UpperBound.Basic
import Erdos98UpperBound.Plane
import Erdos98UpperBound.Polynomial
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop

/-!
# Proof of Erdős Problem 98 (`variants.upper_bound`)

Proves `∃ c > 0, ∀ᶠ n in atTop, (h n : ℝ) < n * Real.exp (c * √(Real.log n))` (with `c = 10`)
by projecting an `n`-point subset of a high-dimensional Behrend lattice sphere generically into `ℝ²`.
-/

open EuclideanGeometry Erdos98UpperBound.PlaneGeom Erdos98UpperBound.Poly Filter
open scoped EuclideanGeometry

namespace Erdos98UpperBound

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/- ### Section 1: Finite sets of cardinality 4 -/

/-- A set of cardinality `4` (`T.ncard = 4`) contains four pairwise distinct elements. -/
lemma exists_four_distinct_of_ncard_eq_four {α : Type*} {T : Set α} (h : T.ncard = 4) :
    ∃ p1 p2 p3 p4, p1 ∈ T ∧ p2 ∈ T ∧ p3 ∈ T ∧ p4 ∈ T ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 := by
  obtain ⟨p1, T1, hp1, rfl, h1⟩ := Set.eq_insert_of_ncard_eq_succ h
  obtain ⟨p2, T2, hp2, rfl, h2⟩ := Set.eq_insert_of_ncard_eq_succ h1
  obtain ⟨p3, T3, hp3, rfl, h3⟩ := Set.eq_insert_of_ncard_eq_succ h2
  obtain ⟨p4, T4, hp4, rfl, -⟩ := Set.eq_insert_of_ncard_eq_succ h3
  refine ⟨p1, p2, p3, p4, ?_⟩
  aesop

/- ### Section 2: Sphere non-collinearity and explicit projections `ℝ^D → ℝ²` -/

/-- Standard Euclidean dot product on `Fin D → ℝ`. -/
def dot {D : ℕ} (u v : Fin D → ℝ) : ℝ := ∑ i, u i * v i

/-- Cast a lattice vector `Fin D → ℕ` to `Fin D → ℝ`. -/
def toRealVec {D : ℕ} (a : Fin D → ℕ) : Fin D → ℝ := fun i => (a i : ℝ)

/-- Symmetry of the standard Euclidean dot product on `Fin D → ℝ`. -/
lemma dot_comm {D : ℕ} (u v : Fin D → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

/-- Left additivity of the standard Euclidean dot product. -/
lemma dot_add_left {D : ℕ} (u v w : Fin D → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of the standard Euclidean dot product. -/
lemma dot_add_right {D : ℕ} (u v w : Fin D → ℝ) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left distributivity over subtraction for the standard Euclidean dot product. -/
lemma dot_sub_left {D : ℕ} (u v w : Fin D → ℝ) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right distributivity over subtraction for the standard Euclidean dot product. -/
lemma dot_sub_right {D : ℕ} (u v w : Fin D → ℝ) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar homogeneity of the standard Euclidean dot product. -/
lemma dot_smul_left {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar homogeneity of the standard Euclidean dot product. -/
lemma dot_smul_right {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

/-- A nonzero vector `u : Fin D → ℝ` has strictly positive squared norm `dot u u`. -/
lemma dot_self_pos_of_ne_zero {D : ℕ} {u : Fin D → ℝ} (hu : u ≠ 0) : 0 < dot u u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  calc
    0 < u i * u i := mul_self_pos.mpr hi
    _ ≤ ∑ j, u j * u j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)

/-- Three distinct points on a Euclidean sphere `{x : Fin D → ℝ | dot x x = k}` have linearly
independent difference vectors `b - a` and `c - a`. -/
lemma sphere_diff_linIndep {D : ℕ} {a b c : Fin D → ℝ} {k : ℝ}
    (ha : dot a a = k) (hb : dot b b = k) (hc : dot c c = k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ α β : ℝ, (∀ i, α * (b i - a i) + β * (c i - a i) = 0) → α = 0 ∧ β = 0 := by
  intro α β h
  have hsq (x : Fin D → ℝ) (hx : dot x x = k) :
      dot (x - a) (x - a) = -2 * dot a (x - a) := by
    have h1 : dot (x - a) (x - a) = dot x x - 2 * dot a x + dot a a := by
      rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm x a]
      ring
    have h2 : dot a (x - a) = dot a x - dot a a := dot_sub_right a x a
    linarith
  by_cases hβ : β = 0
  · refine ⟨?_, hβ⟩
    obtain ⟨i, hi⟩ : ∃ i, b i - a i ≠ 0 := by
      by_contra hba
      push Not at hba
      exact hab (funext fun i => by linarith [hba i])
    have h0 := h i
    rw [hβ, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hi
  · exfalso
    set t : ℝ := -α / β
    have hca : c - a = t • (b - a) := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
      have hi := h i
      field_simp [hβ]
      linarith
    have h1 : dot (c - a) (c - a) = t ^ 2 * dot (b - a) (b - a) := by
      rw [hca, dot_smul_left, dot_smul_right]
      ring
    have h2 : dot (c - a) (c - a) = t * dot (b - a) (b - a) := by
      rw [hsq c hc, hca, dot_smul_right, hsq b hb]
      ring
    have hba_pos : 0 < dot (b - a) (b - a) :=
      dot_self_pos_of_ne_zero (sub_ne_zero.mpr hab.symm)
    have ht_eq : (t ^ 2 - t) * dot (b - a) (b - a) = 0 := by linarith
    have ht01 : t = 0 ∨ t = 1 := by
      have h0 : t ^ 2 - t = 0 := (mul_eq_zero.mp ht_eq).resolve_right (ne_of_gt hba_pos)
      have hfac : t * (t - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with ht0 | ht1
      · exact Or.inl ht0
      · exact Or.inr (by linarith)
    rcases ht01 with ht0 | ht1
    · rw [ht0, zero_smul] at hca
      exact hac (sub_eq_zero.mp hca).symm
    · rw [ht1, one_smul] at hca
      exact hbc (sub_left_inj.mp hca).symm

/-- Two linearly independent vectors `u, v : Fin D → ℝ` admit a dual pair `φ₁, φ₂` in their span,
so the residual `z - dot z φ₁ • u - dot z φ₂ • v` is orthogonal to both `u` and `v`. -/
lemma exists_dual_pair_orth {D : ℕ} {u v : Fin D → ℝ}
    (hli : ∀ α β : ℝ, (∀ i, α * u i + β * v i = 0) → α = 0 ∧ β = 0) :
    ∃ φ₁ φ₂ : Fin D → ℝ,
      dot u φ₁ = 1 ∧ dot v φ₁ = 0 ∧ dot u φ₂ = 0 ∧ dot v φ₂ = 1 ∧
      ∀ z : Fin D → ℝ,
        dot u (z - dot z φ₁ • u - dot z φ₂ • v) = 0 ∧
        dot v (z - dot z φ₁ • u - dot z φ₂ • v) = 0 := by
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h1 := (hli 1 0 (fun i => by simp [hu0])).1
    norm_num at h1
  have hu_pos : 0 < dot u u := dot_self_pos_of_ne_zero hu_ne
  set w : Fin D → ℝ := dot u u • v - dot u v • u
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hcomb : ∀ i, (-dot u v) * u i + dot u u * v i = 0 := by
      intro i
      have hi := congr_fun hw0 i
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      linarith
    have hu0 := (hli (-dot u v) (dot u u) hcomb).2
    linarith
  have hw_pos : 0 < dot w w := dot_self_pos_of_ne_zero hw_ne
  set Δ : ℝ := dot u u * dot v v - dot u v ^ 2
  have hww : dot w w = dot u u * Δ := by
    simp only [w, Δ, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
    rw [dot_comm v u]
    ring
  have hΔ_ne : Δ ≠ 0 := by
    intro hΔ0
    rw [hΔ0, mul_zero] at hww
    linarith
  refine ⟨Δ⁻¹ • (dot v v • u - dot u v • v), Δ⁻¹ • (-(dot u v) • u + dot u u • v),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dot_smul_right, dot_sub_right]
    field_simp [hΔ_ne]
    simp only [Δ]
    ring
  · simp only [dot_smul_right, dot_sub_right]
    rw [dot_comm v u]
    ring
  · simp only [dot_smul_right, dot_add_right]
    ring
  · simp only [dot_smul_right, dot_add_right]
    rw [dot_comm v u]
    field_simp [hΔ_ne]
    simp only [Δ]
    ring
  · intro z
    constructor
    · simp only [dot_sub_right, dot_smul_right, dot_add_right, dot_comm z u, dot_comm z v]
      field_simp [hΔ_ne]
      simp only [Δ]
      ring
    · simp only [dot_sub_right, dot_smul_right, dot_add_right, dot_comm z u, dot_comm z v,
        dot_comm v u]
      field_simp [hΔ_ne]
      simp only [Δ]
      ring

/-- Any two linearly independent vectors `u, v : Fin D → ℝ` admit a dual pair `φ₁, φ₂ : Fin D → ℝ`
with `dot u φ₁ = 1`, `dot v φ₁ = 0`, `dot u φ₂ = 0`, `dot v φ₂ = 1`. -/
lemma exists_dual_pair {D : ℕ} {u v : Fin D → ℝ}
    (hli : ∀ α β : ℝ, (∀ i, α * u i + β * v i = 0) → α = 0 ∧ β = 0) :
    ∃ φ₁ φ₂ : Fin D → ℝ,
      dot u φ₁ = 1 ∧ dot v φ₁ = 0 ∧ dot u φ₂ = 0 ∧ dot v φ₂ = 1 := by
  obtain ⟨φ₁, φ₂, h1, h2, h3, h4, _⟩ := exists_dual_pair_orth hli
  exact ⟨φ₁, φ₂, h1, h2, h3, h4⟩

/-- Given three distinct points `a, b, c` on a Euclidean sphere in `ℝ^D` and a fourth distinct
point `e`, there exists a linear projection `x ↦ (dot x wx, dot x wy)` to `ℝ²` with nonzero
lifted paraboloid determinant `det3`. -/
lemma exists_proj_noncocyclic {D : ℕ} {a b c e : Fin D → ℝ} {k : ℝ}
    (ha : dot a a = k) (hb : dot b b = k) (hc : dot c c = k)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ∃ wx wy : Fin D → ℝ,
      det3
        (dot (b - a) wx) (dot (b - a) wy) ((dot (b - a) wx) ^ 2 + (dot (b - a) wy) ^ 2)
        (dot (c - a) wx) (dot (c - a) wy) ((dot (c - a) wx) ^ 2 + (dot (c - a) wy) ^ 2)
        (dot (e - a) wx) (dot (e - a) wy) ((dot (e - a) wx) ^ 2 + (dot (e - a) wy) ^ 2) ≠ 0 := by
  set u : Fin D → ℝ := b - a
  set v : Fin D → ℝ := c - a
  set z : Fin D → ℝ := e - a
  have hli : ∀ α β : ℝ, (∀ i, α * u i + β * v i = 0) → α = 0 ∧ β = 0 :=
    sphere_diff_linIndep ha hb hc hab hac hbc
  obtain ⟨φ₁, φ₂, hu1, hv1, hu2, hv2, horth⟩ := exists_dual_pair_orth hli
  set p : ℝ := dot z φ₁ with hp_def
  set q : ℝ := dot z φ₂ with hq_def
  by_cases h1 : (p ^ 2 - p) + (q ^ 2 - q) = 0
  · by_cases h2 : (p ^ 2 - p) + 4 * (q ^ 2 - q) = 0
    · have hp01 : p = 0 ∨ p = 1 := by
        have hp : p * (p - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hp with hp0 | hp1
        · exact Or.inl hp0
        · exact Or.inr (by linarith)
      have hq01 : q = 0 ∨ q = 1 := by
        have hq : q * (q - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hq with hq0 | hq1
        · exact Or.inl hq0
        · exact Or.inr (by linarith)
      by_cases hpq11 : p = 1 ∧ q = 1
      · rcases hpq11 with ⟨hp1, hq1⟩
        refine ⟨φ₁ + φ₂, φ₂, ?_⟩
        simp only [dot_add_right, hu1, hv1, hu2, hv2, ← hp_def, ← hq_def, hp1, hq1, det3]
        norm_num
      · set ψ : Fin D → ℝ := z - p • u - q • v
        have hψ_ne : ψ ≠ 0 := by
          intro hψ0
          rcases hp01 with hp0 | hp1 <;> rcases hq01 with hq0 | hq1
          · simp only [ψ, hp0, hq0, zero_smul, sub_zero] at hψ0
            exact hae (sub_eq_zero.mp hψ0).symm
          · simp only [ψ, hp0, hq1, zero_smul, one_smul, sub_zero] at hψ0
            exact hce (sub_left_inj.mp (sub_eq_zero.mp hψ0)).symm
          · simp only [ψ, hp1, hq0, zero_smul, one_smul, sub_zero] at hψ0
            exact hbe (sub_left_inj.mp (sub_eq_zero.mp hψ0)).symm
          · exact hpq11 ⟨hp1, hq1⟩
        have hψ_pos : 0 < dot ψ ψ := dot_self_pos_of_ne_zero hψ_ne
        have hψ_pos_ne : dot ψ ψ ≠ 0 := ne_of_gt hψ_pos
        obtain ⟨hψu, hψv⟩ := horth z
        have hψu' : dot u ψ = 0 := hψu
        have hψv' : dot v ψ = 0 := hψv
        have hψz : dot z ψ = dot ψ ψ := by
          have h1' : dot ψ ψ = dot z ψ - p * dot u ψ - q * dot v ψ := by
            simp only [ψ, dot_sub_left, dot_smul_left]
          rw [hψu', hψv'] at h1'
          linarith
        refine ⟨φ₁ + (2 / dot ψ ψ) • ψ, φ₂, ?_⟩
        have hcancel : 2 / dot ψ ψ * dot ψ ψ = 2 := by field_simp [hψ_pos_ne]
        simp only [dot_add_right, dot_smul_right, hu1, hv1, hu2, hv2, hψu', hψv', hψz,
          ← hp_def, ← hq_def, hcancel, det3]
        rcases hp01 with hp | hp <;> rcases hq01 with hq | hq <;>
          simp [hp, hq] <;> norm_num
    · refine ⟨φ₁, (2 : ℝ) • φ₂, ?_⟩
      simp only [dot_smul_right, hu1, hv1, hu2, hv2, ← hp_def, ← hq_def, det3]
      intro hzero
      exact h2 (by linarith)
  · refine ⟨φ₁, φ₂, ?_⟩
    simp only [hu1, hv1, hu2, hv2, ← hp_def, ← hq_def, det3]
    intro hzero
    exact h1 (by linarith)

/- ### Section 3: Generic projection via `MvPolynomial.funext` and distance bound -/

/-- Linear projection of a lattice point `a : Fin D → ℕ` into `ℝ²` determined by
weights `w : Fin 2 × Fin D → ℝ`. -/
noncomputable def projVec {D : ℕ} (w : Fin 2 × Fin D → ℝ) (a : Fin D → ℕ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![∑ i, (a i : ℝ) * w (0, i), ∑ i, (a i : ℝ) * w (1, i)]

/-- First coordinate of `projVec w a` expressed as a dot product. -/
lemma projVec_ofLp_zero {D : ℕ} (w : Fin 2 × Fin D → ℝ) (a : Fin D → ℕ) :
    (projVec w a).ofLp 0 = dot (toRealVec a) (fun i => w (0, i)) := by
  simp [projVec, dot, toRealVec]

/-- Second coordinate of `projVec w a` expressed as a dot product. -/
lemma projVec_ofLp_one {D : ℕ} (w : Fin 2 × Fin D → ℝ) (a : Fin D → ℕ) :
    (projVec w a).ofLp 1 = dot (toRealVec a) (fun i => w (1, i)) := by
  simp [projVec, dot, toRealVec]

/-- Linear polynomial in projection weights `w : Fin 2 × Fin D → ℝ` evaluating to
`dot c (fun i => w (k, i))`. -/
noncomputable def linPoly {D : ℕ} (c : Fin D → ℝ) (k : Fin 2) :
    MvPolynomial (Fin 2 × Fin D) ℝ :=
  ∑ i : Fin D, MvPolynomial.C (c i) * MvPolynomial.X (k, i)

/-- Evaluation of `linPoly c k` at `w` equals `dot c (fun i => w (k, i))`. -/
lemma eval_linPoly {D : ℕ} (w : Fin 2 × Fin D → ℝ) (c : Fin D → ℝ) (k : Fin 2) :
    MvPolynomial.eval w (linPoly c k) = dot c (fun i => w (k, i)) := by
  simp [linPoly, dot]

/-- Polynomial in projection weights `w` evaluating to
`planeOrient (projVec w a) (projVec w b) (projVec w c)`. -/
noncomputable def orientPoly {D : ℕ} (a b c : Fin D → ℕ) :
    MvPolynomial (Fin 2 × Fin D) ℝ :=
  linPoly (toRealVec b - toRealVec a) 0 * linPoly (toRealVec c - toRealVec a) 1 -
    linPoly (toRealVec b - toRealVec a) 1 * linPoly (toRealVec c - toRealVec a) 0

/-- Evaluation of `orientPoly a b c` at `w` equals
`planeOrient (projVec w a) (projVec w b) (projVec w c)`. -/
lemma eval_orientPoly {D : ℕ} (w : Fin 2 × Fin D → ℝ) (a b c : Fin D → ℕ) :
    MvPolynomial.eval w (orientPoly a b c) =
      planeOrient (projVec w a) (projVec w b) (projVec w c) := by
  simp only [orientPoly, map_sub, map_mul, eval_linPoly, planeOrient,
    projVec_ofLp_zero, projVec_ofLp_one, dot_sub_left]

/-- Polynomial in projection weights `w` evaluating to the lifted paraboloid 3×3 determinant
`det3` of `projVec w a`, `projVec w b`, `projVec w c`, `projVec w e`. -/
noncomputable def det3Poly {D : ℕ} (a b c e : Fin D → ℕ) :
    MvPolynomial (Fin 2 × Fin D) ℝ :=
  let x1 := linPoly (toRealVec b - toRealVec a) 0
  let y1 := linPoly (toRealVec b - toRealVec a) 1
  let z1 := x1 ^ 2 + y1 ^ 2
  let x2 := linPoly (toRealVec c - toRealVec a) 0
  let y2 := linPoly (toRealVec c - toRealVec a) 1
  let z2 := x2 ^ 2 + y2 ^ 2
  let x3 := linPoly (toRealVec e - toRealVec a) 0
  let y3 := linPoly (toRealVec e - toRealVec a) 1
  let z3 := x3 ^ 2 + y3 ^ 2
  x1 * (y2 * z3 - y3 * z2) - y1 * (x2 * z3 - x3 * z2) + z1 * (x2 * y3 - x3 * y2)

/-- Evaluation of `det3Poly a b c e` at `w` equals the lifted paraboloid determinant `det3` of
the projected points `projVec w a, projVec w b, projVec w c, projVec w e`. -/
lemma eval_det3Poly {D : ℕ} (w : Fin 2 × Fin D → ℝ) (a b c e : Fin D → ℕ) :
    MvPolynomial.eval w (det3Poly a b c e) =
      det3
        ((projVec w b).ofLp 0 - (projVec w a).ofLp 0)
        ((projVec w b).ofLp 1 - (projVec w a).ofLp 1)
        (((projVec w b).ofLp 0 - (projVec w a).ofLp 0) ^ 2 +
          ((projVec w b).ofLp 1 - (projVec w a).ofLp 1) ^ 2)
        ((projVec w c).ofLp 0 - (projVec w a).ofLp 0)
        ((projVec w c).ofLp 1 - (projVec w a).ofLp 1)
        (((projVec w c).ofLp 0 - (projVec w a).ofLp 0) ^ 2 +
          ((projVec w c).ofLp 1 - (projVec w a).ofLp 1) ^ 2)
        ((projVec w e).ofLp 0 - (projVec w a).ofLp 0)
        ((projVec w e).ofLp 1 - (projVec w a).ofLp 1)
        (((projVec w e).ofLp 0 - (projVec w a).ofLp 0) ^ 2 +
          ((projVec w e).ofLp 1 - (projVec w a).ofLp 1) ^ 2) := by
  simp only [det3Poly, det3, map_add, map_sub, map_mul, map_pow, eval_linPoly,
    projVec_ofLp_zero, projVec_ofLp_one, dot_sub_left]

/-- Every subset `S` of a Behrend lattice sphere admits a linear projection `projVec w : ℝ^D → ℝ²`
that is injective on `S` and maps `S` to a point set in general position. -/
lemma exists_general_position_proj {D M s : ℕ} (S : Finset (Fin D → ℕ))
    (hS : S ⊆ Behrend.sphere D M s) :
    ∃ w : Fin 2 × Fin D → ℝ,
      (S.image (projVec w)).card = S.card ∧
      InGeneralPosition (↑(S.image (projVec w)) : Set Plane) := by
  classical
  have hdot_sphere : ∀ a ∈ S, dot (toRealVec a) (toRealVec a) = (s : ℝ) := by
    intro a ha
    have hsum : ∑ i : Fin D, a i ^ 2 = s := (Finset.mem_filter.mp (hS ha)).2
    have hcast : ((∑ i : Fin D, a i ^ 2 : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast hsum
    simp only [dot, toRealVec]
    rw [← hcast]
    push_cast
    congr 1
    ext i
    ring
  have htoReal_ne : ∀ {a b : Fin D → ℕ}, a ≠ b → toRealVec a ≠ toRealVec b := by
    intro a b hab h
    apply hab
    funext i
    exact Nat.cast_injective (congr_fun h i)
  let fs_inj : Finset (MvPolynomial (Fin 2 × Fin D) ℝ) :=
    ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image
      (fun p => linPoly (toRealVec p.2 - toRealVec p.1) 0)
  let fs_col : Finset (MvPolynomial (Fin 2 × Fin D) ℝ) :=
    ((S ×ˢ S ×ˢ S).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).image
      (fun t => orientPoly t.1 t.2.1 t.2.2)
  let fs_cocyc : Finset (MvPolynomial (Fin 2 × Fin D) ℝ) :=
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q =>
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2)).image
      (fun q => det3Poly q.1 q.2.1 q.2.2.1 q.2.2.2)
  let fs : Finset (MvPolynomial (Fin 2 × Fin D) ℝ) := fs_inj ∪ fs_col ∪ fs_cocyc
  have hfs_nonzero : ∀ f ∈ fs, ∃ w : Fin 2 × Fin D → ℝ, MvPolynomial.eval w f ≠ 0 := by
    intro f hf
    simp only [fs, Finset.mem_union] at hf
    rcases hf with (hf | hf) | hf
    · rcases Finset.mem_image.mp hf with ⟨⟨a, b⟩, hab_mem, rfl⟩
      rcases Finset.mem_filter.mp hab_mem with ⟨_, hab⟩
      set u : Fin D → ℝ := toRealVec b - toRealVec a
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr (htoReal_ne hab.symm)
      refine ⟨fun p => u p.2, ?_⟩
      rw [eval_linPoly]
      exact ne_of_gt (dot_self_pos_of_ne_zero hu_ne)
    · rcases Finset.mem_image.mp hf with ⟨⟨a, b, c⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨hprod, hab, hac, hbc⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hprod'⟩
      rcases Finset.mem_product.mp hprod' with ⟨hb, hc⟩
      have hli : ∀ α β : ℝ,
          (∀ i, α * (toRealVec b - toRealVec a) i + β * (toRealVec c - toRealVec a) i = 0) →
            α = 0 ∧ β = 0 :=
        sphere_diff_linIndep (hdot_sphere a ha) (hdot_sphere b hb) (hdot_sphere c hc)
          (htoReal_ne hab) (htoReal_ne hac) (htoReal_ne hbc)
      obtain ⟨φ₁, φ₂, h1, h2, h3, h4⟩ := exists_dual_pair hli
      refine ⟨fun p => ![φ₁, φ₂] p.1 p.2, ?_⟩
      simp only [orientPoly, map_sub, map_mul, eval_linPoly, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [h1, h2, h3, h4]
      norm_num
    · rcases Finset.mem_image.mp hf with ⟨⟨a, b, c, e⟩, hmem, rfl⟩
      rcases Finset.mem_filter.mp hmem with ⟨hprod, hab, hac, hae, hbc, hbe, hce⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hprod1⟩
      rcases Finset.mem_product.mp hprod1 with ⟨hb, hprod2⟩
      rcases Finset.mem_product.mp hprod2 with ⟨hc, _he⟩
      obtain ⟨wx, wy, hdet⟩ := exists_proj_noncocyclic
        (hdot_sphere a ha) (hdot_sphere b hb) (hdot_sphere c hc)
        (htoReal_ne hab) (htoReal_ne hac) (htoReal_ne hae)
        (htoReal_ne hbc) (htoReal_ne hbe) (htoReal_ne hce)
      refine ⟨fun p => ![wx, wy] p.1 p.2, ?_⟩
      rw [eval_det3Poly]
      simpa only [projVec_ofLp_zero, projVec_ofLp_one, ← dot_sub_left, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hdet
  obtain ⟨w, hw⟩ := exists_eval_ne_zero_of_finset fs hfs_nonzero
  refine ⟨w, ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro a ha b hb heq
    by_contra hab
    have hmem : linPoly (toRealVec b - toRealVec a) 0 ∈ fs := by
      simp only [fs, Finset.mem_union]
      left
      left
      refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    have hne : MvPolynomial.eval w (linPoly (toRealVec b - toRealVec a) 0) ≠ 0 := hw _ hmem
    rw [eval_linPoly, dot_sub_left, ← projVec_ofLp_zero, ← projVec_ofLp_zero, heq, sub_self] at hne
    exact hne rfl
  · intro x hx y hy z hz hxy hyz hxz hcol
    rw [Finset.mem_coe, Finset.mem_image] at hx hy hz
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    rcases hz with ⟨c, hc, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg (projVec w) h)
    have hbc : b ≠ c := fun h => hyz (congrArg (projVec w) h)
    have hac : a ≠ c := fun h => hxz (congrArg (projVec w) h)
    have hmem : orientPoly a b c ∈ fs := by
      simp only [fs, Finset.mem_union]
      left
      right
      refine Finset.mem_image.mpr ⟨(a, b, c), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, hab, hac, hbc⟩
    have hne : MvPolynomial.eval w (orientPoly a b c) ≠ 0 := hw _ hmem
    rw [eval_orientPoly] at hne
    exact hne (planeOrient_eq_zero_of_collinear hcol)
  · intro T hT_sub hT_card hT_cosph
    obtain ⟨p1, p2, p3, p4, hp1, hp2, hp3, hp4, h12, h13, h14, h23, h24, h34⟩ :=
      exists_four_distinct_of_ncard_eq_four hT_card
    have h1_mem := hT_sub hp1
    have h2_mem := hT_sub hp2
    have h3_mem := hT_sub hp3
    have h4_mem := hT_sub hp4
    rw [Finset.mem_coe, Finset.mem_image] at h1_mem h2_mem h3_mem h4_mem
    rcases h1_mem with ⟨a, ha, rfl⟩
    rcases h2_mem with ⟨b, hb, rfl⟩
    rcases h3_mem with ⟨c, hc, rfl⟩
    rcases h4_mem with ⟨e, he, rfl⟩
    have hab : a ≠ b := fun h => h12 (congrArg (projVec w) h)
    have hac : a ≠ c := fun h => h13 (congrArg (projVec w) h)
    have hae : a ≠ e := fun h => h14 (congrArg (projVec w) h)
    have hbc : b ≠ c := fun h => h23 (congrArg (projVec w) h)
    have hbe : b ≠ e := fun h => h24 (congrArg (projVec w) h)
    have hce : c ≠ e := fun h => h34 (congrArg (projVec w) h)
    have hsub4 : ({projVec w a, projVec w b, projVec w c, projVec w e} : Set Plane) ⊆ T := by
      intro p hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have hdet0 := det3_eq_zero_of_cospherical (hT_cosph.subset hsub4)
    have hmem : det3Poly a b c e ∈ fs := by
      simp only [fs, Finset.mem_union]
      right
      refine Finset.mem_image.mpr ⟨(a, b, c, e), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨hc, he⟩⟩⟩,
          hab, hac, hae, hbc, hbe, hce⟩
    have hne : MvPolynomial.eval w (det3Poly a b c e) ≠ 0 := hw _ hmem
    rw [eval_det3Poly] at hne
    exact hne hdet0

/-- The projection of any subset of the box `{0, …, M-1}^D` determines at most `(2 * M - 1) ^ D`
distinct Euclidean distances in `ℝ²`. -/
lemma distinctDistances_proj_le {D M : ℕ} (hM : 1 ≤ M) (w : Fin 2 × Fin D → ℝ)
    (S : Finset (Fin D → ℕ)) (hS : S ⊆ Behrend.box D M) :
    distinctDistances (S.image (projVec w)) ≤ (2 * M - 1) ^ D := by
  classical
  let I : Finset ℤ := Finset.Icc (-((M : ℤ) - 1)) ((M : ℤ) - 1)
  let diffs : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => I)
  let g : (Fin D → ℤ) → ℝ := fun d =>
    Real.sqrt ((∑ i : Fin D, (d i : ℝ) * w (0, i)) ^ 2 + (∑ i : Fin D, (d i : ℝ) * w (1, i)) ^ 2)
  have hcard_I : I.card = 2 * M - 1 := by
    simp only [I, Int.card_Icc]
    omega
  have hcard_diffs : diffs.card = (2 * M - 1) ^ D := by
    simp [diffs, Fintype.card_piFinset, hcard_I]
  have hsub : distanceSet (S.image (projVec w)) ⊆ diffs.image g := by
    intro r hr
    rw [distanceSet, Finset.mem_image] at hr
    rcases hr with ⟨⟨p, q⟩, hpq, rfl⟩
    rw [Finset.mem_offDiag] at hpq
    rcases Finset.mem_image.mp hpq.1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hpq.2.1 with ⟨b, hb, rfl⟩
    refine Finset.mem_image.mpr ⟨fun i => (a i : ℤ) - (b i : ℤ), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      have hai : a i < M := (Behrend.mem_box.mp (hS ha)) i
      have hbi : b i < M := (Behrend.mem_box.mp (hS hb)) i
      rw [Finset.mem_Icc]
      omega
    · have hsq : dist (projVec w a) (projVec w b) ^ 2 =
          (∑ i : Fin D, (((a i : ℤ) - (b i : ℤ) : ℤ) : ℝ) * w (0, i)) ^ 2 +
            (∑ i : Fin D, (((a i : ℤ) - (b i : ℤ) : ℤ) : ℝ) * w (1, i)) ^ 2 := by
        rw [dist_sq_plane_eq, projVec_ofLp_zero, projVec_ofLp_zero,
          projVec_ofLp_one, projVec_ofLp_one]
        have hcoord : ∀ k : Fin 2,
            dot (toRealVec a) (fun i => w (k, i)) - dot (toRealVec b) (fun i => w (k, i)) =
              ∑ i : Fin D, (((a i : ℤ) - (b i : ℤ) : ℤ) : ℝ) * w (k, i) := by
          intro k
          simp only [dot, toRealVec, ← Finset.sum_sub_distrib, ← sub_mul]
          congr 1
          ext i
          push_cast
          ring
        rw [hcoord 0, hcoord 1]
      dsimp only [g]
      rw [← hsq, Real.sqrt_sq dist_nonneg]
  calc
    distinctDistances (S.image (projVec w))
      = (distanceSet (S.image (projVec w))).card := rfl
    _ ≤ (diffs.image g).card := Finset.card_le_card hsub
    _ ≤ diffs.card := Finset.card_image_le
    _ = (2 * M - 1) ^ D := hcard_diffs

/- ### Section 4: Parameter choice and main theorem -/

/-- For every `n : ℕ` with `16 ≤ Real.log n`, there exist dimension `D`, box side `M ≥ 1`, and
squared radius `s` such that `Behrend.sphere D M s` has at least `n` points and
`(2 * M - 1) ^ D < n * Real.exp (10 * √(Real.log n))`. -/
lemma exists_sphere_params {n : ℕ} (hn : 16 ≤ Real.log (n : ℝ)) :
    ∃ D M s : ℕ, 1 ≤ M ∧
      n ≤ (Behrend.sphere D M s).card ∧
      (((2 * M - 1) ^ D : ℕ) : ℝ) < (n : ℝ) * Real.exp (10 * √(Real.log (n : ℝ))) := by
  have hn1 : 1 < n := by
    by_contra h
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> (simp at hn; linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set L : ℝ := √(Real.log (n : ℝ))
  have hL_ge : 4 ≤ L := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hL_pos : 0 < L := by linarith
  have hL_sq : L ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (by linarith)
  set k : ℕ := ⌈L⌉₊
  have hk_ge_L : L ≤ (k : ℝ) := Nat.le_ceil L
  have hk_ge4 : 4 ≤ k := by exact_mod_cast (hL_ge.trans hk_ge_L)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt : (k : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  set D : ℕ := k + 2
  have hD_cast : (D : ℝ) = (k : ℝ) + 2 := by push_cast [D]; rfl
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_lt : (D : ℝ) < 2 * L := by linarith
  set x : ℝ := ((D : ℝ) * (n : ℝ)) ^ (1 / (k : ℝ))
  have hDn_ge1 : (1 : ℝ) ≤ (D : ℝ) * (n : ℝ) := by nlinarith
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow hDn_ge1 (by positivity)
  set M : ℕ := ⌈x⌉₊
  have hx_le_M : x ≤ (M : ℝ) := Nat.le_ceil x
  have hM_ge1 : 1 ≤ M := by exact_mod_cast (hx_ge1.trans hx_le_M)
  have hM_lt : (M : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨s, hs⟩ := Behrend.exists_large_sphere D M
  refine ⟨D, M, s, hM_ge1, ?_, ?_⟩
  · have hxk : x ^ (k : ℝ) = (D : ℝ) * (n : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    have hDn_le_Mk : (D : ℝ) * (n : ℝ) ≤ (M : ℝ) ^ k := by
      rw [← hxk, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by linarith) hx_le_M (by positivity)
    have hDn_nat : D * n ≤ M ^ k := by exact_mod_cast hDn_le_Mk
    have hDMn_nat : D * M ^ 2 * n ≤ M ^ D := by
      calc
        D * M ^ 2 * n = M ^ 2 * (D * n) := by ring
        _ ≤ M ^ 2 * M ^ k := Nat.mul_le_mul_left (M ^ 2) hDn_nat
        _ = M ^ (k + 2) := by rw [← pow_add]; ring_nf
        _ = M ^ D := rfl
    have hDM_pos : (0 : ℝ) < ((D * M ^ 2 : ℕ) : ℝ) := by positivity
    have hn_le_div : (n : ℝ) ≤ ((M ^ D : ℕ) : ℝ) / ((D * M ^ 2 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hDM_pos]
      exact_mod_cast show n * (D * M ^ 2) ≤ M ^ D by linarith
    exact_mod_cast hn_le_div.trans hs
  · have h2M_cast : (((2 * M - 1) ^ D : ℕ) : ℝ) = (2 * (M : ℝ) - 1) ^ D := by
      have h1 : 1 ≤ 2 * M := by omega
      push_cast [Nat.cast_sub h1]
      rfl
    have h2M_lt : 2 * (M : ℝ) - 1 < 3 * x := by linarith
    have h2M_nonneg : 0 ≤ 2 * (M : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      linarith
    have hpow_lt : (2 * (M : ℝ) - 1) ^ D < (3 * x) ^ D :=
      pow_lt_pow_left₀ h2M_lt h2M_nonneg (by omega)
    have hxD : x ^ D = (D : ℝ) ^ (1 + 2 / (k : ℝ)) * (n : ℝ) * (n : ℝ) ^ (2 / (k : ℝ)) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have hexp : 1 / (k : ℝ) * (D : ℝ) = 1 + 2 / (k : ℝ) := by
        rw [hD_cast]
        field_simp
      rw [hexp, Real.mul_rpow (by positivity) (by positivity), Real.rpow_add hn_pos, Real.rpow_one]
      ring
    have h3D_lt : (3 : ℝ) ^ D < Real.exp (4 * L) := by
      have h3_le : (3 : ℝ) ≤ Real.exp 2 := by
        linarith [Real.add_one_le_exp (2 : ℝ)]
      have h3D_le : (3 : ℝ) ^ D ≤ Real.exp (2 * (D : ℝ)) := by
        calc
          (3 : ℝ) ^ D ≤ (Real.exp 2) ^ D := pow_le_pow_left₀ (by norm_num) h3_le D
          _ = Real.exp ((D : ℝ) * 2) := (Real.exp_nat_mul 2 D).symm
          _ = Real.exp (2 * (D : ℝ)) := by ring_nf
      exact h3D_le.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    have hD_exp_le : (D : ℝ) ^ (1 + 2 / (k : ℝ)) ≤ Real.exp (2 * L) := by
      have hexp_le : 1 + 2 / (k : ℝ) ≤ 2 := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        have : 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk2
        linarith
      have hD_pow1 : (D : ℝ) ^ (1 + 2 / (k : ℝ)) ≤ (D : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD_ge1 hexp_le
      have hD_le_sq : (D : ℝ) ≤ (1 + L / 2) ^ 2 := by nlinarith
      have hL2_le_exp : 1 + L / 2 ≤ Real.exp (L / 2) := by
        linarith [Real.add_one_le_exp (L / 2)]
      have hD_le_expL : (D : ℝ) ≤ Real.exp L := by
        calc
          (D : ℝ) ≤ (1 + L / 2) ^ 2 := hD_le_sq
          _ ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) hL2_le_exp 2
          _ = Real.exp (2 * (L / 2)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ = Real.exp L := by ring_nf
      calc
        (D : ℝ) ^ (1 + 2 / (k : ℝ)) ≤ (D : ℝ) ^ (2 : ℝ) := hD_pow1
        _ = (D : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (Real.exp L) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hD_le_expL 2
        _ = Real.exp (2 * L) := by rw [← Real.exp_nat_mul]; norm_cast
    have hn_exp_le : (n : ℝ) ^ (2 / (k : ℝ)) ≤ Real.exp (2 * L) := by
      rw [Real.rpow_def_of_pos hn_pos, ← hL_sq]
      apply Real.exp_le_exp.mpr
      rw [mul_div_assoc', div_le_iff₀ hk_pos]
      nlinarith
    have hprod_lt :
        (3 : ℝ) ^ D * ((D : ℝ) ^ (1 + 2 / (k : ℝ)) * (n : ℝ) ^ (2 / (k : ℝ))) <
          Real.exp (10 * L) := by
      have h2 : (D : ℝ) ^ (1 + 2 / (k : ℝ)) * (n : ℝ) ^ (2 / (k : ℝ)) ≤
          Real.exp (2 * L) * Real.exp (2 * L) :=
        mul_le_mul hD_exp_le hn_exp_le (by positivity) (by positivity)
      have h3 : (3 : ℝ) ^ D * ((D : ℝ) ^ (1 + 2 / (k : ℝ)) * (n : ℝ) ^ (2 / (k : ℝ))) <
          Real.exp (4 * L) * (Real.exp (2 * L) * Real.exp (2 * L)) := by
        calc
          (3 : ℝ) ^ D * ((D : ℝ) ^ (1 + 2 / (k : ℝ)) * (n : ℝ) ^ (2 / (k : ℝ)))
              ≤ (3 : ℝ) ^ D * (Real.exp (2 * L) * Real.exp (2 * L)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ < Real.exp (4 * L) * (Real.exp (2 * L) * Real.exp (2 * L)) :=
            mul_lt_mul_of_pos_right h3D_lt (by positivity)
      have h4 : Real.exp (4 * L) * (Real.exp (2 * L) * Real.exp (2 * L)) ≤ Real.exp (10 * L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      exact h3.trans_le h4
    calc
      (((2 * M - 1) ^ D : ℕ) : ℝ) = (2 * (M : ℝ) - 1) ^ D := h2M_cast
      _ < (3 * x) ^ D := hpow_lt
      _ = (n : ℝ) * ((3 : ℝ) ^ D * ((D : ℝ) ^ (1 + 2 / (k : ℝ)) * (n : ℝ) ^ (2 / (k : ℝ)))) := by
        rw [mul_pow, hxD]
        ring
      _ < (n : ℝ) * Real.exp (10 * L) := mul_lt_mul_of_pos_left hprod_lt hn_pos

/-- Erdős Problem 98 (`variants.upper_bound`): `h(n) < n * exp(c * √(log n))` eventually for some
`c > 0` (proved with `c = 10`). -/
public theorem erdos_98_upper_bound_proof :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (h n : ℝ) < (n : ℝ) * Real.exp (c * Real.sqrt (Real.log (n : ℝ))) := by
  refine ⟨10, by norm_num, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  filter_upwards [hlog] with n hn
  obtain ⟨D, M, s, hM, hcard, hbound⟩ := exists_sphere_params hn
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨w, hP_card, hP_gp⟩ := exists_general_position_proj S hS_sub
  have hdist : distinctDistances (S.image (projVec w)) ≤ (2 * M - 1) ^ D :=
    distinctDistances_proj_le hM w S (hS_sub.trans Behrend.sphere_subset_box)
  have hh_le : h n ≤ distinctDistances (S.image (projVec w)) := by
    apply Nat.sInf_le
    exact ⟨S.image (projVec w), hP_card.trans hS_card, hP_gp, rfl⟩
  calc
    (h n : ℝ) ≤ (distinctDistances (S.image (projVec w)) : ℝ) := by exact_mod_cast hh_le
    _ ≤ (((2 * M - 1) ^ D : ℕ) : ℝ) := by exact_mod_cast hdist
    _ < (n : ℝ) * Real.exp (10 * √(Real.log (n : ℝ))) := hbound

end Erdos98UpperBound
