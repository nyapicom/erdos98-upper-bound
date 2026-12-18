# Upper bound on distinct distances in general position (Erdős Problem 98)

[![CI](https://github.com/nyapicom/erdos98-upper-bound/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos98-upper-bound/actions/workflows/ci.yml)

A Lean 4 + Mathlib proof of the upper-bound variant of Erdős Problem 98: there exists a constant
`c > 0` such that eventually `h(n) < n * exp(c * √(log n))`, where `h(n)` is the minimum number
of distinct Euclidean distances determined by `n` points in `ℝ²` in general position (no three
collinear, no four concyclic).

| Lean | Statement | Source |
|---|---|---|
| `Erdos98UpperBound.erdos_98_upper_bound` | `∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (h n : ℝ) < (n : ℝ) * Real.exp (c * Real.sqrt (Real.log (n : ℝ)))` | Erdős, Füredi, Pach, and Ruzsa (1993) |

The statement is `Erdos98.erdos_98.variants.upper_bound` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/98.lean),
with that repository's `Set.Triplewise`, `NonTrilinear`, `NoFourConcyclic`, `InGeneralPosition`,
`distanceSet`, `distinctDistances`, `h`, and notation `ℝ²` repeated in `Challenge.lean` so that
the statement depends on Mathlib only.

## Files

- `Challenge.lean`: the definitions, notation, and advertised statement
  `Erdos98UpperBound.erdos_98_upper_bound`, with `sorry`.
- `Solution.lean`: proves `Erdos98UpperBound.erdos_98_upper_bound` from `Erdos98UpperBound`.
- `Erdos98UpperBound/Basic.lean`: the definitions and notation, repeated verbatim from
  `Challenge.lean` for the proof development.
- `Erdos98UpperBound/Plane.lean`: planar coordinate squared distance (`dist_sq_plane_eq`),
  2D orientation determinant (`planeOrient`, `planeOrient_eq_zero_of_collinear`), and the 3×3
  lifted paraboloid determinant (`det3`, `det3_eq_zero_of_cospherical`), in namespace
  `Erdos98UpperBound.PlaneGeom`.
- `Erdos98UpperBound/Polynomial.lean`: finite-family common non-vanishing over an infinite
  integral domain (`exists_eval_ne_zero_of_finset`, via `MvPolynomial.funext`), in namespace
  `Erdos98UpperBound.Poly`.
- `Erdos98UpperBound/Proof.lean`: the full proof (`erdos_98_upper_bound_proof`), including
  affine independence of three sphere points (`sphere_diff_linIndep`), Gram–Schmidt dual
  projections (`exists_dual_pair_orth`, `exists_dual_pair`, `exists_proj_noncocyclic`), generic
  projection into general position (`exists_general_position_proj`), distance bound from box
  differences (`distinctDistances_proj_le`), and the Behrend sphere parameter choice
  (`exists_sphere_params`).
- `comparator.json`: the declarations that `lake comparator` checks between `Challenge` and
  `Solution`.
- `formalization.yaml`: provenance, sources, automation, and fidelity notes.

## Proof outline

We prove the theorem with explicit constant `c = 10` for all `n` satisfying `16 ≤ Real.log n`.

1. **Behrend sphere parameters (`exists_sphere_params`).**
   For `n` with `16 ≤ Real.log n`, let `L = √(Real.log n) ≥ 4`, `k = ⌈L⌉₊`, `D = k + 2`,
   `x = (D * n) ^ (1 / k)`, and `M = ⌈x⌉₊`.
   - Mathlib's `Behrend.exists_large_sphere D M` produces a squared radius `s` such that
     `(Behrend.sphere D M s).card ≥ M ^ D / (D * M ^ 2) = M ^ k / D ≥ n`.
   - Using `2 * M - 1 < 3 * x` and `Real.add_one_le_exp`, we bound each factor of
     `(3 * x) ^ D = n * 3 ^ D * D ^ (1 + 2 / k) * n ^ (2 / k)` by `3 ^ D < exp(4 * L)`,
     `D ^ (1 + 2 / k) ≤ exp(2 * L)`, and `n ^ (2 / k) ≤ exp(2 * L)`, giving
     `(2 * M - 1) ^ D < n * exp(8 * L) ≤ n * exp(10 * L)`.
2. **Sphere affine independence and explicit projections (`sphere_diff_linIndep`, `exists_dual_pair_orth`, `exists_proj_noncocyclic`).**
   - For any three distinct points `a, b, c` on a Euclidean sphere `{x : Fin D → ℝ | dot x x = k}`,
     `dot (x - a) (x - a) = -2 * dot a (x - a)` forces any linear dependence `c - a = t • (b - a)`
     to satisfy `t ^ 2 = t`, hence `t ∈ {0, 1}`, contradicting distinctness. Thus `u = b - a` and
     `v = c - a` are linearly independent.
   - Gram–Schmidt inversion on `u, v` (`exists_dual_pair_orth`) produces a dual pair `φ₁, φ₂` in
     `span {u, v}` with `dot u φ₁ = 1`, `dot v φ₁ = 0`, `dot u φ₂ = 0`, `dot v φ₂ = 1`, such that
     for any `z = e - a`, the residual `ψ = z - (dot z φ₁) • u - (dot z φ₂) • v` is orthogonal to
     both `u` and `v`.
   - For any fourth distinct point `e`, setting `p = dot z φ₁` and `q = dot z φ₂`, the lifted
     paraboloid 3×3 determinant `det3` is witnessed nonzero by one of four explicit linear
     projections `x ↦ (dot x wx, dot x wy)`:
     1. `(φ₁, φ₂)` when `(p² - p) + (q² - q) ≠ 0`,
     2. `(φ₁, 2 • φ₂)` when `(p² - p) + 4 * (q² - q) ≠ 0`,
     3. shear `(φ₁ + φ₂, φ₂)` when `(p, q) = (1, 1)`,
     4. orthogonal-residual perturbation `(φ₁ + (2 / dot ψ ψ) • ψ, φ₂)` when
        `(p, q) ∈ {(0, 0), (1, 0), (0, 1)}` (where `ψ ≠ 0` by distinctness of `e` from `a, b, c`).
3. **Generic projection into general position (`exists_general_position_proj`).**
   Pick an `n`-element subset `S ⊆ Behrend.sphere D M s`. Parameterizing linear projections
   `projVec w : (Fin D → ℕ) → ℝ²` by weights `w : Fin 2 × Fin D → ℝ`:
   - injectivity (`linPoly` on distinct pairs),
   - `NonTrilinear` (`orientPoly` on distinct triples, via `planeOrient_eq_zero_of_collinear`), and
   - `NoFourConcyclic` (`det3Poly` on distinct quadruples, via `det3_eq_zero_of_cospherical`,
     `exists_four_distinct_of_ncard_eq_four`, and `Cospherical.subset`)
   are each encoded as non-vanishing of finitely many polynomials in `MvPolynomial (Fin 2 × Fin D) ℝ`.
   Step 2 shows every polynomial in the union `fs = fs_inj ∪ fs_col ∪ fs_cocyc` has a nonzero
   evaluation point, so `exists_eval_ne_zero_of_finset` (using `MvPolynomial.funext`) yields a
   common `w` for which `S.image (projVec w)` has cardinality `n` and satisfies `InGeneralPosition`.
4. **Distance bound (`distinctDistances_proj_le`, `erdos_98_upper_bound_proof`).**
   Since `S ⊆ Behrend.sphere D M s ⊆ Behrend.box D M`, every coordinate difference `a i - b i`
   lies in `Finset.Icc (-(M - 1)) (M - 1) ⊂ ℤ`. By `dist_sq_plane_eq`, the Euclidean distance
   `dist (projVec w a) (projVec w b)` depends only on this integer difference vector in
   `Fin D → ℤ`, so `distinctDistances (S.image (projVec w)) ≤ (2 * M - 1) ^ D`. Combining with
   `Nat.sInf_le` and Step 1 gives `(h n : ℝ) < n * Real.exp (10 * √(Real.log n))`.

The proof was planned and written independently without consulting Erdős, Füredi, Pach, and Ruzsa
(1993).

## Contributions and provenance

- **nyapicom** (human; author and maintainer) designed and directs Aquifer, the tool the agents
  used (a store of Lean-verified results for AI provers, with search, elaboration feedback, and an
  axiom audit), and designed and directed the working method under which this proof was produced:
  the rule for choosing the target statement, the plan / check / subagent loop, and the
  verification and review steps before submission. nyapicom decided to submit this result. nyapicom
  did not plan the proof or write the Lean code.
- **Gemini 4 Neon** (Google), as an agent in Antigravity CLI using Aquifer, chose the target by
  that rule, planned the Behrend-sphere generic-projection proof, wrote the Lean proof
  (`Erdos98UpperBound/Proof.lean`, `Solution.lean`, and the reused `planeOrient` and
  `dist_sq_plane_eq` lemmas), verified it, and packaged the repository.
- **Gemini Flash** (Google), as a subagent in Antigravity CLI, extracted the reusable planar
  determinant and multivariate-polynomial non-vanishing lemmas into Aquifer's memo library
  (`Erdos98UpperBound/Plane.lean`, `Erdos98UpperBound/Polynomial.lean`) and performed the
  read-only pre-submission audit.

See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's
kernel checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
