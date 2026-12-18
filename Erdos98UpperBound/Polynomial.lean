module

public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Multivariate polynomial non-vanishing helper

A finite family of multivariate polynomials over an infinite integral domain that each admit a
nonzero evaluation admits a common nonzero evaluation point.
-/

@[expose] public section

namespace Erdos98UpperBound.Poly

/-- Over an infinite integral domain `K`, a finite family of multivariate polynomials that each
admit a nonzero evaluation has a common evaluation point where all of them are nonzero. -/
theorem exists_eval_ne_zero_of_finset {K σ : Type*} [CommRing K] [IsDomain K] [Infinite K]
    (fs : Finset (MvPolynomial σ K))
    (h : ∀ f ∈ fs, ∃ w : σ → K, MvPolynomial.eval w f ≠ 0) :
    ∃ w : σ → K, ∀ f ∈ fs, MvPolynomial.eval w f ≠ 0 := by
  let P : MvPolynomial σ K := ∏ f ∈ fs, f
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro f hf hf0
    obtain ⟨w, hw⟩ := h f hf
    rw [hf0, map_zero] at hw
    exact hw rfl
  have hex : ∃ w : σ → K, MvPolynomial.eval w P ≠ 0 :=
    Classical.not_forall.mp fun hall => hP_ne <| MvPolynomial.funext fun w => by
      rw [hall w, map_zero]
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, fun f hf => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hw
  exact hw f hf

end Erdos98UpperBound.Poly
