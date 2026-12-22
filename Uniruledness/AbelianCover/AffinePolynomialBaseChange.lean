import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Base change of affine space in polynomial coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u v

variable (σ : Type v) {K R : CommRingCat.{max u v}} (f : K ⟶ R)

private abbrev constants (K : CommRingCat.{max u v}) :=
  CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial σ K)

private abbrev polynomialMap :=
  CommRingCat.ofHom (MvPolynomial.map (σ := σ) f.hom)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Extending polynomial coefficients is the pushout of the coefficient
map along the inclusion of the constants. -/
theorem mvPolynomial_baseChange_isPushout :
    IsPushout f (constants σ K) (constants σ R) (polynomialMap σ f) := by
  have w : f ≫ constants σ R = constants σ K ≫ polynomialMap σ f := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun r => (MvPolynomial.map_C f.hom r).symm)
  let e (s : PushoutCocone f (constants σ K)) : MvPolynomial σ R →+* s.pt :=
    MvPolynomial.eval₂Hom s.inl.hom (fun i => s.inr (MvPolynomial.X i))
  refine IsPushout.of_isColimit (c := PushoutCocone.mk (constants σ R) (polynomialMap σ f) w) ?_
  refine PushoutCocone.IsColimit.mk w (fun s => CommRingCat.ofHom (e s)) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun r => MvPolynomial.eval₂Hom_C _ _ _)
  · intro s
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change e s (MvPolynomial.map f.hom (MvPolynomial.C r)) = s.inr (MvPolynomial.C r)
      rw [MvPolynomial.map_C]
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans (ConcreteCategory.congr_hom s.condition r)
    · intro i
      change e s (MvPolynomial.map f.hom (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]
      exact MvPolynomial.eval₂Hom_X' _ _ _
  · intro s m hL hR
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (ConcreteCategory.congr_hom hL r).trans (MvPolynomial.eval₂Hom_C _ _ _).symm
    · intro i
      change m (MvPolynomial.X i) = e s (MvPolynomial.X i)
      have h := ConcreteCategory.congr_hom hR (MvPolynomial.X i)
      change m (MvPolynomial.map f.hom (MvPolynomial.X i)) = _ at h
      rw [MvPolynomial.map_X] at h
      exact h.trans (MvPolynomial.eval₂Hom_X' s.inl.hom (fun j => s.inr (MvPolynomial.X j)) i).symm

/-- The affine space of polynomial chart coordinates after coefficient
extension represents the pullback of the original affine space. -/
theorem mvPolynomial_baseChange_isPullback :
    IsPullback (Spec.map (constants σ R)) (Spec.map (polynomialMap σ f))
      (Spec.map f) (Spec.map (constants σ K)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (mvPolynomial_baseChange_isPushout σ f)

end

end Uniruledness.AbelianCover
