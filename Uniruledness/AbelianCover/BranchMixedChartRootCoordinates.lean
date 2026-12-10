import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# Root coordinates of the relabeled algebraic normalization charts
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {A : Type*} [CommRing A]

theorem branchAlgebraRelabelEquiv_basis (s : Fin 4 → A) (π : Equiv.Perm (Fin 4))
    (a : CoverCharacter) (r : A) :
    branchAlgebraRelabelEquiv s π (branchBasis s a r) = branchBasis (s ∘ π) (branchCharacterRelabel π a) r := by
  change (Finsupp.domLCongr (branchCharacterRelabel π).toEquiv :
    (CoverCharacter →₀ A) ≃ₗ[A] (CoverCharacter →₀ A)) (Finsupp.single a r) = _
  exact Finsupp.domLCongr_single (branchCharacterRelabel π).toEquiv a r

set_option backward.isDefEq.respectTransparency false in
theorem branchCubicQuotientEquiv_root (s : Fin 4 → A) (v : Aˣ) (hv : s 3 = (v : A)) (i : Fin 3) :
    branchCubicQuotientEquiv s v hv (branchQuotientRoot s i) = branchRadical s v i := by
  change MvPolynomial.aeval (branchRadical s v) (MvPolynomial.X i) = branchRadical s v i
  exact MvPolynomial.aeval_X _ _

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A root ratio in the mixed chart corresponds to the relabeled
coordinate-character radical in the original branch algebra. -/
theorem branchMixedModelEquiv_symm_root (s : Fin 4 → A) (π : Equiv.Perm (Fin 4))
    (v : Aˣ) (hv : s (π 3) = (v : A)) (i : Fin 3) :
    (branchMixedModelEquiv s π v hv).symm (cubicRoot (branchLocalRatio (s ∘ π) v) i) =
      (branchAlgebraRelabelEquiv s π).symm (branchRadical (s ∘ π) v i) := by
  calc
    _ = branchCubicQuotientRelabelEquiv s π v hv (branchQuotientRoot (s ∘ π) i) := by
      apply (branchMixedModelEquiv s π v hv).injective
      rw [AlgEquiv.apply_symm_apply, branchMixedModelEquiv, AlgEquiv.trans_apply,
        AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply]
      rfl
    _ = _ := by
      rw [branchCubicQuotientRelabelEquiv, AlgEquiv.trans_apply, branchCubicQuotientEquiv_root]

end

end Uniruledness.AbelianCover
